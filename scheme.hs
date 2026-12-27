module Main where

import Control.Monad
import Control.Monad.Except
import Control.Monad.IO.Class (MonadIO (liftIO))
import Data.Bool (bool)
import Data.Foldable
import Data.IORef
import Data.Maybe
import Distribution.Simple.Utils (safeLast)
import System.Environment
import System.FilePath (searchPathSeparator)
import System.IO hiding (try)
import Text.ParserCombinators.Parsec hiding (spaces)

main :: IO ()
main = do
  args <- getArgs
  if null args
    then runRepl
    else runOne $ args

readOrThrow :: Parser a -> String -> ThrowsError a
readOrThrow parser input = case parse parser "lisp" input of
  Left err -> throwError $ Parser err
  Right val -> return val

readExpr = readOrThrow parseExpr

readExprList = readOrThrow (endBy parseExpr separators1)

data LispVal
  = Atom String
  | List [LispVal]
  | DottedList [LispVal] LispVal
  | Number Integer
  | String String
  | Bool Bool
  | PrimitiveFunc ([LispVal] -> ThrowsError LispVal)
  | Func
      { params :: [String],
        vararg :: (Maybe String),
        body :: [LispVal],
        closure :: Env
      }
  | IOFunc ([LispVal] -> IOThrowsError LispVal)
  | Port Handle

--   deriving (Eq)

symbol :: Parser Char
symbol = oneOf "!$%&|*+-/:<=?>@^_~#"

separators :: Parser ()
separators = skipMany $ oneOf " \n\t"

separators1 :: Parser ()
separators1 = skipMany1 $ oneOf " \n\t"

escapedChars :: Parser String
escapedChars = do
  x <- char '\\' >> oneOf "\"\\nrt"
  return $ (: []) $ case x of
    'n' -> '\n'
    'r' -> '\r'
    't' -> '\t'
    otherwise -> x

parseString :: Parser LispVal
parseString = do
  char '"'
  x <- concat <$> many getChar
  char '"'
  return $ String x
  where
    getChar = escapedChars <|> charToStr (noneOf "\"")
    charToStr parse = (: []) <$> parse

parseAtom :: Parser LispVal
parseAtom = do
  first <- letter <|> symbol
  rest <- many (letter <|> digit <|> symbol)
  let atom = [first] ++ rest
  return $ case atom of
    "#t" -> Bool True
    "#f" -> Bool False
    otherwise -> Atom atom

parseNumber :: Parser LispVal
parseNumber = many1 digit >>= return . Number . read

parseList :: Parser LispVal
parseList = List <$> sepBy parseExpr separators1

parseDottedList :: Parser LispVal
parseDottedList = do
  head <- endBy parseExpr separators1
  tail <- char '.' >> separators1 >> parseExpr
  return $ DottedList head tail

parseQuoted :: Parser LispVal
parseQuoted = do
  char '\''
  x <- parseExpr
  return $ List [Atom "quote", x]

parseQuasiquote :: Parser LispVal
parseQuasiquote = do
  char '`'
  x <- parseExpr
  return $ List [Atom "quasiquote", x]

parseUnquote :: Parser LispVal
parseUnquote = do
  char ','
  x <- parseExpr
  return $ List [Atom "unquote", x]

parseUnquoteSplicing :: Parser LispVal
parseUnquoteSplicing = do
  char ','
  char '@'
  x <- parseExpr
  return $ List [Atom "unquote-splicing", x]

parseExpr :: Parser LispVal
parseExpr =
  parseAtom
    <|> try parseString
    <|> parseNumber
    <|> parseQuoted
    <|> parseQuasiquote
    <|> try parseUnquoteSplicing
    <|> parseUnquote
    <|> do
      char '('
      x <- (try parseList) <|> parseDottedList
      char ')'
      return x

showVal :: LispVal -> String
showVal (List contents) = "(" ++ unwordsList contents ++ ")"
showVal (DottedList head tail) = "(" ++ unwordsList head ++ " . " ++ showVal tail ++ ")"
showVal (String contents) = "\"" ++ escapeStr contents ++ "\""
  where
    escapeStr str = concatMap escape str
    escape '"' = "\\\""
    escape c = [c]
showVal (Atom name) = name
showVal (Number contents) = show contents
showVal (Bool True) = "#t"
showVal (Bool False) = "#f"
showVal (PrimitiveFunc _) = "<primitive>"
showVal (Func {params, vararg, body, closure}) = "(lambda (" ++ unwords (map show params) ++ (maybe "" ((++) " . ") vararg) ++ ") ...)"
showVal (IOFunc _) = "<IO primitive>"
showVal (Port _) = "<IO port>"

unwordsList :: [LispVal] -> String
unwordsList = unwords . map showVal

instance Show LispVal where
  show = showVal

eval :: Env -> LispVal -> IOThrowsError LispVal
eval env val@(String _) = return val
eval env val@(Number _) = return val
eval env val@(Bool _) = return val
eval env (Atom id) = getVar env id
eval env (List [Atom "quote", val]) = return val
eval env (List [Atom "eval", List [Atom "quote", form]]) = eval env form
eval env (List [Atom "if", pred, ifThen, ifElse]) = do
  result <- eval env pred
  case result of
    Bool True -> eval env ifThen
    Bool False -> eval env ifElse
    otherwise -> throwError $ BadSpecialForm "if predicate can only take a bool" result
eval env (List [Atom "set!", Atom var, form]) = eval env form >>= setVar env var
eval env (List [Atom "define", Atom var, form]) = eval env form >>= defineVar env var
eval env (List [Atom "load", String filename]) = load filename >>= mapM (eval env) >>= return . last
eval env (List [Atom "env"]) = getVars env >>= return . List . (map toVal)
  where
    toVal (name, val) = List [Atom "define", Atom name, val]
eval env form@(List (Atom "cond" : clauses))
  | any isElse $ drop 1 $ reverse clauses = throwError $ BadSpecialForm "else must be last cond clause" form
  | otherwise = go env clauses
  where
    isElse (List (Atom "else" : _)) = True
    isElse _ = False

    go _ [] = return $ List []
    go env (clause : others) = evalCondClause env clause >>= maybe (go env others) return
eval env form@(List (Atom "case" : key : clauses))
  | any isElse $ drop 1 $ reverse clauses = throwError $ BadSpecialForm "else must be last case clause" form
  | otherwise = eval env key >>= go env clauses
  where
    isElse (List (Atom "else" : _)) = True
    isElse _ = False

    go _ [] _ = return $ List []
    go env (clause : others) key = evalCaseClause env key clause >>= maybe (go env others key) return
eval env (List [Atom "quasiquote", qqTemplate]) = evalQq env qqTemplate >>= return . List
eval env (List (Atom "define" : (List (Atom var : params)) : body)) = makeNormalFunc env params body >>= defineVar env var
eval env (List (Atom "define" : (DottedList (Atom var : params) vararg) : body)) = makeVarArgFunc vararg env params body >>= defineVar env var
eval env (List (Atom "lambda" : List params : body)) = makeNormalFunc env params body
eval env (List (Atom "lambda" : DottedList params vararg : body)) = makeVarArgFunc vararg env params body
eval env (List (Atom "lambda" : vararg@(Atom _) : body)) = makeVarArgFunc vararg env [] body
eval env (List (function : args)) = do
  func <- eval env function
  argVals <- mapM (eval env) args
  apply func argVals
eval _ badForm = throwError $ BadSpecialForm "Unrecognized special form" badForm

evalQq :: Env -> LispVal -> IOThrowsError [LispVal]
evalQq env (List [Atom "unquote", form]) = (: []) <$> eval env form
evalQq env (List [Atom "unquote-splicing", form]) = do
  evaled <- eval env form
  case evaled of
    List vals -> return vals
    otherwise -> throwError $ TypeMismatch "unquote-splicing eval should be a list" evaled
evalQq env (List vals) = concat <$> mapM (evalQq env) vals
evalQq env val = return [val]

evalCondClause :: Env -> LispVal -> IOThrowsError (Maybe LispVal)
evalCondClause env (List (Atom "else" : expressions)) = mapM (eval env) expressions >>= return . safeLast
evalCondClause env (List (test : expressions)) = do
  isTrue <- evalTrue env test
  if isTrue
    then Just . fromMaybe (Bool True) . safeLast <$> mapM (eval env) expressions
    else return Nothing
evalCondClause _ badVal = throwError $ BadSpecialForm "cond" badVal

evalCaseClause :: Env -> LispVal -> LispVal -> IOThrowsError (Maybe LispVal)
evalCaseClause env _ (List (Atom "else" : expressions)) = mapM (eval env) expressions >>= return . safeLast
evalCaseClause env key (List (List datums : expressions)) = do
  matches <- match env key datums
  if matches
    then Just . fromMaybe (Bool True) . safeLast <$> mapM (eval env) expressions
    else return Nothing
  where
    match :: Env -> LispVal -> [LispVal] -> IOThrowsError Bool
    match _ _ [] = return False
    match env key (datum : others) = liftThrows (eqv [key, datum]) >>= evalTrue env >>= bool (match env key others) (return True)
evalCaseClause _ _ badVal = throwError $ BadSpecialForm "case" badVal

apply :: LispVal -> [LispVal] -> IOThrowsError LispVal
apply (PrimitiveFunc func) args = liftThrows $ func args
apply (Func {params, vararg, body, closure}) args =
  if num params /= num args && vararg == Nothing
    then throwError $ NumArgs (num params) args
    else (liftIO $ bindVars closure $ zip params args) >>= bindVarArgs vararg >>= evalBody
  where
    remainingArgs = drop (length params) args
    num = toInteger . length
    evalBody env = liftM last $ mapM (eval env) body
    bindVarArgs arg env = case arg of
      Just argName -> liftIO $ bindVars env [(argName, List $ remainingArgs)]
      Nothing -> return env

-- apply :: String -> [LispVal] -> ThrowsError LispVal
-- -- apply func args = maybe (Bool False) ($ args) $ lookup func primitives
-- apply func args = case lookup func primitives of
--   Just f -> f args
--   Nothing -> throwError $ NotFunction "Unrecognized primitive function args" func

evalTrue :: Env -> LispVal -> IOThrowsError Bool
evalTrue env val = do
  evaled <- eval env val
  case evaled of
    Bool x -> return x
    otherwise -> throwError $ TypeMismatch "bool" val

car :: [LispVal] -> ThrowsError LispVal
car [List (first : others)] = return first
car [DottedList (first : others) _] = return first
car [badArg] = throwError $ TypeMismatch "pair" badArg
car badArgList = throwError $ NumArgs 1 badArgList

cdr :: [LispVal] -> ThrowsError LispVal
cdr [List (first : others)] = return $ List others
cdr [DottedList [x] last] = return last
cdr [DottedList (first : others) last] = return $ DottedList others last
cdr [badArg] = throwError $ TypeMismatch "pair" badArg
cdr badArgList = throwError $ NumArgs 1 badArgList

cons :: [LispVal] -> ThrowsError LispVal
cons [x, List []] = return $ List [x]
cons [x, List y] = return $ List $ [x] ++ y
cons [x, DottedList y yLast] = return $ DottedList ([x] ++ y) yLast
cons [x, y] = return $ DottedList [x] y
cons badArgs = throwError $ NumArgs 2 badArgs

eqv :: [LispVal] -> ThrowsError LispVal
eqv [(Bool arg1), (Bool arg2)] = return $ Bool $ arg1 == arg2
eqv [(Number arg1), (Number arg2)] = return $ Bool $ arg1 == arg2
eqv [(String arg1), (String arg2)] = return $ Bool $ arg1 == arg2
eqv [(Atom arg1), (Atom arg2)] = return $ Bool $ arg1 == arg2
eqv [(DottedList xs x), (DottedList ys y)] = eqv [List $ xs ++ [x], List $ ys ++ [y]]
eqv [(List arg1), (List arg2)] = return $ Bool $ (length arg1 == length arg2) && (and $ map eqvPair $ zip arg1 arg2)
  where
    eqvPair (x1, x2) = case eqv [x1, x2] of
      Left err -> False
      Right (Bool val) -> val
eqv [_, _] = return $ Bool False
eqv badArgList = throwError $ NumArgs 2 badArgList

equal :: [LispVal] -> ThrowsError LispVal
equal [(List arg1), (List arg2)] = return $ Bool $ (length arg1 == length arg2) && (and $ map eqvPair $ zip arg1 arg2)
  where
    eqvPair (x1, x2) = case equal [x1, x2] of
      Left err -> False
      Right (Bool val) -> val
equal [arg1, arg2] =
  let unpacks = [AnyUnpacker unpackBool, AnyUnpacker unpackNum, AnyUnpacker unpackStr]
   in do
        primitiveEquals <- liftM or $ mapM (unpacksEqual arg1 arg2) unpacks
        eqvEquals <- eqv [arg1, arg2]
        eq <-
          return $
            primitiveEquals || case eqvEquals of
              Bool x -> x
              otherwise -> False
        return $ Bool eq

primitives :: [(String, [LispVal] -> ThrowsError LispVal)]
primitives =
  [ ("+", numericBinop (+)),
    ("-", numericBinop (-)),
    ("*", numericBinop (*)),
    ("/", numericBinop div),
    ("mod", numericBinop mod),
    ("quotient", numericBinop quot),
    ("remainder", numericBinop rem),
    ("=", numBoolBinop (==)),
    ("<", numBoolBinop (<)),
    (">", numBoolBinop (>)),
    ("/=", numBoolBinop (/=)),
    (">=", numBoolBinop (>=)),
    ("<=", numBoolBinop (<=)),
    ("&&", boolBoolBinop (&&)),
    ("||", boolBoolBinop (||)),
    ("string=?", strBoolBinop (==)),
    ("string>?", strBoolBinop (>)),
    ("string<?", strBoolBinop (<)),
    ("string<=?", strBoolBinop (<=)),
    ("string>=?", strBoolBinop (>=)),
    ("car", car),
    ("cdr", cdr),
    ("cons", cons),
    ("eq?", eqv),
    ("eqv?", eqv),
    ("equal?", equal),
    ("symbol?", return . isType isSymbol),
    ("string?", return . isType isString),
    ("number?", return . isType isNumber)
  ]

numericBinop :: (Integer -> Integer -> Integer) -> [LispVal] -> ThrowsError LispVal
numericBinop op singleVal@[_] = throwError $ NumArgs 2 singleVal
numericBinop op params = mapM unpackNum params >>= return . Number . foldl1 op

boolBinop :: (LispVal -> ThrowsError a) -> (a -> a -> Bool) -> [LispVal] -> ThrowsError LispVal
boolBinop unpacker op args =
  if length args /= 2
    then throwError $ NumArgs 2 args
    else do
      left <- unpacker $ args !! 0
      right <- unpacker $ args !! 1
      return $ Bool $ left `op` right

numBoolBinop = boolBinop unpackNum

strBoolBinop = boolBinop unpackStr

boolBoolBinop = boolBinop unpackBool

data Unpacker = forall a. (Eq a) => AnyUnpacker (LispVal -> ThrowsError a)

unpacksEqual :: LispVal -> LispVal -> Unpacker -> ThrowsError Bool
unpacksEqual arg1 arg2 (AnyUnpacker unpacker) =
  do
    unpacked1 <- unpacker arg1
    unpacked2 <- unpacker arg2
    return $ unpacked1 == unpacked2
    `catchError` (const $ return False)

unpackNum :: LispVal -> ThrowsError Integer
unpackNum (Number n) = return n
unpackNum (String n) =
  let parsed = reads n
   in if null parsed
        then throwError $ TypeMismatch "number" $ String n
        else return $ fst $ parsed !! 0
unpackNum (List [n]) = unpackNum n
unpackNum notNum = throwError $ TypeMismatch "number" notNum

unpackStr :: LispVal -> ThrowsError String
unpackStr (String s) = return s
unpackStr (Number s) = return $ show s
unpackStr (Bool s) = return $ if s then "#t" else "#f"
unpackStr notString = throwError $ TypeMismatch "string" notString

unpackBool :: LispVal -> ThrowsError Bool
unpackBool (Bool b) = return b
unpackBool notBool = throwError $ TypeMismatch "boolean" notBool

isType :: (LispVal -> Bool) -> [LispVal] -> LispVal
isType isOfType args = Bool (all isOfType args)

isString :: LispVal -> Bool
isString (String _) = True

isSymbol :: LispVal -> Bool
isSymbol (Atom _) = True

isNumber :: LispVal -> Bool
isNumber (Number _) = True

data LispError
  = NumArgs Integer [LispVal]
  | TypeMismatch String LispVal
  | Parser ParseError
  | BadSpecialForm String LispVal
  | NotFunction String String
  | UnboundVar String String
  | Default String

--   deriving (Eq)

showError :: LispError -> String
showError (UnboundVar message varname) = message ++ ": " ++ varname
showError (BadSpecialForm message form) = message ++ ": " ++ show form
showError (NotFunction message func) = message ++ ": " ++ show func
showError (NumArgs expected found) = "Expected " ++ show expected ++ " args : found values " ++ unwordsList found
showError (TypeMismatch expected found) = "Invalid type :expected '" ++ expected ++ "', found " ++ show found
showError (Parser parseErr) = " Parse error at " ++ show parseErr

instance Show LispError where
  show = showError

throwDefaultError :: (MonadError LispError m) => m a
throwDefaultError = throwError (Default "An error has occurred")

strMsgError :: (MonadError LispError m) => String -> m a
strMsgError msg = throwError (Default msg)

type ThrowsError = Either LispError

trapError action = catchError action (return . show)

extractValue :: ThrowsError a -> a
extractValue (Right a) = a

firstJust :: [Maybe a] -> Maybe a
firstJust = join . find isJust

-----------------------------
-- IO Primitives
-----------------------------
type IOPrim = [LispVal] -> IOThrowsError LispVal

ioPrimitives :: [(String, IOPrim)]
ioPrimitives =
  [ ("apply", applyProc),
    ("open-input-file", makePort ReadMode),
    ("open-output-file", makePort WriteMode),
    ("close-input-port", closePort),
    ("close-output-port", closePort),
    ("read", readProc),
    ("write", writeProc),
    ("read-contents", readContents),
    ("read-all", readAll)
  ]

applyProc :: IOPrim
applyProc [func, List args] = apply func args
applyProc (func : args) = apply func args

makePort :: IOMode -> IOPrim
makePort mode [String filename] = liftM Port $ liftIO $ openFile filename mode

closePort :: IOPrim
closePort [Port port] = liftIO $ hClose port >> (return $ Bool True)
closePort _ = return $ Bool False

readProc :: IOPrim
readProc [] = readProc [Port stdin]
readProc [Port port] = (liftIO $ hGetLine port) >>= liftThrows . readExpr

writeProc :: IOPrim
writeProc [obj] = writeProc [obj, Port stdout]
writeProc [obj, Port port] = liftIO $ hPrint port obj >> (return $ Bool True)

readContents :: IOPrim
readContents [String filename] = String <$> (liftIO $ readFile filename)

readAll :: IOPrim
readAll [String filename] = List <$> load filename

-----------------------------
-- IO
-----------------------------

load :: String -> IOThrowsError [LispVal]
load filename = (liftIO $ readFile filename) >>= liftThrows . readExprList

flushStr :: String -> IO ()
flushStr str = putStr str >> hFlush stdout

readPrompt :: String -> IO String
readPrompt prompt = flushStr prompt >> getLine

evalString :: Env -> String -> IO String
evalString env expr = runIOThrows $ liftM show $ (liftThrows $ readExpr expr) >>= eval env

evalAndPrint :: Env -> String -> IO ()
evalAndPrint env expr = evalString env expr >>= putStrLn

until_ :: (Monad m) => (a -> Bool) -> m a -> (a -> m ()) -> m ()
until_ pred prompt action = do
  result <- prompt
  if pred result
    then return ()
    else action result >> until_ pred prompt action

runOne :: [String] -> IO ()
runOne args = do
  let lispArgs = map String $ drop 1 args
  env <- primitiveBindings >>= flip bindVars [("args", List lispArgs)]
  let executed = show <$> eval env (List [Atom "load", String $ args !! 0])
  runIOThrows executed >>= hPutStr stderr

runRepl :: IO ()
runRepl = do
  envRef <- primitiveBindings
  until_ (== "quit") (readPrompt "Lisp>>> ") (evalAndPrint envRef)

-----------------------------
-- State
-----------------------------

type Env = IORef [(String, IORef LispVal)]

type IOThrowsError = ExceptT LispError IO

nullEnv :: IO Env
nullEnv = newIORef []

liftThrows :: ThrowsError a -> IOThrowsError a
liftThrows (Left err) = throwError err
liftThrows (Right val) = return val

runIOThrows :: IOThrowsError String -> IO String
runIOThrows action = runExceptT (trapError action) >>= return . extractValue

isBound :: Env -> String -> IO Bool
isBound envRef var = readIORef envRef >>= return . maybe False (const True) . lookup var

getVars :: Env -> IOThrowsError [(String, LispVal)]
getVars envRef = do
  env <- liftIO $ readIORef envRef
  mapM (traverse $ liftIO . readIORef) env

getVar :: Env -> String -> IOThrowsError LispVal
getVar envRef var = do
  env <- liftIO $ readIORef envRef
  maybe (throwError $ UnboundVar "Getting an unbound variable" var) (liftIO . readIORef) (lookup var env)

setVar :: Env -> String -> LispVal -> IOThrowsError LispVal
setVar envRef var value = do
  env <- liftIO $ readIORef envRef
  maybe (throwError $ UnboundVar "Setting an unbound variable" var) (liftIO . (flip writeIORef value)) (lookup var env)
  return value

defineVar :: Env -> String -> LispVal -> IOThrowsError LispVal
defineVar envRef var value = do
  alreadyDefined <- liftIO $ isBound envRef var
  if alreadyDefined
    then setVar envRef var value >> return value
    else liftIO $ do
      valueRef <- newIORef value
      env <- readIORef envRef
      writeIORef envRef ((var, valueRef) : env)
      return value

bindVars :: Env -> [(String, LispVal)] -> IO Env
bindVars envRef bindings = readIORef envRef >>= extendEnv bindings >>= newIORef
  where
    extendEnv bindings env = liftM (++ env) (mapM addBinding bindings)
    addBinding (var, value) = do
      ref <- newIORef value
      return (var, ref)

primitiveBindings :: IO Env
primitiveBindings = do
  envRef <- nullEnv
  let allPrimitives = map (makeFunc PrimitiveFunc) primitives ++ map (makeFunc IOFunc) ioPrimitives
  bindVars envRef allPrimitives
  where
    makeFunc constructor (var, func) = (var, constructor func)

makeFunc vararg env params body = return $ Func (map showVal params) vararg body env

makeNormalFunc = makeFunc Nothing

makeVarArgFunc = makeFunc . Just . showVal
