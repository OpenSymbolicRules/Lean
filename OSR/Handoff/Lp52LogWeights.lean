module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp52LogWeights

abbrev v := Expr.var
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev pow := Expr.pow
abbrev ln := Expr.app1 .ln
abbrev exp := Expr.app1 .exp
abbrev neg1 := Expr.int (-1)
abbrev signed (neg : Bool) (x : Expr) := if neg then mul neg1 x else x
abbrev yp := pow (v "x") (v "n")
abbrev y := mul (v "c") yp
abbrev bd (neg : Bool) := mul (signed neg (v "b")) (v "d")
abbrev zpowE (neg : Bool) := pow (v "x") (mul (bd neg) (v "n"))
abbrev angle := mul (v "d") (add (v "a") (mul (v "b") (ln y)))
abbrev weight := pow (mul (v "h") (add (v "e") (mul (v "f") (ln (mul (v "g") (pow (v "x") (v "m"))))))) (v "q")
abbrev body (sh : Bool) := mul weight (.app1 (if sh then .sinh else .cosh) angle)
abbrev residual (neg : Bool) := mul (zpowE neg) weight
abbrev coeff (sh neg : Bool) := mul
  (mul (signed (sh && neg) (exp (mul (signed neg (v "a")) (v "d")))) (pow y (bd neg)))
  (pow (mul (.int 2) (zpowE neg)) neg1)
abbrev result (sh : Bool) := add (mul (coeff sh true) (v "I1")) (mul (coeff sh false) (v "I2"))
abbrev ints : List (String × Expr) := [("I1",residual true),("I2",residual false)]
def mkRule (sh : Bool) : CRule :=
  let file := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m"
  let rev := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"
  let n := if sh then "27" else "28"
  {id := "integration.release4173_6_7_8_r"++n, legacyId := some ("rubi@"++rev++":"++file++":"++n),
   x := "x",shape := .antiderivRec,body := body sh,result := result sh,integrals := ints,
   independent := ["a","b","c","d","e","f","g","h","m","n","q"],conditions := [],
   priority := if sh then 6154 else 6155,
   description := "Split a weighted hyperbolic function of a logarithm into two exponential integrals.",
   provenance := {method := .derived,sources := [{name := "Rubi",revision := some rev,locator := file++"#"++n,license := some "MIT"}]} }
abbrev guard := Cond.int (bd false)
def fixRule (sh : Bool) : CRule := {mkRule sh with id := (mkRule sh).id++"_nondegenerate",conditions := [guard]}
def sinhRule := mkRule true
def coshRule := mkRule false
def sinhFixed := fixRule true
def coshFixed := fixRule false

end OSR.Lp52LogWeights
