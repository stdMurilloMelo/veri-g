import VeriG.Syntax

/-!
# Source semantics

Write your design note here: what `Expr.eval` returns, what `none` means,
what the `Exec` relation states, and that it only covers terminating runs.
-/

namespace VeriG

/-! ## Part A: stores and expressions -/

/-- Total store: unassigned variables read as `0`. -/
abbrev Store := Ident → Val

def Store.empty : Store := fun _ => 0

/-- `s.set x v` maps `x` to `v` and agrees with `s` everywhere else. -/
def Store.set (s : Store) (x : Ident) (v : Val) : Store := 
  fun y => if y = x then v else s y

/-- `none` iff some operator application fails (overflow, division by zero). -/
def Expr.eval (s : Store) : Expr → Option Val
  | .const v => some v
  | .var x => some (s x)
  | .unop op e => do
    let v ← Expr.eval s e
    UnOp.eval op v
  | .binop op e₁ e₂ => do
    let v₁ ← Expr.eval s e₁
    let v₂ ← Expr.eval s e₂
    BinOp.eval op v₁ v₂

/-! ## Part B: statements (big-step, with traces) -/

/-- `Exec s st t st'`: running `s` from store `st` terminates in store `st'`,
producing trace `t`. -/
inductive Exec : Stmt → Store → Trace → Store → Prop where
  | skip :
      Exec .skip st [] st
  | assign :
      Expr.eval st e = some v →
      Exec (.assign x e) st [] (st.set x v)
  -- TODO: read       (hint: holds for *every* v; the trace records which one)
  -- TODO: write
  -- TODO: writeStr
  -- TODO: newline
  | seq :
      Exec s₁ st t₁ st₁ →
      Exec s₂ st₁ t₂ st₂ →
      Exec (.seq s₁ s₂) st (t₁ ++ t₂) st₂
  -- TODO: ifstmt, condition true   (what does "true" mean for a Val?)
  -- TODO: ifstmt, condition false
  | whileFalse :
      Expr.eval st c = some 0 →
      Exec (.while c body) st [] st
  -- TODO: whileTrue  (run the body once, then run the *whole loop* again)

end VeriG
