import Jacobian
import Safety
import Robust

/-! # 定理から定理への参照経路を、幅優先探索でたどる -/

open Lean Elab Command

/-- `#path a b`：定理 `a` の証明が `b` にたどり着く最短の参照経路と、各定理のファイルを表示する -/
elab "#path " a:ident b:ident : command => liftCoreM do
  let env ← getEnv
  let s ← realizeGlobalConstNoOverloadWithInfo a
  let g ← realizeGlobalConstNoOverloadWithInfo b
  let mut prev : NameMap Name := {}
  let mut seen : NameSet := NameSet.empty.insert s
  let mut queue := #[s]
  let mut i := 0
  while h : i < queue.size do
    let n := queue[i]
    i := i + 1
    if n == g then break
    if let some c := env.find? n then
      for m in c.getUsedConstantsAsSet do
        unless seen.contains m do
          seen := seen.insert m
          prev := prev.insert m n
          queue := queue.push m
  unless seen.contains g do
    logInfo m!"{a} は {b} に依存していません"
    return
  let mut path := [g]
  while path.head! != s do
    path := (prev.find? path.head!).get! :: path
  logInfo <| MessageData.joinSep (path.map fun n =>
    m!"{n}  [{((env.getModuleFor? n).getD .anonymous)}]") "\n→ "

#path Control.lyapunov_direct exists_deriv_eq_slope
#path Control.lyapunov_direct exists_hasDerivAt_eq_zero
#path Control.separation_charpoly Matrix.det_mul
#path Control.separation_charpoly Real
#path Control.separation_lyapunov isCompact_sphere
