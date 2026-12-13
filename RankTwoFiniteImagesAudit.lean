module
import Lean
import all RankTwoFiniteImages.Boundary
import all RankTwoFiniteImages.Coefficients
import all RankTwoFiniteImages.Defs
import all RankTwoFiniteImages.Descent
import all RankTwoFiniteImages.Gauss
import all RankTwoFiniteImages.Gaussian
import all RankTwoFiniteImages.Heights
import all RankTwoFiniteImages.Inversion
import all RankTwoFiniteImages.Module
import all RankTwoFiniteImages.Places
import all RankTwoFiniteImages.Plucker
import all RankTwoFiniteImages.Radical
import all RankTwoFiniteImages.Solution

/-! Check every local declaration recursively, including private helpers. -/

open Lean in
run_meta do
  let env ← getEnv
  if (env.getModuleIdx? `RankTwoFiniteImages.Challenge).isSome then throwError "Challenge imported"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  let mut checked : Nat := 0
  for mod in env.header.moduleNames do
    unless (`RankTwoFiniteImages).isPrefixOf mod do continue
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    for d in env.header.moduleData[idx.toNat]!.constants do
      let some c := env.checked.get.find? d.name | throwError "Missing declaration {d.name}"
      total := total + 1
      for ax in ← Lean.collectAxioms c.name do
        unless allowed.contains ax do throwError "Forbidden axiom {ax} in {c.name}"
      if let .thmInfo thm := c then
        let .ok ty := Lean.Kernel.check env {} thm.value | throwError "Rejected {thm.name}"
        unless Lean.Kernel.isDefEqGuarded env {} ty thm.type do throwError "Mismatch {thm.name}"
        checked := checked + 1
  for n in #[``RankTwoFiniteImages.rank2_finite_image_radical_comparison,
    ``RankTwoFiniteImages.rank2_intrinsic_finite_image_inequality,
    ``RankTwoFiniteImages.gaussian_sublist_exact_formula,
    ``RankTwoFiniteImages.gaussian_sublist_unbounded_deficit,
    ``RankTwoFiniteImages.actual_maximum,
    ``RankTwoFiniteImages.denominator_kernel,
    ``RankTwoFiniteImages.recovery_iff,
    ``RankTwoFiniteImages.inverse_three,
    ``RankTwoFiniteImages.coefficient_bound,
    ``RankTwoFiniteImages.present_source,
    ``RankTwoFiniteImages.gaussian_split,
    ``RankTwoFiniteImages.normalized_sum] do
    let ax ← Lean.collectAxioms n
    unless allowed.all ax.contains && ax.all allowed.contains do throwError "Unexpected axioms for {n}"
    logInfo m!"{n} verified with {ax}"
  logInfo m!"Swept {total} declarations and kernel checked {checked} theorem bodies"
  logInfo m!"Inspected {env.header.moduleNames.size} imported modules"
