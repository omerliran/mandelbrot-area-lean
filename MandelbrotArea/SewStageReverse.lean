module

public import MandelbrotArea.SewStageBasic

/-!
# Reversing a sewn path at the same joining marks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {γ η : C(I,ℂ)} {M : Set ℂ} {X : Set C(I,ℂ)}

public theorem back_splice (q : γ 1 = η 0) :
    backPath (splice γ η q) = splice (backPath η) (backPath γ)
      ((backPath_one η).trans (q.symm.trans (backPath_zero γ).symm)) := by
  let u : Path (γ 0) (γ 1) := ⟨γ, rfl, rfl⟩
  let w : Path (γ 1) (η 1) := ⟨η, q.symm, rfl⟩
  exact congrArg (fun p : Path (η 1) (γ 0) => p.toContinuousMap) (u.trans_symm w)

public theorem Sewn.reverse (v : Sewn M X γ)
    (r : ∀ ξ ∈ X, backPath ξ ∈ X) : Sewn M X (backPath γ) := by
  induction v with
  | single h => exact .single (r _ h)
  | join _ _ q seam left right =>
    rw [back_splice]
    refine .join right left _ ?_
    rw [backPath_one, ← q]
    exact seam

end MandelbrotArea.Periods.Renorm.Coverage.Surface
