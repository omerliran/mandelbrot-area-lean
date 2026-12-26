module

public import MandelbrotArea.DiskPairBasic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Recover the unique primary predecessor
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {x a b c y z w : ℂ} {C R : ℂ → ℂ} {P : ℂ ≃ₜ ℂ} {K U Y : Set ℂ}
  {m n h j i k : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}

/-- On the primary cycle the predecessor is fixed, including at the
critical value. -/
public theorem primary_predecessor (d : Cycles m x P) (p : b ∈ labels m x) :
    ∃ i ≤ m, (P ∘ quad x) ((quad x)^[i] 0) = b := by
  obtain ⟨i,v,c⟩ := d.maps.iterate m p
  refine ⟨i,v,?_⟩
  rw [c,← iterate_succ_apply' (P ∘ quad x) m b,d.period p]

public theorem predecessor_unique (d : Cycles m x P) (p : i ≤ m) (q : j ≤ m)
    (e : (P ∘ quad x) ((quad x)^[i] 0) = (P ∘ quad x) ((quad x)^[j] 0)) :
    i = j := by
  apply d.distinct p q
  have u := congrArg ((P ∘ quad x)^[m]) e
  rwa [← iterate_succ_apply,← iterate_succ_apply,d.period ⟨_,p,rfl⟩,d.period ⟨_,q,rfl⟩] at u

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
