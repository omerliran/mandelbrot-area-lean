module

public import MandelbrotArea.DiskLayerSelection
public import MandelbrotArea.DiskLayerBase
public import MandelbrotArea.DiskLayerApart
public import MandelbrotArea.DiskLayerLink
public import MandelbrotArea.DiskLayerSize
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
# One disjoint disk for each inverse mark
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
  {D E J : ℂ → Set ℂ} {u : ℂ → ℂ} {M : Set ℂ}

/-- All inverse marks over one layer can be treated simultaneously. The
same choice works for both maps and retains every prescribed primary. -/
public theorem next_layer (d : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (p : h+1 ≤ 8*(m+1)) (r : labels m x ⊆ M)
    (l : DiskLayer M D) (v : HasPrimaries m x ψ φ s G k h D) :
    ∃ E, DiskLayer ((P ∘ quad x) ⁻¹' M) E ∧
      HasPrimaries m x ψ φ s G k (h+1) E ∧ DiskLink x P M D E := by
  obtain ⟨J,u,t,o⟩ := select_pairs d p r l v
  exact ⟨_,l.signs t,o,signed_link t⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
