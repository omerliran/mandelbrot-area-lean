module

public import MandelbrotArea.StripBarrierMain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Uniform choice of accuracy for centered stages
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {m n k u : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {r s : ℝ} {b : Sizes}
  {G : ℕ → ℂ → ℂ} {P : ℂ ≃ₜ ℂ} {S T : Layout (Fin (m+1))}
variable {ε a : ℝ} {i j : Fin (m+1)}

/-- With this one accuracy, all pairs of centered layouts are
nested within the required thin bands. -/
@[expose] public def FitsStages (r : ℝ) (b : Sizes) (a ε : ℝ) : Prop :=
  ∀ {m n k : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {s : ℝ} {G : ℕ → ℂ → ℂ},
  Windows.Block r b m n x ψ φ s G k → 2 ≤ m →
  ∀ S : Layout (Fin (m+1)), AtStage S x ψ φ s G k 0 →
  (∀ i, S.chart i 0 = (quad x)^[i.val] 0) →
  ∀ {u : ℕ}, u ≤ 8*(m+1) → ∀ T : Layout (Fin (m+1)), AtStage T x ψ φ s G k u →
  (∀ i, T.chart i 0 = (quad x)^[i.val] 0) →
  ThinEnds S T (fun i => a*T.width i) ε

public theorem fits_stages (b : Sizes) (h : 0 < ε) (e : ε < 1/4) :
    ∃ a r : ℝ, 0 < a ∧ 0 < r ∧ r ≤ 1/2 ∧ FitsStages r b a ε :=
  choose_thin_ends b h e

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
