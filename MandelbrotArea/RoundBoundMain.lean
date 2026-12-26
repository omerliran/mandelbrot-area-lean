module

public import MandelbrotArea.RoundBoundTest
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
# The diameter comparison gives a uniform outer radius
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {Idx : Type} {S T : Layout Idx} {i : Idx} {f g Q : ℂ → ℂ}
  {K U V W : Set ℂ} {x y z : ℂ} {p q h t r δ : ℝ} {n k j : ℤ}
  {ε α β s u v a b w : ℝ} {N : ℕ} {e : ℂ}
  {B C : ℝ} {L : ℕ} {c : Idx → ℝ}
  {D : Set ℂ}
  {R : ℝ} {J : ℂ → ℂ}

/-- The initial filled disk has bounded outer radius in units of the
final island diameter. Only the two-to-one diameter comparison on the
distinguished pair of islands is used here. -/
public theorem Layout.outer_radius (S : Layout Idx) (i : Idx)
    (a : (0:ℂ) ∈ S.island i) (d : RoomCut (S.width i) h r N L)
    (b : Metric.diam (S.island i) ≤ 2*Metric.diam K) :
    S.pool i h ⊆ ball (0:ℂ) ((2 * Real.exp (2*π) / clearance L)*Metric.diam K) := by
  have l := d.half.trans (half_lt_self one_pos)
  have v : Bornology.IsBounded (S.pool i h) := (S.stripEnd i).bounded l
  have m : (0:ℂ) ∈ S.pool i h := .inl a
  obtain ⟨z,p⟩ := (band_connected d.pos).nonempty
  have ne : (0:ℂ) ≠ S.strip i z := fun e =>
    (S.stripEnd i).misses z (band_thin l.le p) (e ▸ a)
  have u : 0 < Metric.diam (S.pool i h) :=
    Metric.diam_pos ⟨0,m,S.strip i z,.inr ⟨_,p,rfl⟩,ne⟩ v
  have t₀ := S.round_test i a (d.low.trans (by norm_num))
    (by linarith only [d.narrow,d.pos])
    (mul_pos (clearance_pos L) u) (d.core (S.stripEnd i) a)
  intro y j
  apply mem_ball.mpr
  refine (dist_le_diam_of_mem v j m).trans_lt ?_
  rw [div_mul_eq_mul_div,lt_div_iff₀ (clearance_pos L)]
  linarith only [t₀,mul_le_mul_of_nonneg_left b (Real.exp_pos (2*π)).le]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
