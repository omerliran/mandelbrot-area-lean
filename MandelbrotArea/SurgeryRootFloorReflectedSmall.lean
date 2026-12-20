module

public import MandelbrotArea.SurgeryRootFloorInverseSize
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A close contact with an earlier inverse forces a small reflected visit
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open Ramified.Landing.FullPull.Gap
open ContactsAtScale
variable {H μ σ τ ε η : ℝ} {t l : ℕ} {I : Finset ℕ} {f g : ℂ → ℂ}

/-- A contact of order k close to a terminal visit at l forces a
small visit at the complementary time, provided the order k chart
through the critical value is available. -/
public theorem reflected_small (s : c ∉ attracting)
    (h : Hit c l k d g z) (Y : Backward.Inverse c (critical k c) c k R)
    (e : R ≤ ‖critical k c‖) (b : d ≤ η*R) (u : η ≤ 1/2) :
    ‖critical (l-k-1) c‖^2 < 16*scaleCost*‖critical k c‖^2*η := by
  obtain ⟨f,F,a⟩ := Y
  have B : (quad c)^[k] (g 0) = critical l c := by
    rw [h.chart.solves 0 Charts.center_mem,mul_zero,add_zero]
  have d₀ : dist ((quad c)^[k] (g 0)) (critical k c) < η*R := by
    rw [B,dist_comm]
    exact h.interior.trans_le b
  have M : (quad c)^[k] (g 0) ∈ ball (critical k c) R :=
    mem_ball.mpr (d₀.trans_le (mul_le_of_le_one_left F.pos.le (by linarith only [u])))
  obtain ⟨w,_,W,G⟩ := lens_value h.chart F h.inside Charts.center_mem
    (h.reaches.trans a.symm) Charts.center_mem M
  have y : ‖w‖ < η :=
    lt_of_mul_lt_mul_left (G.trans_lt (d₀.trans_eq (mul_comm ..))) F.pos.le
  have v := half_growth F (y.le.trans u)
  have o := h.prior
  rw [W,a,h.base,show l-k = l-k-1+1 by omega,square_distance] at v
  have A : 0 < 4*scaleCost*‖critical k c‖^2 := by
    have := zero_lt_one.trans_le Span.scale_one
    have := norm_pos_iff.mpr (LocalSize.no_zero s k)
    positivity
  have j := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (inverse_size s F a e) y
    (norm_nonneg _) A
  linarith only [v,j]

public lemma inverse_obstruction (p : 0 < d)
    (h : ¬ Backward.Inverse c (critical l c) c l d) :
    ∃ i < l, ∃ g z, Hit c l i d g z := by
  apply ContactsAtScale.first p (le_refl l)
  rwa [Nat.sub_self,show critical 0 c = c from rfl]

end
end MandelbrotArea.Periods.Surgery.RootFloor
