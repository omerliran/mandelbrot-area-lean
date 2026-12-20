module

public import MandelbrotArea.SurgeryRootFloorFractionCoverage
public import MandelbrotArea.SurgeryRootFloorShadowFloor
public import MandelbrotArea.RamifiedSmall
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
# Backward radii at every fixed fraction of the orbit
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

public lemma backward_radius (s : c ∈ exceptional) (h : (quad c)^[j] z = 0) :
    1 ≤ 144*16^j*dist z c := by
  obtain ⟨x,hx⟩ := Ramified.root c z
  have e : (quad c)^[j+1] x = 0 := by rw [iterate_succ_apply,hx,h]
  have a := one_le_pow₀ (preimage_floor s (Nat.succ_pos _) e) (n:=2)
  have d : dist z c = ‖x‖^2 := by rw [← hx,dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
  rw [mul_pow,mul_pow,← pow_mul,mul_comm j.succ 2,pow_mul,pow_succ _ j] at a
  rw [d]
  norm_num at a
  linarith only [a]

/-- An arbitrarily short, fixed initial fraction of the orbit
controls the speed of every late return with bounded exit slope. -/
public theorem fraction_rate (b : ℕ) (p : 0 < b) (k : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬ Ample c →
      ∀ᶠ n : ℕ in atTop, ‖dyn c (n+1)‖ ≤ K →
        1 ≤ C*16^(n/b)*‖critical n c‖^2 := by
  obtain ⟨C,u,G⟩ := fraction_failure b k
  refine ⟨144*C,by positivity,?_⟩
  intro c s f
  filter_upwards [G s.2 f] with n g e
  obtain ⟨j,h,z,a,m⟩ := g e _ (Nat.lt_mul_div_succ n p)
  refine (backward_radius s a).trans ?_
  calc
    _ ≤ 144*16^(n/b)*(C*‖critical n c‖^2) := by
      gcongr
      · norm_num
      · omega
    _ = _ := by ring

end
end MandelbrotArea.Periods.Surgery.RootFloor
