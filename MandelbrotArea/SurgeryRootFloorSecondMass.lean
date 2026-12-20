module

public import MandelbrotArea.SurgeryRootFloorShortenMass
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
# The mass between visits with a strong second visit
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn
variable {ε T S K : ℝ}

open ReturnJet.Reciprocal.Translation
variable {η θ : ℝ}


open FlightWindow FlightPressure.Chart.Plane.Exchange.Duration.Duo
open FlightPressure.Chart.Plane.Punctured
variable {ν α : ℝ} {h l q : ℕ}

open RigidReturn
open FlightPressure.Chart.Plane (scale_dist)
open Moment (visits)

variable {N : ℕ}

/-- A fixed fraction of the remaining mass lies between two
sufficiently close visits if the second one is strong. -/
public theorem second_mass (b : 1 ≤ B) (t : 1 ≤ T) (g : 0 < η) :
    ∃ δ C : ℝ, 0 < δ ∧ 1 ≤ C ∧ ∀ {c : ℂ} {k i j : ℕ},
      InfiniteReturns c → Shielded c k B → i < j → j ≤ k →
      ‖Moment.point c k i‖ ≤ T → ‖Moment.point c k j‖ ≤ T →
      dist (Moment.point c k j) (Moment.point c k i) ≤ δ →
      η ≤ ‖dyn c (j+1)‖ →
      weights c k-weights c i ≤ C*(weights c j-weights c i) := by
  obtain ⟨d,q,F⟩ := matched_mass b t g (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨r,N,u,H⟩ := Revisit.fixed_spacing b t (show 0 < η/4 by positivity)
  let A := 256*Rescaling.Span.scaleCost*(T^2*B)^2
  let L := 2*A/η
  have U := one_pos.trans_le b
  have V := one_pos.trans_le t
  have S := one_pos.trans_le Rescaling.Span.scale_one
  have p : 0 ≤ L := by unfold L A;positivity
  refine ⟨min d r,max 2 ((1+L)^N),lt_min q u,
    le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_left ..),?_⟩
  intro c k i j s h l z x y w G
  have D := norm_pos_iff.mpr (s.no_center k)
  have X := x
  have Y := y
  rw [Moment.point,norm_div,div_le_iff₀ D] at X Y
  have W := w.trans (min_le_left ..)
  rw [Moment.point,Moment.point,scale_dist,dist_comm,div_le_iff₀ D] at W
  have M (n) (a : n+j ≤ k) :
      η*(weights c (n+j)-weights c j) ≤ 2*‖dyn c (i+1)‖*(weights c (n+i)-weights c i) := by
    have P := (abs_le.mp (F s h z G Y W n a).2).1
    have Q := mul_le_mul_of_nonneg_right G
      (sub_nonneg.mpr (weights_mono c (by omega : j ≤ n+j)))
    linarith only [P,Q]
  have o := sub_nonneg.mpr (weights_mono c l.le)
  rcases le_or_gt (η/4) ‖dyn c (i+1)‖ with B₀|B₀
  · have J := H s h (show Revisit c k i j T (η/4) r from
      ⟨l,z,B₀,x,y,w.trans (min_le_right ..)⟩) u le_rfl
    have A₀ : ‖dyn c (i+1)‖ ≤ A := PhaseTube.shielded_slope s.exceptional_mem.2
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ t) b) (transfer_shield h (l.le.trans z) X)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) o)
    refine shorten_mass p l ?_ N k le_rfl J.le
    intro n a
    unfold L
    rw [div_mul_eq_mul_div,le_div_iff₀ g]
    linarith only [M n a,mul_le_mul_of_nonneg_right A₀
      (sub_nonneg.mpr (weights_mono c (by omega : i ≤ n+i)))]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..) o)
  have J := M (k-j) (by omega)
  rw [Nat.sub_add_cancel z] at J
  apply le_of_mul_le_mul_left _ g
  linarith only [J,mul_le_mul_of_nonneg_right B₀.le
    (sub_nonneg.mpr (weights_mono c (by omega : i ≤ k-j+i))),
    mul_le_mul_of_nonneg_left (weights_mono c (by omega : k-j+i ≤ k)) g.le]

end
end MandelbrotArea.Periods.Surgery.RootFloor
