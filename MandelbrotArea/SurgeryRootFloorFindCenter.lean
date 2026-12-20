module

public import MandelbrotArea.SurgeryRootFloorInverseScale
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
# Recovering a center from a precritical point
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {ε η T S K : ℝ} {f g F : ℂ → ℂ}


/-- An isolated new precritical scale produces a parameter center.
Isolation is imposed only at strictly earlier depths. -/
public theorem find_center :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c y : ℂ} {n : ℕ} {r δ G : ℝ},
      c ∉ attracting → Clear c n r → (quad c)^[n] y = 0 →
      0 < δ → δ*weights c n ≤ ‖partialSum c (n+1)‖ →
      1 ≤ G → K*G*dist y c ≤ δ^2*r^2 →
      ∃ a, critical n a = 0 ∧ δ*weights c n*dist a c ≤ 3*dist y c ∧
        Schottky.clear c (G*dist a c) n := by
  obtain ⟨K,k,H⟩ := moving_error
  refine ⟨16*K,by linarith only [k],?_⟩
  intro c y n r δ G s h e p l g v
  have u : 0 < dist y c := dist_pos.mpr fun z ↦ by
    rw [z,← critical_eq] at e
    exact LocalSize.no_zero s n e
  have w := weights_pos c n
  have W := mul_pos p w
  have b : δ ≤ 1 := le_of_mul_le_mul_right
    ((l.trans (partialSum_le (le_refl _))).trans_eq (one_mul _).symm) w
  obtain ⟨L,T,J⟩ := inverse_scale p b w u k g v
  let R := r^2/(K*weights c n)
  let S := 3*dist y c/(δ*weights c n)
  have M : G*S < R := by
    unfold S
    rw [← mul_div_assoc]
    exact lt_of_eq_of_lt (by ring) L
  have D : S < R := (le_mul_of_one_le_left (by unfold S; positivity) g).trans_lt M
  obtain ⟨U,V⟩ := H s h
  obtain ⟨f,P,Y⟩ := Schottky.moving U le_rfl e ((by unfold S; positivity : 0 < S).trans D)
  let F := id-f
  have A : AnalyticOnNhd ℂ F (closedBall c S) :=
    (analyticOnNhd_id.sub P.ana).mono (closedBall_subset_ball D)
  have Q : ‖F c‖ = dist y c := by
    simp only [F,Pi.sub_apply,id_eq,Y,← dist_eq_norm,dist_comm c y]
  have I (a) (t : a ∈ ball c S) (z : ‖F a‖ ≤ ‖F c‖) :
      1 < (2/(δ*weights c n))*‖deriv F a‖ := by
    have X : dist (f a) a < 2*dist y c := by
      rw [dist_comm,dist_eq_norm a (f a)]
      change ‖F a‖ < _
      linarith only [Q,z,u]
    have O := V P (ball_subset_ball D.le t) X T
    have N := O.trans (J _ (mem_ball.mp t).le)
    rw [div_mul_eq_mul_div,lt_div_iff₀ W]
    change ‖deriv F a-partialSum c (n+1)‖ ≤ _ at N
    rw [norm_sub_rev] at N
    linarith only [N,W,l,norm_sub_norm_le (partialSum c (n+1)) (deriv F a)]
  have j : 2/(δ*weights c n)*‖F c‖ < S := by
    unfold S
    rw [Q,div_mul_eq_mul_div]
    exact (div_lt_div_iff_of_pos_right W).mpr (by linarith only [u])
  obtain ⟨a,Z,E⟩ := sublevel_zero A (by positivity) j I
  have X := E.trans_lt j
  have B : a ∈ ball c R := mem_ball.mpr (X.trans D)
  have r₀ := P.ends _ B
  rw [← sub_eq_zero.mp (show a-f a = 0 from Z),← critical_eq] at r₀
  refine ⟨a,r₀,?_,fun x Y ↦ U x (ball_subset_ball ?_ Y)⟩
  · rw [mul_comm,← le_div_iff₀ W]
    exact X.le
  exact (mul_le_mul_of_nonneg_left X.le (zero_le_one.trans g)).trans M.le

end
end MandelbrotArea.Periods.Surgery.RootFloor
