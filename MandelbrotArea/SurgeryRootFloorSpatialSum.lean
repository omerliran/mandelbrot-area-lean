module

public import MandelbrotArea.SurgeryRootFloorMovingSum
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
# Spatial variation of the partial sum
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


/-- Change of the complex sum in the dynamical coordinate, with
the same bound throughout a parameter disk. -/
public theorem spatial_sum :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c a y : ℂ} {n : ℕ} {r T : ℝ}, c ∉ attracting →
      Clear c n r → K*weights c n*dist a c ≤ r^2 →
      dist y a < T → T ≤ r^2/32 →
      ‖(∑ i ∈ Finset.range (n+1), (deriv ((quad a)^[i]) y)⁻¹)-partialSum a (n+1)‖ ≤
        K*weights c n/r^2*T := by
  obtain ⟨A,t,H⟩ := polydisk
  refine ⟨64*A,by linarith only [t],?_⟩
  intro c a y n r T s h e d v
  have P := sq_pos_of_pos h.pos
  have q := dist_nonneg.trans_lt d
  have M := one_le_mul_of_one_le_of_one_le t (weights_one c n)
  have U : dist a c ≤ r^2/16 := by
    linarith only [P,e,mul_le_mul_of_nonneg_right M (dist_nonneg (x:=a) (y:=c))]
  have D : A*weights c n*dist c a ≤ r^2 := by
    rw [dist_comm]
    linarith only [e,P]
  obtain ⟨b,m,G⟩ := H s h
  unfold partialSum
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (8*b i/(r^2/8))*T := by
      apply Finset.sum_le_sum
      intro i l
      obtain ⟨p,B⟩ := G i (Nat.le_of_lt_succ (Finset.mem_range.mp l))
      let g := (deriv ((quad a)^[i]))⁻¹
      have F (z) (Z : z ∈ ball a (r^2/8/2)) :
          deriv ((quad a)^[i]) z ≠ 0 ∧ ‖g z‖ < b i := by
        have E := B a z D (by linarith only [dist_triangle z a c,mem_ball.mp Z,U])
        have n₀ := pos_of_mul_pos_right (one_pos.trans E) p.le
        refine ⟨norm_pos_iff.mp n₀,?_⟩
        simp only [g,Pi.inv_apply,norm_inv]
        rwa [← one_div,div_lt_iff₀ n₀]
      have V : AnalyticOnNhd ℂ g (ball a (r^2/8/2)) :=
        ((iterate_entire a i).deriv.mono (subset_univ _)).inv (fun z Z ↦ (F z Z).1)
      have L := local_variation (by positivity) V (fun z Z ↦ (F z Z).2)
        (by linarith only [v] : T ≤ r^2/8/4) (mem_ball.mpr d)
      simp only [g,Pi.inv_apply,(state a a i).2.deriv] at L
      exact L.le
    _ = 64*(∑ i ∈ Finset.range (n+1), b i)/r^2*T := by
      rw [← Finset.sum_mul,← Finset.sum_div,← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left m (by norm_num : (0:ℝ) ≤ 64)).trans_eq
          (by ring)) P.le) q.le

end
end MandelbrotArea.Periods.Surgery.RootFloor
