module

public import MandelbrotArea.SurgeryRootFloorSpatialSum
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
# Controlling motion near the parameter diagonal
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


/-- The slope of a moving preimage relative to the diagonal is
close to the *last* complex sum when both the parameter motion
and the final separation are small on the clearance scale. -/
public theorem moving_error :
    ∃ K : ℝ, 32 ≤ K ∧ ∀ {c : ℂ} {n : ℕ} {r : ℝ}, c ∉ attracting → Clear c n r →
      let R := r^2/(K*weights c n)
      Schottky.clear c R n ∧
      ∀ {a : ℂ} {f : ℂ → ℂ} {T : ℝ}, Schottky.Pull c R n f → a ∈ ball c R →
        dist (f a) a < T → T ≤ r^2/32 →
        ‖deriv (id-f) a-partialSum c (n+1)‖ ≤
          K*weights c n/r^2*(T+weights c n*dist a c) := by
  obtain ⟨A,t,F⟩ := spatial_sum
  obtain ⟨B,u,G⟩ := signed_change
  obtain ⟨C,v,H⟩ := bend_disk
  let K := 32+A+B+C
  have p : 32 ≤ K := by unfold K; linarith only [t,u,v]
  have q : 0 < K := by linarith only [p]
  refine ⟨K,p,?_⟩
  intro c n r s h R
  have w := weights_pos c n
  have P := sq_pos_of_pos h.pos
  have W (a) (d : a ∈ ball c R) : K*weights c n*dist a c ≤ r^2 := by
    rw [mul_comm,← le_div_iff₀ (mul_pos q w)]
    exact (mem_ball.mp d).le
  have S : Schottky.clear c R n := by
    intro a D i l
    apply next_nonzero
    apply (H s h _ _ _ l).1
    rw [mem_closedBall,le_div_iff₀ (mul_pos (one_pos.trans_le v) w)]
    have L : C ≤ K := by unfold K; linarith only [t,u]
    linarith only [W _ D,mul_le_mul_of_nonneg_right L
      (mul_nonneg w.le (dist_nonneg (x:=a) (y:=c)))]
  refine ⟨S,?_⟩
  intro a f T Y D d b
  have j := dist_nonneg.trans_lt d
  have M := mul_nonneg w.le (dist_nonneg (x:=a) (y:=c))
  have J : A ≤ K := by unfold K; linarith only [u,v]
  have L : B ≤ K := by unfold K; linarith only [t,v]
  have X : a ∈ closedBall c (r^2/(B*weights c n)) := by
    rw [mem_closedBall,le_div_iff₀ (mul_pos (one_pos.trans_le u) w)]
    linarith only [W _ D,mul_le_mul_of_nonneg_right L M]
  have Z := G s h (S:=weights c n)
    (fun _ l ↦ partialSum_le (Nat.succ_le_succ l)) a X n le_rfl
  have V := F s h (a:=a) (by linarith only [W _ D,mul_le_mul_of_nonneg_right J M]) d b
  rw [moving_sum Y S D]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (partialSum a (n+1)) _).trans
    ((add_le_add V Z).trans ?_)
  rw [mul_add,← mul_assoc _ (weights c n) (dist a c)]
  exact add_le_add
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right J w.le) P.le) j.le)
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right L w.le) P.le) w.le)
      dist_nonneg)

end
end MandelbrotArea.Periods.Surgery.RootFloor
