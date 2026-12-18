module

public import MandelbrotArea.PushChain
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Local mass of all earlier poles, without any separation assumption
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section


variable {a b c z w : ℂ} {i j n : ℕ} {R r t L A B : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H : ℂ → ℂ}

variable {X D : ℕ → ℂ}

public lemma last_le (n : ℕ) (D : ℕ → ℂ) : ‖D n‖ ≤ total n D := by
  rw [total,Finset.sum_range_succ]
  exact le_add_of_nonneg_left (by positivity)

public lemma poles_integrable (n : ℕ) (X D : ℕ → ℂ) (R : ℝ) :
    IntegrableOn (poles n X D) (ball 0 R) :=
  integrable_finsetSum _ (fun _ _ ↦ atom _ _ _ _)

public lemma pushed_integrable (c : ℂ) (n : ℕ) (X D : ℕ → ℂ) :
    IntegrableOn (pushed c n X D) (ball 0 4) :=
  integrable_finsetSum (f:=fun i z ↦ D (i+1)/(z-X (i+1)) - D (i+1)/(z-c)) _
    (fun _ _ ↦ (atom _ _ _ _).sub (atom _ _ _ _))

public lemma atom_local (x y : ℂ) (p : 0 < r) :
    (∫ z in ball (0:ℂ) r, ‖(2*x*y)/(z-x)‖) ≤ 6*π*r^2*‖y‖ := by
  simp_rw [norm_div,norm_mul,Complex.norm_two,div_eq_mul_inv]
  rw [integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_right (pole_local x p) (norm_nonneg y)]

namespace Orbit
variable (s : Orbit c n X D)
include s

public theorem local_mass (p : 0 < r) :
    (∫ z in ball 0 r, ‖poles n X D z‖) ≤ 6*π*r^2*total n D := by
  let f := fun i z ↦ ‖D i / (z-X i)‖
  have a (i) : IntegrableOn (f i) (ball 0 r) := (atom (X i) (D i) 0 r).norm
  have v (i) (_ : i ∈ Finset.range n) := a i
  have b : (∫ z in ball 0 r, ‖poles n X D z‖) ≤
      ∫ z in ball 0 r, ∑ i ∈ Finset.range n, f i z :=
    setIntegral_mono_on (poles_integrable n X D r).norm (integrable_finsetSum _ v)
      measurableSet_ball (fun _ _ ↦ norm_sum_le _ _)
  rw [integral_finsetSum _ v] at b
  rw [total,Finset.sum_range_succ',mul_add,Finset.mul_sum]
  apply b.trans
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum ?_) (by positivity)
  intro i m
  unfold f
  rw [s.slope i (Finset.mem_range.mp m)]
  exact atom_local _ _ p

public theorem lower (j : ‖c‖ ≤ 2) :
    π*‖D n‖^2 ≤ 12*total n D * (∫ z in ball (0:ℂ) 4,
      ‖poles n X D z + D n / z - pushed c n X D z‖) :=
  loss j s.transfer (poles_integrable _ _ _ _) (pushed_integrable _ _ _ _)
    (norm_pos_iff.mpr (s.regular le_rfl)) (last_le _ _) (fun _ p _ ↦ s.local_mass p)

end Orbit

end
end MandelbrotArea.Periods.Pushforward
