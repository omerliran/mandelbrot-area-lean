module

public import MandelbrotArea.SatelliteSpeed
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
A second center estimate independent of the outgoing disk radius

The first inequality uses root-to-center distance by choosing a
point on a real multiplier radius. A second estimate, using an
interior disk, transfers that bound to any landing point.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {c x y z : ℂ} {r s K : ℝ} {U V : ↑components}

private lemma combine (x y z : ℂ) :
    dist x z ^ 2 * π ≤ 2*(dist x y ^ 2 * π + dist y z ^ 2 * π) := by
  have v := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ dist_nonneg (dist_triangle x y z) 2) Real.pi_pos.le
  linarith only [v,mul_nonneg (sq_nonneg (dist x y-dist y z)) Real.pi_pos.le]

public lemma AccessAt.root_area (h : AccessAt V c 1 r) :
    dist c (rootPoint V)^2*π ≤ 1024*volume.real V.val := by
  have l : dist c (rootPoint V) ≤ 32*innerRadius V 1 r := by
    rw [innerRadius,rootPoint]
    linarith [h.2]
  linarith only [area_disk h.positive h.disk,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dist_nonneg l 2) Real.pi_pos.le]

@[expose] public def Budget (V : ↑components) (s : ℝ) :=
  (s*speed V 1)^2 * π ≤ volume.real V.val

public theorem budget_jac (h : 0 ≤ s) (p : s*speed V 1*jac V ≤ 1) : Budget V s := by
  have w := pow_le_pow_left₀
    (mul_nonneg (mul_nonneg h (norm_nonneg _)) (jac_pos V).le) p 2
  refine (mul_le_mul_of_nonneg_left (center_estimate V).2 (sq_nonneg (s*speed V 1))).trans ?_
  rw [mul_pow,one_pow] at w
  rw [← mul_assoc]
  exact mul_le_of_le_one_left measureReal_nonneg w

public theorem Step.root_area (u : Step U V r) (p : 0 < s) (v : s ≤ 1) (a : Budget V s) :
    dist (rootPoint V) (central V).val^2 * π ≤
      (288-2*Real.log s)*volume.real V.val := by
  let z := Dirichlet.g V (inward s)
  have t := Dirichlet.point_budget V p (inward_norm v).le
  have j := u.radial_speed p v
  rw [dist_comm] at j
  have y := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dist_nonneg j 2) Real.pi_pos.le
  unfold Budget at a
  linarith only [a,t,y,combine (rootPoint V) z (central V).val]

public theorem Step.landing_area {d : ℝ} (u : Step U V r)
    (h : AccessAt V c 1 d) (p : 0 < s) (v : s ≤ 1) (a : Budget V s) :
    dist c (central V).val^2 * π ≤ (2624-4*Real.log s)*volume.real V.val := by
  linarith only [h.root_area,u.root_area p v a,combine c (rootPoint V) (central V).val]

public theorem Step.linear {d : ℝ} (j : ℕ) (u : Step U V r)
    (h : AccessAt V c 1 d) (p : 0 < K)
    (a : Real.exp (-(K*(j+1))) ≤ d ∨ Budget V (Real.exp (-(K*(j+1))))) :
    dist c (central V).val^2 * π ≤ (4614+4*K)*(j+1)*volume.real V.val := by
  rcases a with l|l
  · refine (h.linear j l).trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have v := u.landing_area h (Real.exp_pos _) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity))) l
  rw [Real.log_exp] at v
  exact v.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) j])
    measureReal_nonneg)

namespace Chain
variable {W : ℕ → ↑components} {ρ : ℕ → ℝ} (h : Chain W ρ)
include h

public theorem mixed (l : Lands W c) {n : ℕ → ℕ} (i : Injective n) (p : 0 < K)
    (a : ∀ j : ℕ, Real.exp (-(K*(j+1))) ≤ ρ (n j+1) ∨
      Budget (W (n j+1)) (Real.exp (-(K*(j+1))))) : Ample c := by
  have u : Injective (fun j ↦ W (n j + 1)) := fun _ _ e ↦ i (Nat.succ.inj (h.inj e))
  exact ample_of_area _ u (show 0 < 4614+4*K by positivity) fun j ↦
    Step.linear j (h (n j)) (h.access l _) p (a j)

public theorem speed_coverage (l : Lands W c) {n : ℕ → ℕ} (i : Injective n) (p : 0 < K)
    (a : ∀ j : ℕ, speed (W (n j+1)) 1*jac (W (n j+1)) ≤ Real.exp (K*(j+1))) :
    Ample c := by
  refine h.mixed l i p fun j ↦ Or.inr (budget_jac (Real.exp_pos _).le ?_)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (a j) (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero])

end Chain

end NeutralCycle

end
end MandelbrotArea.Periods
