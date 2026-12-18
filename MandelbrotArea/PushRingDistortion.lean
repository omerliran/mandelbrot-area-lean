module

public import MandelbrotArea.PushRingVisits
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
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

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Controlling first returns to a critical-value disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Rings

/-- Accumulated relative expansion scaled by the diameter squared in the zero plane. -/
@[expose] public def load (c : ℂ) (B : ℝ) (i : ℕ) :=
  ∑ j ∈ Finset.range i, B^2*‖dyn c j‖/‖critical j c‖

public lemma load_succ (c : ℂ) (B : ℝ) (i : ℕ) :
    load c B (i+1) = load c B i + B^2*‖dyn c i‖/‖critical i c‖ :=
  Finset.sum_range_succ _ _

public lemma load_nonneg (c : ℂ) (B : ℝ) (i : ℕ) : 0 ≤ load c B i :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

public lemma load_mono (c : ℂ) (B : ℝ) : Monotone (load c B) :=
  monotone_nat_of_le_succ fun i ↦ by
    rw [load_succ];exact le_add_of_nonneg_right (by positivity)

public lemma quad_step (c z x : ℂ) :
    dist (quad c z) (quad c x) ≤ dist z x * (2*‖x‖ + dist z x) := by
  rw [dist_eq_norm,dist_eq_norm,show quad c z - quad c x = (z-x)*(x+x+(z-x)) by
    unfold quad;ring,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  linarith only [norm_add_le x x,norm_add_le (x+x) (z-x)]

public lemma step_cost {X Y : ℝ} (x : 0 < X) (y : 0 ≤ Y)
    (b : A ≤ 1) (d : 0 ≤ δ) (h : δ ≤ (1+A)*Y/4) :
    δ * (2*X+δ) ≤ (1+(A+Y/X))*(2*X*Y)/4 := by
  have j := mul_le_mul_of_nonneg_right b y
  have w : δ ≤ Y/2 := by linarith only [j,h]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h x.le,pow_le_pow_left₀ d w 2,sq_nonneg Y]

public lemma track (s : InfiniteReturns c) (d : z ∈ ball c (B^2/4))
    (b : load c B i ≤ 1) :
    dist ((quad c)^[i] z) (critical i c) ≤ (1+load c B i)*(B^2*‖dyn c i‖)/4 := by
  induction i with
  | zero =>
    simpa [load,critical,dyn,orbit] using (mem_ball.mp d).le
  | succ i ih =>
    have w := (load_mono c B (Nat.le_succ i)).trans b
    have h := step_cost (norm_pos_iff.mpr (s.no_center i)) (by positivity)
      w dist_nonneg (ih w)
    rw [load_succ,dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,
      show critical (i+1) c = quad c (critical i c) from rfl,iterate_succ_apply']
    exact (quad_step _ _ _).trans (h.trans_eq (by ring))

public lemma disk_avoids (s : InfiniteReturns c) (u : clearance c n B)
    (d : z ∈ ball c (B^2/4)) (l : i < n) (b : load c B (i+1) ≤ 1) :
    B/2 ≤ ‖(quad c)^[i] z‖ := by
  have w := (load_mono c B (Nat.le_succ i)).trans b
  have v := track s d w
  have x := norm_pos_iff.mpr (s.no_center i)
  rw [load_succ] at b
  have e : B^2*‖dyn c i‖ ≤ ‖critical i c‖ := by
    rw [← div_le_one x]
    linarith only [b,load_nonneg c B i]
  have y := norm_sub_norm_le (critical i c) ((quad c)^[i] z)
  rw [norm_sub_rev,← dist_eq_norm] at y
  linarith only [e,u i l,v,y,mul_le_mul_of_nonneg_right w
    (by positivity : 0 ≤ B^2*‖dyn c i‖)]

public theorem load_spaced (s : InfiniteReturns c) (u : clearance c n B) (p : 0 < B)
    (l : k ≤ n) (b : load c B k ≤ 1) : Spaced c (ball c (B^2/4)) (k+1) := by
  intro z e i o h
  by_contra! v
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero o.ne'
  have w := disk_avoids s u e (i:=i) (by omega) ((load_mono c B (by omega : i+1 ≤ k)).trans b)
  rw [iterate_succ_apply',mem_ball,dist_eq_norm,quad,add_sub_cancel_right,norm_pow] at h
  nlinarith only [h,pow_le_pow_left₀ (by positivity) w 2]

end Rings

end
end MandelbrotArea.Periods.Pushforward
