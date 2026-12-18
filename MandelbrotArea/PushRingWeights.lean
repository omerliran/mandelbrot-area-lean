module

public import MandelbrotArea.PushRingGrowth
public import MandelbrotArea.OptimalOrbit
public import MandelbrotArea.DiametricOrbit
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
# Retaining the measured sum of inverse derivatives in the visit bound
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Rings

/-- Keep the actual sum of inverse derivatives up to the close return. -/
@[expose] public def burden (c : ℂ) (n : ℕ) :=
  (depth (n+1):ℝ)^8 * ((n:ℝ)+1)^4 * (weights c n)^2 * ‖critical n c‖

public theorem weight_center (s : InfiniteReturns c) (l : 0 < n)
    (u : clearance c n B) (p : 0 < B) (e : i ≤ n) (a : load c B i ≤ 1)
    (g : 2^76 * burden c n ≤ B^5 * ((i:ℝ)+1)^2) :
    ∃ G : ↑components, period G = n+1 ∧ score c G ≤ (288*‖dyn c (n+1)‖)^2 := by
  obtain ⟨N,t,w⟩ := blocks e
  let k := depth (n+1)
  let ρ := ‖critical n c‖
  have o : 0 < N := Nat.pos_of_ne_zero fun h ↦ by simp [h] at t;omega
  have y : 0 < k := Nat.succ_pos _
  have r : 0 ≤ ρ := norm_nonneg _
  have h : 2^74*(k:ℝ)^8*(n:ℝ)^2*(N:ℝ)^2*(weights c n)^2*ρ ≤ B^5 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < ((i:ℝ)+1)^2)
    apply le_trans _ g
    have b : (n:ℝ)*N*((i:ℝ)+1) ≤ 2*((n:ℝ)+1)^2 := by
      rw [mul_assoc]
      exact (mul_le_mul (show (n:ℝ) ≤ n+1 by simp) w (by positivity)
        (by positivity)).trans_eq (by ring)
    change _ ≤ 2^76*((k:ℝ)^8 * ((n:ℝ)+1)^4 * (weights c n)^2 * ρ)
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) b 2)
      (show 0 ≤ (k:ℝ)^8*(weights c n)^2*ρ by positivity)]
  have v : 1 ≤ (k:ℝ)^4 * (N:ℝ)^2 * (weights c n)^2 := by
    repeat' first | apply one_le_mul_of_one_le_of_one_le | apply one_le_pow₀
    all_goals first | exact_mod_cast y | exact_mod_cast o | exact weights_one _ _
  have w := (u 0 l).trans (critical_bound s.exceptional_mem.1 0)
  have d : 2^35*(k:ℝ)^4*(n:ℝ)^2*ρ ≤ B^2 := by
    linarith only [h,mul_le_mul_of_nonneg_right v
        (show 0 ≤ (k:ℝ)^4*(n:ℝ)^2*ρ by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le w 3) (sq_nonneg B),
      show 0 ≤ (k:ℝ)^4*(n:ℝ)^2*ρ by positivity]
  exact visits_center s l l u p y (strength s l u p y d).2 (count s n)
    (load_spaced s u p e a) t h

public theorem weight_growth (s : InfiniteReturns c) (p : 0 < L) (f : ¬ Ample c) (A : ℝ) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ L → ∀ B, 0 < B → clearance c n B →
      A * B^5 < burden c n := by
  obtain ⟨i,h⟩ := exists_nat_gt (2^76*A)
  obtain ⟨j,r⟩ := Renorm.Recurrence.recurrent s (show 0 < (3:ℝ)/4^i by positivity)
  rw [lt_div_iff₀ (by positivity)] at r
  by_contra! d
  apply f
  apply score_sequence p
  apply (d.and_eventually ((eventually_ge_atTop i).and
    ((eventually_gt_atTop j).and (eventually_gt_atTop 0)))).mono
  rintro n ⟨⟨m,B,b,u,k⟩,v,w,l⟩
  have a : load c B i ≤ 1 := by
    linarith only [load_bound s u b v,b,r,mul_le_mul_of_nonneg_right (u j w)
      (by positivity : (0:ℝ) ≤ 4^i)]
  have e : 2^76*A ≤ ((i:ℝ)+1)^2 := by nlinarith only [h,Nat.cast_nonneg (α:=ℝ) i,sq_nonneg (i:ℝ)]
  refine ⟨m,weight_center s l u b v a ?_⟩
  linarith only [mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ B^5),k]

public theorem weight_coverage (s : InfiniteReturns c) (p : 0 < L)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ L ∧ ∃ B, 0 < B ∧ clearance c n B ∧
      burden c n ≤ A * B^5) : Ample c := by
  by_contra f
  obtain ⟨n,⟨y,B,b,u,v⟩,t⟩ := (h.and_eventually (weight_growth s p f A)).exists
  exact (t y B b u).not_ge v

end Rings

end
end MandelbrotArea.Periods.Pushforward
