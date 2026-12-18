module

public import MandelbrotArea.PushRingDistortion
public import MandelbrotArea.PeriodCosts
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
# An orbit-only return test with a first-visit correction
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Rings

public lemma load_bound (s : InfiniteReturns c) (u : clearance c n B) (p : 0 < B)
    (l : i ≤ n) : 3 * load c B i ≤ B * (4^i-1) := by
  induction i with
  | zero => simp [load]
  | succ i ih =>
    have a := (Dirichlet.estimates s.exceptional_mem.1 i).1
    have b := u i l
    have e : B^2*‖dyn c i‖/‖critical i c‖ ≤ B * 4^i := by
      rw [div_le_iff₀ (p.trans_le b)]
      linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg B),
        mul_le_mul_of_nonneg_left b (show 0 ≤ B*4^i by positivity)]
    rw [load_succ,pow_succ (4:ℝ) i]
    linarith only [ih (Nat.le_of_succ_le l),e]

/-- The quantity N bounds the number of visits to a disk at the critical value. -/
@[expose] public def Pass (c : ℂ) (n : ℕ) (B : ℝ) (N : ℕ) :=
  2^74*(depth (n+1):ℝ)^8*((n:ℝ)+1)^10*(N:ℝ)^2 * ‖critical n c‖ ≤ B^5

variable {N : ℕ}

public theorem Pass.center (g : Pass c n B N) (s : InfiniteReturns c) (l : 0 < n)
    (u : clearance c n B) (p : 0 < B) (e : i ≤ n) (a : load c B i ≤ 1)
    (t : n ≤ N * (i+1)) :
    ∃ G : ↑components, period G = n+1 ∧ score c G ≤ (288*‖dyn c (n+1)‖)^2 := by
  let k := depth (n+1)
  let ρ := ‖critical n c‖
  have o : 0 < N := Nat.pos_of_ne_zero fun h ↦ by simp [h] at t;omega
  have y : 0 < k := Nat.succ_pos _
  have v : 1 ≤ (k:ℝ)^4 * ((n:ℝ)+1)^8 * (N:ℝ)^2 := by
    repeat' first | apply one_le_mul_of_one_le_of_one_le | apply one_le_pow₀
    all_goals first | exact_mod_cast y | exact_mod_cast o | simp
  have w := (u 0 l).trans (critical_bound s.exceptional_mem.1 0)
  have b : (n:ℝ)^2 ≤ ((n:ℝ)+1)^2 := pow_le_pow_left₀ (by positivity) (by simp) _
  have r : 0 ≤ ρ := norm_nonneg _
  have h : 2^74*(k:ℝ)^8*((n:ℝ)+1)^10*(N:ℝ)^2*ρ ≤ B^5 := g
  have d : 2^35*(k:ℝ)^4*(n:ℝ)^2*ρ ≤ B^2 := by
    linarith only [h,mul_le_mul_of_nonneg_right v
        (show 0 ≤ (k:ℝ)^4*((n:ℝ)+1)^2*ρ by positivity),
      mul_le_mul_of_nonneg_right b (show 0 ≤ (k:ℝ)^4*ρ by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le w 3) (sq_nonneg B),
      show 0 ≤ (k:ℝ)^4*(n:ℝ)^2*ρ by positivity]
  refine visits_center s l l u p y (strength s l u p y d).2 (count s n)
    (load_spaced s u p e a) t ?_
  have f := pow_le_pow_left₀ (by exact le_trans zero_le_one (weights_one c n))
    (no_short s n).mass 2
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_right _ r
  calc
    _ ≤ 2^74*(k:ℝ)^8*((n:ℝ)+1)^2*(N:ℝ)^2*(((n:ℝ)+1)^4)^2 := by
      gcongr
    _ = _ := by ring

end Rings

end
end MandelbrotArea.Periods.Pushforward
