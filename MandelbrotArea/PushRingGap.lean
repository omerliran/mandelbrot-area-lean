module

public import MandelbrotArea.PushRingLoad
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
# Quantitative obstructions with a growing separation time
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Rings

public lemma blocks (h : i ≤ n) :
    ∃ N : ℕ, n ≤ N * (i+1) ∧ (N:ℝ)*(i+1) ≤ 2*((n:ℝ)+1) := by
  refine ⟨n/(i+1)+1,?_,?_⟩
  · have q := Nat.mod_add_div n (i+1)
    rw [add_mul,one_mul,mul_comm (n/(i+1))]
    have k := Nat.mod_lt n (show 0 < i+1 by omega)
    omega
  · have v : (n/(i+1)+1)*(i+1) ≤ 2*(n+1) := by
      rw [add_mul,one_mul]
      have k := Nat.div_mul_le_self n (i+1)
      omega
    exact_mod_cast v

@[expose] public def Jump (c : ℂ) (n : ℕ) :=
  ∃ B i, 0 < B ∧ clearance c n B ∧ i ≤ n ∧ load c B i ≤ 1 ∧
    2^76*(depth (n+1):ℝ)^8*((n:ℝ)+1)^12 * ‖critical n c‖ ≤ B^5*((i:ℝ)+1)^2

public theorem Jump.center (h : Jump c n) (s : InfiniteReturns c) (l : 0 < n) :
    ∃ G : ↑components, period G = n+1 ∧ score c G ≤ (288*‖dyn c (n+1)‖)^2 := by
  obtain ⟨B,i,p,u,e,a,g⟩ := h
  obtain ⟨N,t,w⟩ := blocks e
  refine Pass.center (N:=N) ?_ s l u p e a t
  unfold Pass
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((i:ℝ)+1)^2)
  apply le_trans _ g
  have r := pow_le_pow_left₀ (by positivity) w 2
  linarith only [mul_le_mul_of_nonneg_left r
    (show 0 ≤ (depth (n+1):ℝ)^8*((n:ℝ)+1)^10*‖critical n c‖ by positivity)]

public theorem jump_coverage (s : InfiniteReturns c) (p : 0 < L)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ L ∧ Jump c n) : Ample c := by
  apply score_sequence p
  exact (h.and_eventually (eventually_gt_atTop 0)).mono fun _ v ↦
    ⟨v.1.1,v.1.2.center s v.2⟩

public theorem gap_obstruction (s : InfiniteReturns c) (p : 0 < L) (f : ¬ Ample c) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ L → ∀ B, 0 < B → clearance c n B →
      ∀ i ≤ n, load c B i ≤ 1 →
        B^5*((i:ℝ)+1)^2 < 2^76*(depth (n+1):ℝ)^8*((n:ℝ)+1)^12 * ‖critical n c‖ := by
  have h := not_frequently.mp (fun h ↦ f (jump_coverage s p h))
  filter_upwards [h] with n d l B b u i v a
  exact lt_of_not_ge fun t ↦ d ⟨l,B,i,b,u,v,a,t⟩

public theorem simple_jump (s : InfiniteReturns c) (u : clearance c n B)
    (p : 0 < B) (l : i ≤ n) (b : B * 4^i ≤ 3)
    (a : 2^76*(depth (n+1):ℝ)^8*((n:ℝ)+1)^12 * ‖critical n c‖ ≤ B^5*((i:ℝ)+1)^2) :
    Jump c n := ⟨B,i,p,u,l,by linarith only [load_bound s u p l,b,p],a⟩

end Rings

end
end MandelbrotArea.Periods.Pushforward
