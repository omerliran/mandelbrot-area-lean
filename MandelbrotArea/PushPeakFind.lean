module

public import MandelbrotArea.PushPeakDisk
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
# A center at the period of a sufficiently small return, without a signed sum hypothesis
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

@[expose] public def expense (A : ℝ) (n : ℕ) := (2048*A*((n:ℝ)+1)^4)^2

public lemma expense_floor (r : 1 ≤ A) (n : ℕ) : 4096*A ≤ expense A n := by
  have k : 1 ≤ ((n:ℝ)+1)^4 := one_le_pow₀ (by simp)
  have e : A ≤ A*((n:ℝ)+1)^4 := le_mul_of_one_le_right (by linarith) k
  unfold expense
  nlinarith only [r,e]

public lemma price (r : 1 ≤ A) (p : 0 ≤ B) (k : B ≤ ((n:ℝ)+1)^4)
    (v : 1 ≤ 20*A*C) (t : 0 ≤ δ) (h : expense A n * δ < R) :
    4096*δ*B^2 < R*C^2 := by
  have e : 0 ≤ A := by linarith
  have c : 0 < C := pos_of_mul_pos_right (zero_lt_one.trans_le v) (by positivity)
  have a := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) v)
    (show 0 ≤ 4096*δ*B^2 by positivity)
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p k 2)
    (show 0 ≤ δ*A^2*C^2 by positivity)
  have f := mul_lt_mul_of_pos_right h (sq_pos_of_pos c)
  unfold expense at f
  linarith only [a,b,f,show 0 ≤ δ*A^2*C^2*(((n:ℝ)+1)^4)^2 by positivity]

namespace Peak
variable (h : Peak c n P A ε) (s : InfiniteReturns c)
include h s

public theorem find (l : 0 < n) (k : ε*((n:ℝ)+1)^4 ≤ 1/2)
    (u : ∀ i < n, R ≤ dist (critical i c) (critical n c))
    (j : expense A n * ‖critical n c‖ < R) :
    ∃ G : ↑components, period G = n+1 ∧ score c G ≤ (288 * ‖dyn c (n+1)‖)^2 := by
  have e := h.factor
  have a := norm_pos_iff.mpr (s.no_center n)
  have f := mul_le_mul_of_nonneg_right (expense_floor e n) a.le
  have p : ‖critical n c‖ ≤ R := by
    linarith only [j,f,a,mul_le_mul_of_nonneg_right e a.le]
  have b : R ≤ 4 := (u 0 l).trans ((dist_le_norm_add_norm _ _).trans
    (by linarith [critical_bound s.exceptional_mem.1 0,critical_bound s.exceptional_mem.1 n]))
  have m := gap_floor s (fun i v ↦ p.trans (u i v))
  have t : 20*A*‖invDyn c n‖ ≤ 1 := by
    linarith only [j,f,b,mul_le_mul_of_nonneg_left m (zero_le_one.trans e)]
  have y := price e (weights_pos c n).le (no_short s n).mass (h.detects s l k t) a.le j
  obtain ⟨_,_,_,ψ,d,r⟩ := gap_charts (a.trans_le p) u
  have z : Renorm.Deep c n ‖deriv ψ 0‖ := by
    rw [r,deep_iff (s.nonzero n)]
    exact y
  obtain ⟨G,t,_,w⟩ := d.deep_center z (s.no_center n)
  exact ⟨G,t,w⟩

end Peak

public theorem score_sequence (p : 0 < L) (h : ∃ᶠ n in atTop,
    ‖dyn c (n+1)‖ ≤ L ∧
      ∃ G : ↑components, period G = n+1 ∧ score c G ≤ (288*‖dyn c (n+1)‖)^2) :
    Ample c := by
  obtain ⟨q,v,e⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp h)
  choose G f t using fun j ↦ (e j).2
  have b : Injective G := fun _ _ y ↦
    v.injective (Nat.succ.inj ((f _).symm.trans ((congrArg period y).trans (f _))))
  apply ample_of_scores G b (by positivity : 0 < (288*L)^2)
  intro i
  exact (t i).trans ((pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (e i).1 (by norm_num : (0:ℝ) ≤ 288)) 2).trans
    (le_mul_of_one_le_right (sq_nonneg _) (by simp)))

end
end MandelbrotArea.Periods.Pushforward
