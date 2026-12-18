module

public import MandelbrotArea.RadicalPrefix
public import MandelbrotArea.RadicalEnclosure
public import MandelbrotArea.AutomaticLevels
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Only orders at least proportional to the return period can obstruct coverage
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

variable {d : ℕ}

public lemma beta_le (p : Hit a q) : β a ≤ 2 := by
  have lo : -2 < a := by
    by_contra! e
    have y (i : ℕ) (l : 2 ≤ i) : -a ≤ Q a i := by
      induction i, l using Nat.le_induction with
      | base =>
        rw [Q_next,Q_next,Q_zero]
        nlinarith
      | succ i _ ih =>
        rw [Q_next]
        nlinarith
    have k := p.pos
    rcases (show q = 1 ∨ 2 ≤ q by omega) with h|h
    · subst q
      have g := p.vanishes
      rw [Q_next,Q_zero] at g
      linarith
    have g := y q h
    rw [p.vanishes] at g
    linarith
  unfold β
  have h : √(1-4*a) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  linarith

public lemma row_sign (r : Row c d) (l : 1 < d) (k : ℕ) : Q c (1+d*k) ≤ 0 := by
  rcases r.signs (by norm_num) l with h|h
  · have g := h 0
    simp [Q_next,Q_zero] at g
    exact (r.record.negative.not_ge g).elim
  exact h k

public lemma count_row (r : Row c d) (l : 1 < d) (w : Row c q) (e : d*m < q) :
    2*m ≤ count (word w.record.root q) q := by
  let f (k : ℕ) := q-(1+d*k)
  have x (k : ℕ) (u : k ∈ Finset.range m) : 1+d*k < q := by
    have a := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp u) r.pos
    omega
  have y (k : ℕ) (u : k ∈ Finset.range m) :
      delta (word w.record.root q) (f k) 0 = 2 := by
    have h := x k u
    have g : f k = q-(1+d*k)-1+1 := by unfold f; omega
    rw [g,delta,scaled,match_word w (by omega)]
    rw [word,show q-(q-(1+d*k)-1+1)=1+d*k by omega,
      ite_eq_right (not_lt.mpr (row_sign r l k))]
    norm_num
  rw [show (2:ℝ)*m = ∑ _k ∈ Finset.range m, (2:ℝ) by simp [mul_comm],count]
  refine Finset.sum_le_sum_of_injOn f ?_ ?_ (fun k u ↦ (y k u).ge)
    (fun i _ _ ↦ (delta_base (word_signs _ _) _).1)
  · intro i hi j hj g
    have a := x i hi
    have b := x j hj
    apply Nat.mul_left_cancel r.pos
    unfold f at g
    omega
  · intro i hi
    obtain ⟨k,u,rfl⟩ := Finset.mem_image.mp hi
    have a := x k u
    rw [Finset.mem_range]
    unfold f
    omega

public theorem row_initial (r : Row c d) (l : 1 < d) (w : Row c q)
    (h : d * (10 * (n+1)) < q) :
    0 < entries (letters w.record.root q) q n ∧
      40*entries (letters w.record.root q) q n ≤ entries (letters w.record.root q) q (n+1) := by
  apply initial_entries
  have g := count_row r l w h
  push_cast at g
  linarith

public theorem row_comparison (r : Row c d) (l : 1 < d) (w : Row c q)
    (h : d * (10 * (n+1)) < q) :
    4*β w.record.root*(entries (letters w.record.root q) q n:ℝ) <
      (entries (letters w.record.root q) q (n+1):ℝ) := by
  obtain ⟨e,b⟩ := row_initial r l w h
  have v : 0 < (entries (letters w.record.root q) q n:ℝ) := by exact_mod_cast e
  have g : 40*(entries (letters w.record.root q) q n:ℝ) ≤
      (entries (letters w.record.root q) q (n+1):ℝ) := by exact_mod_cast b
  exact (mul_lt_mul_of_pos_right (by linarith only [beta_le w.record.hit]) v).trans_le g

public theorem tail_coverage (r : Row c d) (l : 1 < d)
    (p : ∃ᶠ q in atTop, ∃ w : Row c q, ∀ n : ℕ, q ≤ d * (10 * (n+1)) →
      4*β w.record.root*(entries (letters w.record.root q) q n:ℝ) ≤
        (entries (letters w.record.root q) q (n+1):ℝ)) :
    (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  refine ratio_coverage (p.mono ?_)
  rintro q ⟨w,b⟩
  refine ⟨w,fun n ↦ ?_⟩
  rcases lt_or_ge (d * (10 * (n+1))) q with h|h
  · exact (row_comparison r l w h).le
  · exact b n h

public theorem tail_obstruction (u : InfiniteReturns (c:ℂ)) (h : ¬ Ample (c:ℂ)) :
    ∃ d : ℕ, 1 < d ∧ Row c d ∧ ∀ᶠ q in atTop, ∀ w : Row c q,
      ∃ n : ℕ, q ≤ d * (10 * (n+1)) ∧
        (entries (letters w.record.root q) q (n+1):ℝ) <
          4*β w.record.root*(entries (letters w.record.root q) q n:ℝ) := by
  have m := Envelope.infinite_iff.mp u
  obtain ⟨d,k,w⟩ := frequently_atTop.mp m 2
  have r : Row c d := ⟨m,Or.inr w⟩
  refine ⟨d,k,r,?_⟩
  have g := not_frequently.mp (fun p ↦ h (tail_coverage r k p).2)
  filter_upwards [g] with q e
  intro s
  by_contra! y
  exact e ⟨s,y⟩

public theorem fixed_orders (u : InfiniteReturns (c:ℂ)) (m : ℕ) :
    ∀ᶠ q in atTop, ∀ w : Row c q, ∀ n ≤ m,
      0 < entries (letters w.record.root q) q n ∧
      40*entries (letters w.record.root q) q n ≤ entries (letters w.record.root q) q (n+1) := by
  have t := Envelope.infinite_iff.mp u
  obtain ⟨d,k,w⟩ := frequently_atTop.mp t 2
  have r : Row c d := ⟨t,Or.inr w⟩
  filter_upwards [eventually_gt_atTop (d*(10*(m+1)))] with q e
  intro s n b
  exact row_initial r k s (lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ b))) e)

end Radical

end
end MandelbrotArea.Rigidity.Segment
