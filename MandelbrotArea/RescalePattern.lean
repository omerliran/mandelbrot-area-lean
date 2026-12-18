module

public import MandelbrotArea.RescaleJump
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

/-!
# Many separated central returns from one failure of injectivity
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b M K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

@[expose] public def length (B : ℝ) (k : ℕ) : ℝ := (3:ℝ)^k * (2*Real.log B + 16*π)

public lemma length_lower (b : 144 ≤ B) (k : ℕ) :
    2*Real.log B + 16*π ≤ length B k := by
  have u := Real.log_nonneg (show 1 ≤ B by linarith only [b])
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

public lemma length_one (b : 144 ≤ B) (k : ℕ) : 1 ≤ length B k := by
  linarith only [length_lower b k,Real.pi_gt_three,
    Real.log_nonneg (by linarith only [b] : 1 ≤ B)]

public lemma length_next (B : ℝ) (k : ℕ) : length B (k+1) = 3*length B k := by
  unfold length
  rw [pow_succ]; ring

namespace Window
variable (h : Window c n w v L R ε)
include h

/-- The chain is indexed backwards in dynamical time, starting with
a specified significant slope. -/
public theorem descent (b : 144 ≤ B) (f : 16*ε*R ≤ 1) (s : NoShort c n)
    (k : ℕ) (j : ℕ) (l : j < n) (p : length B k ≤ R*slope L j) :
    ∃ T : ℕ → ℕ, T 0 = j ∧ ∀ m < k, Jump c w n B (T (m+1)) (T m) ∧
      Step L ε (T (m+1)) (T m) := by
  induction k generalizing j with
  | zero => exact ⟨fun _ ↦ j,rfl,fun m t ↦ by omega⟩
  | succ k ih =>
    rw [length_next] at p
    have a := length_one b k
    have o := length_lower b k
    have d := Real.log_nonneg (show 1 ≤ B by linarith only [b])
    have e : 12*ε ≤ slope L j := by
      apply le_of_mul_le_mul_left _ h.radius
      linarith only [f,a,p]
    obtain ⟨i,r,g⟩ := h.previous l e (by linarith only [p,o,d,Real.pi_pos])
    have u : length B k ≤ R*slope L i := by
      linarith only [p,mul_le_mul_of_nonneg_left g h.radius.le]
    have q := h.jump b f s l r (by linarith only [g,e,h.error])
      (by linarith only [u,o,Real.pi_pos])
    obtain ⟨T,t,y⟩ := ih i (r.lt.trans l) u
    let S : ℕ → ℕ | 0 => j | m+1 => T m
    refine ⟨S,rfl,?_⟩
    intro m v
    cases m with
    | zero => change Jump c w n B (T 0) j ∧ Step L ε (T 0) j
              rw [t]; exact ⟨q,r⟩
    | succ m => exact y m (by omega)

end Window

/-- An arbitrarily long finite list of separated phases, all sampled
at the same point in a small disk about the critical value. -/
@[expose] public def Pattern (c : ℂ) (n : ℕ) (B : ℝ) (k : ℕ) : Prop :=
  ∃ (r : ℝ) (w : ℂ) (T : ℕ → ℕ), Nearest c n r ∧ w ∈ ball c (Rigidity.safe r) ∧
    T 0 < n ∧ ∀ m < k, Jump c w n B (T (m+1)) (T m)

public theorem generates (o : 0 < r) (s : NoShort c n)
    (u : ∀ i < n, ∀ z ∈ ball x r, (quad c)^[i] z ≠ 0)
    (b : 144 ≤ B) (k : ℕ) (a : 1 ≤ A)
    (t : length B k ≤ A) (l : 48*length B k^2 ≤ A)
    (d : ¬ InjOn ((quad c)^[n]) (ball x (Rigidity.safe r/(16*A)))) :
    ∃ w ∈ ball x (Rigidity.safe r), ∃ T : ℕ → ℕ, T 0 < n ∧
      ∀ m < k, Jump c w n B (T (m+1)) (T m) := by
  let R := length B k
  let ε := (16*R)⁻¹
  have p := (zero_lt_one.trans_le (length_one b k) : 0 < R)
  have v := Rigidity.safe_pos o
  have e : 0 < ε := by unfold ε; positivity
  have y : 3*R ≤ A*ε := by
    unfold ε
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    unfold R
    linarith only [l]
  have f : 16*ε*R ≤ 1 := by
    unfold ε
    exact le_of_eq (by field_simp)
  obtain ⟨w,j',z,L,g⟩ := window_on v a p t e y
    (fun i m z q ↦ u i m z (Rigidity.safe_sub o q)) d
  obtain ⟨j,m,q⟩ := g.peak
  obtain ⟨T,u',q⟩ := g.descent b f s k j m (by rw [q,mul_one])
  exact ⟨w,ball_subset_ball (half_lt_self v).le j',T,u'.trans_lt m,fun i l ↦ (q i l).1⟩

public theorem produces (h : Nearest c n r) (b : 144 ≤ B) (k : ℕ) (a : 1 ≤ A)
    (t : length B k ≤ A) (l : 48*length B k^2 ≤ A)
    (d : ¬ InjOn ((quad c)^[n]) (ball c (Rigidity.safe r/(16*A)))) :
    Pattern c n B k := by
  obtain ⟨w,m,T,x,y⟩ := generates h.positive h.short
    (fun _ i ↦ avoids_early h i) b k a t l d
  exact ⟨r,w,T,h,m,x,y⟩

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
