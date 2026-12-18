module

public import MandelbrotArea.RescaleRows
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# The four-color obstruction on a closed square
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

namespace Grid
open Paint

@[expose] public def sample (R : ℝ) (n i : ℕ) : ℝ := 2*R/n*i-R

@[expose] public def point (R : ℝ) (n i j : ℕ) : ℂ :=
  ⟨sample R n i, sample R n j⟩

public lemma origin (R : ℝ) (n : ℕ) : sample R n 0 = -R := by simp [sample]

public lemma endAt (R : ℝ) (p : 0 < n) : sample R n n = R := by
  have q : 0 < (n:ℝ) := by exact_mod_cast p
  rw [sample,div_mul_cancel₀ _ q.ne']
  ring

public lemma inside (p : 0 < n) (r : 0 < R) (l : i ≤ n) :
    |sample R n i| ≤ R := by
  have q : 0 < (n:ℝ) := by exact_mod_cast p
  have t := mul_le_mul_of_nonneg_left (show (i:ℝ) ≤ n by exact_mod_cast l)
    (by positivity : 0 ≤ 2*R/n)
  rw [div_mul_cancel₀ _ q.ne'] at t
  rw [sample,abs_le]
  constructor <;> linarith only [t,show 0 ≤ 2*R/n*i by positivity]

public lemma size (p : 0 < n) (r : 0 < R) (l : i ≤ n) (s : j ≤ n) :
    point R n i j ∈ closedBall (0:ℂ) (2*R) := by
  rw [mem_closedBall_zero_iff]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (inside p r l) (inside p r s)).trans_eq (two_mul R).symm)

public lemma change (r : 0 < R) (t : i ≤ k) (l : k ≤ i+1) :
    |sample R n i - sample R n k| ≤ 2*R/n := by
  have a : 0 ≤ 2*R/n := by positivity
  rcases show k=i ∨ k=i+1 by omega with rfl | rfl
  · simpa using a
  rw [sample,sample,Nat.cast_add,Nat.cast_one,abs_le]
  constructor <;> linarith only [a]

public lemma distance (r : 0 < R) (t : i ≤ k) (s : k ≤ i+1)
    (u : j ≤ l) (v : l ≤ j+1) :
    dist (point R n i j) (point R n k l) ≤ 2*(2*R/n) := by
  rw [dist_eq_norm,two_mul]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  exact add_le_add (change r t s) (change r u v)

public theorem rectangle {X : ℂ → Paint} (r : 0 < R) (d : 0 < δ)
    (h : ∀ z ∈ closedBall (0:ℂ) (2*R), ∀ w ∈ closedBall (0:ℂ) (2*R),
      dist z w < δ → Compatible (X z) (X w))
    (a : ∀ z ∈ closedBall (0:ℂ) (2*R), z.re = -R → X z = west)
    (b : ∀ z ∈ closedBall (0:ℂ) (2*R), z.re = R → X z = east)
    (u : ∀ z ∈ closedBall (0:ℂ) (2*R), z.im = -R → X z ≠ roof)
    (v : ∀ z ∈ closedBall (0:ℂ) (2*R), z.im = R → X z ≠ floor) : False := by
  obtain ⟨n,g⟩ := exists_nat_gt (4*R/δ)
  have p : 0 < (n:ℝ) := lt_trans (by positivity) g
  have q : 0 < n := by exact_mod_cast p
  have t : 2*(2*R/n) < δ := by
    rw [← mul_div_assoc,div_lt_iff₀ p]
    linarith only [(div_lt_iff₀ d).mp g]
  apply crossing (X:=fun i j ↦ X (point R n i j)) (n:=n)
  · intro i j k l i₀ i₁ i₂ j₀ j₁ j₂
    exact h _ (size q r (i₀.trans i₂) (j₀.trans j₂)) _ (size q r i₂ j₂)
      ((distance r i₀ i₁ j₀ j₁).trans_lt t)
  · exact fun _ l ↦ a _ (size q r (Nat.zero_le n) l) (origin _ _)
  · exact fun _ l ↦ b _ (size q r le_rfl l) (endAt _ q)
  · exact fun _ l ↦ u _ (size q r l (Nat.zero_le n)) (origin _ _)
  exact fun _ l ↦ v _ (size q r l le_rfl) (endAt _ q)

end Grid

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
