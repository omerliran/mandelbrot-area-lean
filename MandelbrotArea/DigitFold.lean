module

public import MandelbrotArea.StraightLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Reading simultaneous expressions by two remainders

Reduction modulo B^T−1 folds exponents modulo T. When the sum of
all coefficients is less than B−1, there is no carry. The following
lemmas allow us to choose the target position of each summand.
-/

open Finset Function

namespace MandelbrotArea.ArithmeticTerm

namespace word

variable {B L D T : ℕ}

public lemma fold_sum {n : ℕ} {f g : ℕ → ℕ}
    (h : ∀ i < L, f i ≡ g i [MOD n]) : (∑ i ∈ range L, f i) ≡ ∑ i ∈ range L, g i [MOD n] := by
  induction L with
  | zero => exact Nat.ModEq.refl _
  | succ L ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (ih (fun i hi ↦ h i (by omega))).add (h L (by omega))

public lemma move (b : 0 < B) {u v : ℕ} (h : u ≡ v [MOD T]) :
    B^u ≡ B^v [MOD B^T-1] := by
  have r (i : ℕ) : B^i ≡ B^(i%T) [MOD B^T-1] := by
    have g := (Nat.modEq_sub (Nat.one_le_pow T B b)).pow (i/T)
    have e := g.mul_left (B^(i%T))
    rwa [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,mul_one] at e
  exact (r u).trans (by rw [show u%T = v%T from h]; exact (r v).symm)

public lemma low {a b m : ℕ} (p : a ≡ b [MOD m]) (q : b < m) : a%m = b :=
  (show a%m = b%m from p).trans (Nat.mod_eq_of_lt q)

public lemma matrix_bound {f z : ℕ → ℕ → ℕ}
    (t : 0 < T) (b : (∑ i ∈ range L, ∑ j ∈ range D, f i j) + 1 < B)
    (e : ∀ i < L, ∀ j < D, z i j < T) :
    (∑ i ∈ range L, ∑ j ∈ range D, f i j * B ^ z i j) < B^T-1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  have p : 0 < B := by omega
  have v := Nat.mul_le_mul_right (B^k) (show (∑ i ∈ range L, ∑ j ∈ range D, f i j) + 2 ≤ B
    from b)
  rw [add_mul,sum_mul,← pow_succ'] at v
  have w : (∑ i ∈ range L, ∑ j ∈ range D, f i j * B ^ z i j) ≤
      ∑ i ∈ range L, (∑ j ∈ range D, f i j) * B^k := by
    apply sum_le_sum
    intro i hi
    rw [sum_mul]
    exact sum_le_sum fun j hj ↦ Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right p (Nat.le_of_lt_succ (e _ (mem_range.mp hi) _ (mem_range.mp hj))))
  have a := Nat.one_le_pow k B p
  simp only [Nat.succ_eq_add_one] at *
  omega

public theorem matrix_fold {f z v : ℕ → ℕ → ℕ}
    (t : 0 < T) (b : (∑ i ∈ range L, ∑ j ∈ range D, f i j) + 1 < B)
    (e : ∀ i < L, ∀ j < D, v i j < T)
    (a : ∀ i < L, ∀ j < D, z i j ≡ v i j [MOD T]) :
    (∑ i ∈ range L, ∑ j ∈ range D, f i j * B ^ z i j) % (B^T-1) =
       ∑ i ∈ range L, ∑ j ∈ range D, f i j * B ^ v i j := by
  exact low (fold_sum fun i hi ↦ fold_sum fun j hj ↦
    (move (by omega) (a i hi j hj)).mul_left (f i j)) (matrix_bound t b e)

public lemma rows (f : ℕ → ℕ → ℕ) (d : 0 < D) (B L : ℕ) :
    word B (L*D) (fun k ↦ f (k/D) (k%D)) =
      ∑ i ∈ range L, ∑ j ∈ range D, f i j * B^(i*D+j) := by
  unfold word
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
    congr 1
    apply sum_congr rfl
    intro j hj
    dsimp only
    rw [mul_comm L D,Nat.mul_add_div d,Nat.div_eq_of_lt (mem_range.mp hj),add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt (mem_range.mp hj)]

public lemma bundle (B L D : ℕ) (d : 0 < D) (f g : ℕ → ℕ) :
    word (B^D) L f * word B D g = word B (L*D) (fun k ↦ f (k/D)*g (k%D)) := by
  rw [rows (fun i j ↦ f i*g j) d]
  rw [word,word,sum_mul]
  refine sum_congr rfl (fun i _ ↦ ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun j _ ↦ ?_)
  rw [← pow_mul,mul_comm D i,pow_add]
  ring

end word

end MandelbrotArea.ArithmeticTerm
