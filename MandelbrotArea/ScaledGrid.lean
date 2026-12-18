module

public import MandelbrotArea.IntegerPi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Arithmetic on certified grids

An integer sequence represents a value from below when its mass
is bounded above by the value and tends to it. Division uses the
upper pi mesh to preserve the one-sided bound.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.PureZeta
noncomputable section

open ArithmeticTerm
variable {f g : ℕ → ℕ} {S T : ℝ}

public structure Below (f : ℕ → ℕ) (S : ℝ) : Prop where
  limit : Tendsto (mass f) atTop (𝓝 S)
  bound : ∀ n, mass f n ≤ S

@[expose] public def reduce (f : ℕ → ℕ) (k n : ℕ) := f n - k*4^n
@[expose] public def byPi (f : ℕ → ℕ) (n : ℕ) := f n * 4^n / upperPi n

public lemma mass_pos (f : ℕ → ℕ) (n : ℕ) : 0 ≤ mass f n := by unfold mass; positivity

public lemma upper_pos (n : ℕ) : 0 < upperPi n := by unfold upperPi; positivity

public lemma divide_bounds (f : ℕ → ℕ) (n : ℕ) :
    mass (byPi f) n ≤ mass f n / mass upperPi n ∧
    mass f n / mass upperPi n - 1/4^n ≤ mass (byPi f) n := by
  have h := floors (f n * 4^n) (upper_pos n)
  have p : 0 < (4:ℝ)^n := by positivity
  have u : (upperPi n:ℝ) ≠ 0 := by exact_mod_cast (upper_pos n).ne'
  have e : mass f n / mass upperPi n =
      (((f n * 4^n:ℕ):ℝ) / upperPi n) / 4^n := by
    unfold mass
    push_cast
    field_simp
  rw [e,sub_le_iff_le_add,mass,byPi,← add_div]
  exact ⟨div_le_div_of_nonneg_right h.1 p.le,div_le_div_of_nonneg_right h.2 p.le⟩

namespace Below

public lemma pi : Below lowerPi π := ⟨low_limit,fun n ↦ (encloses n).1⟩

public lemma add (h : Below f S) (v : Below g T) :
    Below (fun n ↦ f n + g n) (S+T) := by
  have e : mass (fun n ↦ f n + g n) = fun n ↦ mass f n + mass g n :=
    funext fun n ↦ by simp [mass,add_div]
  exact ⟨by rw [e]; exact h.limit.add v.limit,fun n ↦ by
    rw [e]; exact add_le_add (h.bound n) (v.bound n)⟩

public lemma times (h : Below f S) (k : ℕ) :
    Below (fun n ↦ k*f n) (k*S) := by
  have e : mass (fun n ↦ k*f n) = fun n ↦ k*mass f n :=
    funext fun n ↦ by simp [mass,mul_div_assoc]
  exact ⟨by rw [e]; exact h.limit.const_mul (k:ℝ),fun n ↦ by
    rw [e]; exact mul_le_mul_of_nonneg_left (h.bound n) (by positivity)⟩

public lemma subtract (h : Below f S) (k : ℕ) (p : k < S) :
    Below (reduce f k) (S-k) := by
  have e (n) (l : (k:ℝ) ≤ mass f n) : mass (reduce f k) n = mass f n-k := by
    rw [mass,le_div_iff₀ (by positivity)] at l
    have t : k * 4^n ≤ f n := by exact_mod_cast l
    rw [mass,reduce,Nat.cast_sub t,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sub_div,
      mul_div_cancel_right₀ _ (by positivity)]
    rfl
  refine ⟨(h.limit.sub_const k).congr' ?_,fun n ↦ ?_⟩
  · filter_upwards [h.limit.eventually_const_lt p] with n u
    exact (e n u.le).symm
  · rcases le_total (k:ℝ) (mass f n) with l|l
    · rw [e n l]
      linarith [h.bound n]
    rw [mass,div_le_iff₀ (by positivity)] at l
    have z : f n ≤ k * 4^n := by exact_mod_cast l
    rw [mass,reduce,Nat.sub_eq_zero_of_le z,Nat.cast_zero,zero_div]
    exact sub_nonneg.mpr p.le

public lemma divide (h : Below f S) : Below (byPi f) (S/π) := by
  have v := h.limit.div high_limit Real.pi_pos.ne'
  have t := v.sub unit_zero
  rw [sub_zero] at t
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le t v
    (fun _ ↦ (divide_bounds _ _).2) (fun _ ↦ (divide_bounds _ _).1),fun n ↦ ?_⟩
  exact (divide_bounds f n).1.trans
    ((div_le_div_of_nonneg_left (mass_pos f n) Real.pi_pos (encloses n).2).trans
      (div_le_div_of_nonneg_right (h.bound n) Real.pi_pos.le))

end Below

end
end MandelbrotArea.PureZeta
