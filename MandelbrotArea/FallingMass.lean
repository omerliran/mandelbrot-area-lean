module

public import MandelbrotArea.OddKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A rational probability on the natural numbers

The unnormalized weight is the reciprocal of a product of 163
positive affine factors. Its first two moments telescope. The
variance 1/8 will make the difference of two independent samples
usable as a shift on the odd integers.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.OrdinaryZeta
noncomputable section


open Finset

@[expose] public def strip (n d : ℕ) : ℝ :=
  ∏ k ∈ range d, (9*(n:ℝ)+161+9*k)

public lemma strip_pos (n d : ℕ) : 0 < strip n d :=
  prod_pos fun i _ ↦ by positivity

@[expose] public def mass (n : ℕ) : ℝ := 1 / strip n 163
@[expose] public def normal : ℝ := 1 / (1458 * strip 0 162)

public lemma mass_pos (n : ℕ) : 0 < mass n :=
  one_div_pos.mpr (strip_pos _ _)

public lemma normal_pos : 0 < normal :=
  one_div_pos.mpr (mul_pos (by norm_num) (strip_pos _ _))

private lemma pred (n : ℕ) :
    strip n 163 = strip n 162 * (9*n+1619) := by
  conv_lhs => rw [strip,show 163=162+1 from rfl,prod_range_succ]
  refine congrArg (strip n 162 * ·) ?_
  push_cast
  ring

private lemma next (n : ℕ) :
    strip n 163 = strip (n+1) 162 * (9*n+161) := by
  conv_lhs => rw [strip,show 163=162+1 from rfl,prod_range_succ']
  simp only [strip,Nat.cast_zero,mul_zero,add_zero]
  refine congrArg (· * (9*(n:ℝ)+161)) (prod_congr rfl fun i _ ↦ ?_)
  push_cast
  ring

private def tail (g : ℝ → ℝ) (n : ℕ) := g n / (1458*strip n 162)

private lemma step {g f : ℝ → ℝ} (h : ∀ x, (9*x+1619)*g x-(9*x+161)*g (x+1)=1458*f x)
    (n : ℕ) : tail g n - tail g (n+1) = f n * mass n := by
  have x := (strip_pos n 162).ne'
  have y := (strip_pos (n+1) 162).ne'
  have z := (strip_pos n 163).ne'
  have u : (9*(n:ℝ)+1619)/strip n 163 = 1/strip n 162 := by
    rw [pred]
    field_simp
  have v : (9*(n:ℝ)+161)/strip n 163 = 1/strip (n+1) 162 := by
    rw [next]
    field_simp
  unfold tail mass
  rw [Nat.cast_add,Nat.cast_one,div_mul_eq_div_div,div_mul_eq_div_div,
    div_eq_mul_one_div _ (strip n 162),div_eq_mul_one_div _ (strip (n+1) 162),← u,← v]
  linear_combination h n / (1458 * strip n 163)

private lemma small {g : ℝ → ℝ} (h : ∀ x, 0 ≤ x → 0 ≤ g x ∧ g x ≤ 1458*(x+1)^2) :
    Tendsto (tail g) atTop (𝓝 0) := by
  have s : Tendsto (fun n : ℕ ↦ 1 / ((n:ℝ)+1)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (f := fun n : ℕ ↦ (n:ℝ)) (fun _ ↦ le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds s
    (fun n ↦ div_nonneg (h _ (Nat.cast_nonneg _)).1
      (mul_nonneg (by norm_num) (strip_pos n 162).le)) fun n ↦ ?_
  have e : ((n:ℝ)+1)^3 ≤ strip n 162 := calc
    _ ≤ ((n:ℝ)+1)^162 := pow_le_pow_right₀ (by simp) (by decide)
    _ = ∏ _k ∈ range 162, ((n:ℝ)+1) := by rw [prod_const,card_range]
    _ ≤ strip n 162 := prod_le_prod₀ (fun _ _ ↦ by positivity)
      (fun i _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) i])
  rw [tail,div_le_div_iff₀ (mul_pos (by norm_num) (strip_pos n 162)) (by positivity)]
  have a := mul_le_mul_of_nonneg_right (h _ (Nat.cast_nonneg n)).2
    (show 0 ≤ (n:ℝ)+1 by positivity)
  linarith

public lemma telescope {g f : ℝ → ℝ} (p : ∀ x, 0 ≤ x → 0 ≤ f x)
    (h : ∀ x, (9*x+1619)*g x-(9*x+161)*g (x+1)=1458*f x)
    (u : ∀ x, 0 ≤ x → 0 ≤ g x ∧ g x ≤ 1458*(x+1)^2) :
    HasSum (fun n : ℕ ↦ f n * mass n) (g 0 * normal) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ mul_nonneg (p _ (Nat.cast_nonneg n)) (mass_pos n).le)]
  simp_rw [← step h,sum_range_sub']
  simpa [tail,normal,div_eq_mul_inv] using (tendsto_const_nhds (x := tail g 0)).sub (small u)

public theorem total : HasSum mass normal := by
  simpa using telescope (g := fun _ ↦ 1) (f := fun _ ↦ 1) (by intros; norm_num)
    (by intro; ring) (by intro x h; constructor <;> nlinarith)

public theorem mean : HasSum (fun n : ℕ ↦ (n:ℝ)*mass n) (normal/9) := by
  have h := telescope (g := fun x ↦ 162/161*x+1/9) (f := fun x ↦ x) (fun _ h ↦ h)
    (by intro; ring) (by intro x h; constructor <;> nlinarith)
  convert h using 1
  ring

public theorem second : HasSum (fun n : ℕ ↦ (n:ℝ)^2*mass n) (89/648*normal) := by
  have h := telescope (g := fun x ↦ 81/80*x^2+2979/12880*x+89/648) (f := fun x ↦ x^2)
    (fun _ _ ↦ sq_nonneg _) (by intro; ring) (by intro x h; constructor <;> nlinarith)
  convert h using 1
  ring

end
end MandelbrotArea.OrdinaryZeta
