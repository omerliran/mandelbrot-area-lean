module

public import MandelbrotArea.SharpGate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A quartic objective whose best value on every unit cell is controlled by its lattice point
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

open LatticeTheta

variable {a b c d u v : ℝ} {α : Type} {x : α → ℝ}

@[expose] public def reward (a b t : ℝ) := a * (2*t - (a+b+1)*t^2)
@[expose] public def ratio (a b : ℝ) := a / (a+b+1)
@[expose] public def goal (a b t : ℝ) :=
  reward (flat a) (flat b) t - 8*((ripple a)^2 + (ripple b)^2)

public lemma reward_le (p : 0 ≤ a) (q : 0 ≤ b) (t : ℝ) : reward a b t ≤ ratio a b := by
  rw [reward,ratio,le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg p (sq_nonneg (1-(a+b+1)*t))]

public lemma reward_eq (a b : ℝ) : reward a b (a+b+1)⁻¹ = ratio a b := by
  unfold reward ratio
  by_cases m : a+b+1 = 0
  · rw [m];simp
  field_simp
  ring

public lemma goal_bound (p : 0 ≤ a) (q : 0 ≤ b) (t : ℝ) :
    goal a b t ≤ ratio (snap a) (snap b) := by
  let A : ℝ := snap a
  let B : ℝ := snap b
  have l : 0 ≤ A := Nat.cast_nonneg _
  have e : 0 ≤ B := Nat.cast_nonneg _
  have j := flat_pos p
  have k := flat_pos q
  have ca : flat a - A ≤ 8*ripple a ^ 2 := (abs_le.mp (approximate p)).2
  have cb : B - flat b ≤ 8*ripple b ^ 2 := by
    unfold B;linarith only [(abs_le.mp (approximate q)).1]
  have s : ratio (flat a) (flat b) - ratio A B ≤ 8*(ripple a ^ 2 + ripple b ^ 2) := by
    rw [ratio,ratio,div_sub_div _ _ (by positivity) (by positivity),
      div_le_iff₀ (by positivity)]
    have y : B+1 ≤ (flat a + flat b + 1)*(A+B+1) := by
      nlinarith
    have z : A ≤ (flat a + flat b + 1)*(A+B+1) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right ca (by positivity : 0 ≤ B+1),
      mul_le_mul_of_nonneg_right cb l,mul_le_mul_of_nonneg_left y (sq_nonneg (ripple a)),
      mul_le_mul_of_nonneg_left z (sq_nonneg (ripple b))]
  change _ ≤ ratio A B
  unfold goal
  linarith only [s,reward_le j k t]

public lemma goal_le (p : 0 ≤ a) (q : 0 ≤ b) (t : ℝ) : goal a b t ≤ 1 := by
  apply (goal_bound p q t).trans
  rw [ratio,div_le_iff₀ (by positivity)]
  linarith only [Nat.cast_nonneg (α:=ℝ) (snap b)]

public lemma goal_hit (m n : ℕ) :
    goal m n ((m:ℝ)+n+1)⁻¹ = ratio m n := by
  simp only [goal,flat_nat,ripple_nat,reward_eq]
  ring

@[expose] public def loss (x : α → ℝ) (l : List (Gate α)) := (l.map (fee x)).sum

public lemma loss_pos (x : α → ℝ) (l : List (Gate α)) : 0 ≤ loss x l := by
  induction l with
  | nil => exact le_rfl
  | cons g l ih => exact add_nonneg (fee_nonneg x g) ih

public lemma loss_valid (u : ∀ i, 0 ≤ x i) {l : List (Gate α)}
    (v : loss x l < 1) : valid (grid x) l := by
  induction l with
  | nil => simp [valid]
  | cons g l ih =>
    rw [valid_cons]
    change fee x g + loss x l < 1 at v
    exact ⟨fee_ok u (by linarith only [v,loss_pos x l]),ih
      (by linarith only [v,fee_nonneg x g])⟩

public lemma loss_zero {y : α → ℕ} {l : List (Gate α)} (u : valid y l) :
    loss (lattice y) l = 0 := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [valid_cons] at u
    change fee (lattice y) g + loss (lattice y) l = 0
    rw [fee_zero u.1,ih u.2,add_zero]

end
end MandelbrotArea.Sharp
