module

public import MandelbrotArea.DistortionMatch
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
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

/-!
# Blaschke products at the individual costs of all preimages
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

open Renorm.Visits
variable {G : ℂ → ℂ} {R : ℝ} {H : ↑components} {E : Finset ℂ}

open Schottky

open LocalSize
variable {δ : ℝ}

variable {J : ℝ} {α : Type*}


/-- A preimage of depth i contributes a factor proportional to its own
modulus, even when the depths and sizes differ. -/
public theorem matched_product [Fintype α] (H : ↑components) (p : 0 < R)
    (w : m < period H) (u : clear (central H).val R m)
    (i : α → ℕ) (Z : α → ℂ) (k : Injective (fun j ↦ (i j,Z j)))
    (l : ∀ j, 0 < i j ∧ i j ≤ m) (r : ∀ j, (quad (central H).val)^[i j] (Z j) = 0)
    (b : ∀ j, preCost (central H) (period H-1) (Z j) < R*Periods.jac H)
    (q : 0 ≤ B) (s : ∀ x ∈ sphere (central H).val R, ‖dyn x (period H+m)‖ ≤ B) :
    R*Periods.jac H*‖dyn (central H) m‖ ≤
      B * ∏ j, (preCost (central H) (period H-1) (Z j) / (R*Periods.jac H)) := by
  classical
  obtain ⟨L,t,h⟩ := match_all p (central_hit H) u i Z k l r b
  have e : ∀ x ∈ Finset.univ.image L,
      x ≠ (central H).val ∧ ∃ j < period H+m, critical j x = 0 := by
    intro x y
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp y
    have := l j
    exact ⟨(h j).2.1,_,by omega,(nearby_iff.mp (h j).1).2⟩
  have d := orbit_product H _ p _ s e
  rw [Nat.add_comm (period H) m,Nat.add_div_right _ (period_pos H),Nat.div_eq_of_lt w,
    Nat.add_mod_right,Nat.mod_eq_of_lt w,zero_add,pow_one,Finset.prod_image t.injOn] at d
  refine d.trans (mul_le_mul_of_nonneg_left ?_ q)
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) ?_
  intro j _
  rw [div_le_div_iff₀ p (mul_pos p (jac_pos H)),mul_comm _ (Periods.jac H),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h j).2.2 p.le

/-- Contributions are capped at one. No smallness test or matching data
are required in the hypotheses of this inequality. -/
public theorem all_product [Fintype α] (H : ↑components) (p : 0 < R)
    (w : m < period H) (u : clear (central H).val R m)
    (i : α → ℕ) (Z : α → ℂ) (k : Injective (fun j ↦ (i j,Z j)))
    (l : ∀ j, 0 < i j ∧ i j ≤ m) (r : ∀ j, (quad (central H).val)^[i j] (Z j) = 0)
    (q : 0 ≤ B) (s : ∀ x ∈ sphere (central H).val R, ‖dyn x (period H+m)‖ ≤ B) :
    R*Periods.jac H*‖dyn (central H) m‖ ≤
      B * ∏ j, min 1 (preCost (central H) (period H-1) (Z j) / (R*Periods.jac H)) := by
  classical
  let P : α → ℝ := fun j ↦ preCost (central H) (period H-1) (Z j)
  let A := fun j ↦ P j < R*Periods.jac H
  let F := fun j ↦ min 1 (P j / (R*Periods.jac H))
  let X := {j // A j}
  have k' : Injective (fun j : X ↦ (i j,Z j)) :=
    fun _ _ e ↦ Subtype.ext (k e)
  have t := matched_product H p w u (fun j : X ↦ i j) (fun j : X ↦ Z j) k'
    (fun j ↦ l j) (fun j ↦ r j) (fun j ↦ j.property) q s
  change _ ≤ B * ∏ j, F j
  rw [← Fintype.prod_subtype_mul_prod_subtype A F]
  have d := mul_pos p (jac_pos H)
  have e : (∏ j : {j // ¬A j}, F j) = 1 := Finset.prod_eq_one fun j _ ↦
    min_eq_left ((one_le_div d).mpr (le_of_not_gt j.property))
  rw [e,mul_one]
  refine t.trans_eq (congrArg (B * ·) (Finset.prod_congr rfl ?_))
  intro j _
  exact (min_eq_right ((div_le_one d).mpr (le_of_lt j.property))).symm

/-- Test at a prescribed level K. The quantities on the left of the
test involve only critical orbits, preimages and a single circle bound. -/
public theorem weighted_bound [Fintype α] (H : ↑components) (p : 0 < R)
    (w : m < period H) (u : clear (central H).val R m)
    (i : α → ℕ) (Z : α → ℂ) (k : Injective (fun j ↦ (i j,Z j)))
    (l : ∀ j, 0 < i j ∧ i j ≤ m) (r : ∀ j, (quad (central H).val)^[i j] (Z j) = 0)
    (q : 0 ≤ B) (s : ∀ x ∈ sphere (central H).val R, ‖dyn x (period H+m)‖ ≤ B)
    (d : 0 < K)
    (t : B * ∏ j, min 1 (preCost (central H) (period H-1) (Z j) / K) ≤
      K * ‖dyn (central H) m‖) : R*Periods.jac H ≤ K := by
  by_contra! e
  have a' : 0 < ‖dyn (central H) m‖ :=
    norm_pos_iff.mpr (dyn_before_return (fun j h ↦ (central_hit H).earlier j (by omega)))
  have y := all_product H p w u i Z k l r q s
  apply (mul_lt_mul_of_pos_right e a').not_ge
  refine y.trans (le_trans (mul_le_mul_of_nonneg_left ?_ q) t)
  refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
  · unfold preCost
    have := jac_pos H
    positivity
  · exact min_le_min le_rfl (div_le_div_of_nonneg_left
      (by unfold preCost; positivity) d e.le)

/-- A simpler version in which very remote preimages can weaken the
test. It can be useful when taking a product over a complete fiber. -/
public theorem full_bound [Fintype α] (H : ↑components) (p : 0 < R)
    (w : m < period H) (u : clear (central H).val R m)
    (i : α → ℕ) (Z : α → ℂ) (k : Injective (fun j ↦ (i j,Z j)))
    (l : ∀ j, 0 < i j ∧ i j ≤ m) (r : ∀ j, (quad (central H).val)^[i j] (Z j) = 0)
    (q : 0 ≤ B) (s : ∀ x ∈ sphere (central H).val R, ‖dyn x (period H+m)‖ ≤ B)
    (d : 0 < K)
    (t : B * ∏ j, (preCost (central H) (period H-1) (Z j) / K) ≤
      K * ‖dyn (central H) m‖) : R*Periods.jac H ≤ K := by
  refine weighted_bound H p w u i Z k l r q s d (le_trans ?_ t)
  apply mul_le_mul_of_nonneg_left _ q
  exact Finset.prod_le_prod₀ (fun j _ ↦ by unfold preCost; positivity)
    (fun _ _ ↦ min_le_right _ _)

end
end MandelbrotArea.Periods.Distortion
