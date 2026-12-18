module

public import MandelbrotArea.SquareCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact polarization or a small input, uniformly over all integer errors
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Factors.Separated
noncomputable section

variable {α : Type} [Fintype α] {u : Input α}
@[expose] public def S (u : Input α) := size (err u)

public lemma S_pos (u : Input α) : 1 ≤ S u := size_pos _

public lemma err_bounds (u : Input α) (a : Aux α) :
    -(S u:ℤ) < err u a ∧ err u a < (S u:ℤ) := by
  have h : (err u a).natAbs + 1 ≤ S u := rank _ _
  omega

public lemma raw_bounds (u : Input α) (i : α) :
    100 * ((raw u i)^2+1) ≤ H u + S u := by
  have h := err_bounds u .origin
  rw [err] at h
  have := room (raw u) i
  omega

public lemma e_le (h : 50 * S u ^ 2 ≤ H u) : 50 * S u ≤ H u :=
  (Nat.mul_le_mul_left 50 (Nat.le_self_pow (by decide) _)).trans h

public lemma single (h : 50 * S u ^ 2 ≤ H u) (i : α) : H u ≤ A u i := by
  have a := (err_bounds u (.positive i)).2
  rw [err] at a
  by_contra! d
  have e := Nat.mul_le_mul_left (H u) (show A u i+1 ≤ H u from d)
  have g : A u i ^ 2 + H u ≤ H u ^ 2 := by nlinarith
  have q : (A u i:ℤ)^2 + (H u:ℤ) ≤ (H u:ℤ)^2 := by exact_mod_cast g
  have := e_le h
  omega

public lemma single_size (h : 50 * S u ^ 2 ≤ H u) (i : α) : 10 * X u i ^ 2 ≤ H u := by
  have p := err_bounds u (.single i)
  rw [err] at p
  have a : X u i ≤ raw u i + S u := by unfold X; omega
  have z := Nat.pow_le_pow_left a 2
  nlinarith [raw_bounds u i,e_le h,S_pos u,sq_nonneg ((raw u i:ℤ)-S u)]

private lemma gap {b t h : ℕ} (p : h+2 ≤ 2*t) (q : t^2 ≤ b^2+h) (r : b^2 ≤ t^2+h) : b = t := by
  rcases lt_trichotomy b t with l|l|l
  · have z := Nat.pow_le_pow_left (show b + 1 ≤ t from l) 2
    have w := Nat.mul_le_mul_left t (show b+1 ≤ t from l)
    nlinarith [Nat.mul_le_mul_left (t+b) (show b+1 ≤ t from l)]
  · exact l
  · have z := Nat.pow_le_pow_left (show t + 1 ≤ b from l) 2
    nlinarith

public theorem good (h : 50 * S u ^ 2 ≤ H u) : Good u := by
  refine ⟨single h,fun i j ↦ ?_⟩
  let t := H u + X u i + X u j
  have ai : A u i = H u + X u i := by unfold X; have := single h i; omega
  have aj : A u j = H u + X u j := by unfold X; have := single h j; omega
  have k : (t:ℤ)^2 + (H u:ℤ)^2 - (A u i:ℤ)^2 - (A u j:ℤ)^2 =
      2 * (X u i:ℤ) * X u j := by
    unfold t
    rw [ai,aj]
    push_cast
    ring
  have m : 0 ≤ 2 * (X u i:ℤ) * X u j := by positivity
  have b : 2 * (X u i:ℤ) * X u j ≤ (H u:ℤ) := by
    have y : 2 * X u i * X u j ≤ H u := by
      nlinarith [single_size h i,single_size h j,sq_nonneg ((X u i:ℤ)-X u j)]
    exact_mod_cast y
  have f := err_bounds u (.lower i j)
  have g := err_bounds u (.upper i j)
  rw [err,polarized] at f
  rw [err] at g
  have q := e_le h
  have u1 := S_pos u
  have p : H u ≤ t := by unfold t; omega
  have r : B u i j = t := by
    apply gap (h:=H u + 2*S u) (by omega)
    · have z : (t:ℤ)^2 ≤ (B u i j:ℤ)^2 + ((↑(H u):ℤ) + 2*S u) := by omega
      exact_mod_cast z
    · have z : (B u i j:ℤ)^2 ≤ (t:ℤ)^2 + ((↑(H u):ℤ) + 2*S u) := by omega
      exact_mod_cast z
  unfold t at r
  omega

public lemma small (f : ¬Good u) (i : α) : raw u i + 1 ≤ S u ^ 2 := by
  have a := mt (good (u:=u)) f
  have e := raw_bounds u i
  have r := Nat.le_self_pow (by decide : 2 ≠ 0) (raw u i)
  have t := Nat.le_self_pow (by decide : 2 ≠ 0) (S u)
  omega

end
end MandelbrotArea.Factors.Separated
