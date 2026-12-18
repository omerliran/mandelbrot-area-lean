module

public import MandelbrotArea.DistortionZeros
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
# Combining delayed returns and Blaschke products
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


/-- A factor two for every marked center in the half-radius disk.
Only centers of period at most p+m, with p the marked period, are used. -/
public theorem half_product (H : ↑components) (p : 0 < R) (l : m < period H)
    (E : Finset ℂ) (b : 0 ≤ B)
    (u : ∀ z ∈ sphere (central H).val R, ‖dyn z (period H+m)‖ ≤ B)
    (v : ∀ x ∈ E, x ≠ (central H).val ∧ ∃ i < period H+m, critical i x = 0)
    (t : ∀ x ∈ E, x ∈ ball (central H).val (R/2)) :
    R * Periods.jac H * ‖dyn (central H) m‖ * 2^E.card ≤ B := by
  have h := orbit_product H _ p E u v
  rw [Nat.add_comm (period H) m,Nat.add_div_right _ (period_pos H),Nat.div_eq_of_lt l,
    Nat.add_mod_right,Nat.mod_eq_of_lt l,zero_add,pow_one] at h
  have j : (∏ x ∈ E, dist (central H).val x / R) ≤ (1/2:ℝ)^E.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) ?_
    intro x e
    rw [div_le_iff₀ p,dist_comm]
    linarith only [mem_ball.mp (t x e)]
  have w := h.trans (mul_le_mul_of_nonneg_left j b)
  rwa [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)] at w

/-- Evaluate at the original center. Count small preimages over several
different depths, then transfer the count into a single circle estimate. -/
public theorem gain (H : ↑components) (p : 0 < R) (l : m < period H)
    (d : clear (central H).val (R/2) m)
    (I : Finset ℕ) (T : ℕ → Finset ℂ) (j : ∀ i ∈ I, 0 < i ∧ i ≤ m)
    (r : ∀ i ∈ I, ∀ z ∈ T i, (quad (central H).val)^[i] z = 0)
    (s : ∀ i ∈ I, ∀ z ∈ T i, 202752*π*(‖dyn (central H) (period H-1)‖*‖z‖) <
      R/2 * Periods.jac H)
    (b : 0 ≤ B) (u : ∀ z ∈ sphere (central H).val R, ‖dyn z (period H+m)‖ ≤ B) :
    R * Periods.jac H * ‖dyn (central H) m‖ * 2^(∑ i ∈ I, (T i).card) ≤ B := by
  obtain ⟨E,k,w⟩ := delayed_count (by positivity : 0 < R/2)
    (central_hit H).hit d I T j r s
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) k)
    (mul_nonneg (mul_nonneg p.le (jac_pos _).le) (norm_nonneg _))).trans ?_
  apply half_product H p l E b u _ (fun x y ↦ (w x y).1)
  intro x y
  obtain ⟨a,i,e,h⟩ := w x y
  obtain ⟨p',l'⟩ := j i e
  refine ⟨?_,period H-1+i,by omega,h⟩
  have z := nearby_disjoint (n:=period H-1) d (Nat.zero_le _) l' p'.ne
  intro q
  exact Finset.disjoint_left.mp z
    (nearby_iff.mpr ⟨a,by rw [Nat.add_zero,q]; exact (central_hit H).hit⟩)
    (nearby_iff.mpr ⟨a,h⟩)

/-- The threshold in this test does not depend on the unknown score.
Data from several depths allow an exponentially larger boundary bound. -/
public theorem gain_bound (H : ↑components) (p : 0 < R) (l : m < period H)
    (d : clear (central H).val (R/2) m)
    (I : Finset ℕ) (T : ℕ → Finset ℂ) (j : ∀ i ∈ I, 0 < i ∧ i ≤ m)
    (r : ∀ i ∈ I, ∀ z ∈ T i, (quad (central H).val)^[i] z = 0)
    (s : ∀ i ∈ I, ∀ z ∈ T i, 405504*π*(‖dyn (central H) (period H-1)‖*‖z‖) ≤ B)
    (b : 0 ≤ B) (u : ∀ z ∈ sphere (central H).val R, ‖dyn z (period H+m)‖ ≤
      B*‖dyn (central H) m‖*2^(∑ i ∈ I, (T i).card)) :
    R * Periods.jac H ≤ B := by
  by_contra! e
  have w := gain H p l d I T j r (fun i y z t ↦ by linarith only [s i y z t,e])
    (by positivity) u
  have y : 0 < ‖dyn (central H) m‖ :=
    norm_pos_iff.mpr (dyn_before_return (fun i z ↦ (central_hit H).earlier i (by omega)))
  exact e.not_ge ((mul_le_mul_iff_left₀ y).mp ((mul_le_mul_iff_left₀ (by positivity :
    (0:ℝ) < 2^(∑ i ∈ I, (T i).card))).mp w))

@[expose] public def GainTest (c : ℂ) (H : ↑components) (K B : ℝ) : Prop :=
  let a := (central H).val
  let p := period H
  ∃ (R : ℝ) (m : ℕ) (I : Finset ℕ) (T : ℕ → Finset ℂ), 0 < R ∧ dist c a ≤ K*R ∧ m < p ∧
    clear a (R/2) m ∧ (∀ i ∈ I, 0 < i ∧ i ≤ m) ∧
    (∀ i ∈ I, ∀ z ∈ T i, (quad a)^[i] z = 0) ∧
    (∀ i ∈ I, ∀ z ∈ T i, 405504*π*(‖dyn a (p-1)‖*‖z‖) ≤ B) ∧
    ∀ z ∈ sphere a R, ‖dyn z (p+m)‖ ≤ B*‖dyn a m‖*2^(∑ i ∈ I, (T i).card)

public theorem GainTest.score (s : GainTest c H K B) (q : 0 ≤ K) (b : 0 ≤ B) :
    dist c (central H).val * Periods.jac H ≤ K*B := by
  obtain ⟨R,m,I,T,p,w,l,d,j,r,t,u⟩ := s
  refine (mul_le_mul_of_nonneg_right w (jac_pos H).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (gain_bound H p l d I T j r t b u) q

public theorem gain_coverage (q : 0 < K) (b : 0 < B)
    (t : {H | GainTest c H K B}.Infinite) : Ample c := by
  refine infinite_scores (B:=(K*B)^2) (by positivity) (t.mono ?_)
  intro H e
  exact pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos H).le)
    (GainTest.score e q.le b.le) _

end
end MandelbrotArea.Periods.Distortion
