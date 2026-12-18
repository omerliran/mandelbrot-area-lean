module

public import MandelbrotArea.DistortionRange
import Mathlib.Analysis.Complex.AbsMax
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
# A product bound using every distinct nearby center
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


/-- Finite Blaschke estimate with no denominators and arbitrary evaluation
point. The marked zeros only need to be distinct. -/
public theorem zero_product (p : a ∈ ball c R) (E : Finset ℂ)
    (d : ∀ z, AnalyticAt ℂ F z) (b : ∀ z ∈ sphere c R, ‖F z‖ ≤ B)
    (v : ∀ x ∈ E, F x = 0) :
    ‖F a‖ * ∏ x ∈ E, ‖flip c x R a‖ ≤ B * ∏ x ∈ E, (R * dist a x) := by
  classical
  have r : 0 < R := dist_nonneg.trans_lt (mem_ball.mp p)
  induction E using Finset.induction_on generalizing F B with
  | empty =>
    simp only [Finset.prod_empty,mul_one]
    have h : AnalyticOnNhd ℂ F (closure (ball c R)) := fun z _ ↦ d z
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      h.differentiableOn.diffContOnCl ?_ (subset_closure p)
    rwa [frontier_ball _ r.ne']
  | @insert x E t ih =>
    let G := fun z ↦ flip c x R z * dslope F x z
    have h : ∀ z, AnalyticAt ℂ G z := fun z ↦
      (analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))).mul
        (d z).dslope
    have y := v x (Finset.mem_insert_self _ _)
    have q (z) : dist z x * ‖dslope F x z‖ = ‖F z‖ := by
      have l := sub_smul_dslope F x z
      rw [smul_eq_mul,y,sub_zero] at l
      rw [dist_eq_norm,← norm_mul,l]
    have w : ∀ z ∈ sphere c R, ‖G z‖ ≤ R*B := by
      intro z e
      rw [show G z = flip c x R z * dslope F x z from rfl,norm_mul,
        on_sphere e,mul_assoc,q]
      exact mul_le_mul_of_nonneg_left (b z e) r.le
    have k : ∀ z ∈ E, G z = 0 := by
      intro z e
      have l : z ≠ x := fun g ↦ t (g ▸ e)
      unfold G
      rw [dslope_of_ne _ l,slope_def_field,v z (Finset.mem_insert_of_mem e),y]
      simp
    have s := ih h w k
    unfold G at s
    rw [norm_mul] at s
    rw [Finset.prod_insert t,Finset.prod_insert t,← q a]
    linarith only [mul_le_mul_of_nonneg_left s (dist_nonneg (x:=a) (y:=x))]

/-- For a disk based at the evaluation point the improvement is the
product of the relative distances, with exponent one per marked root. -/
public theorem disk_product (p : 0 < R) (E : Finset ℂ)
    (d : ∀ z, AnalyticAt ℂ F z) (b : ∀ z ∈ sphere a R, ‖F z‖ ≤ B)
    (v : ∀ x ∈ E, F x = 0) :
    ‖F a‖ ≤ B * ∏ x ∈ E, (dist a x / R) := by
  have l := zero_product (mem_ball_self (x:=a) p) E d b v
  have q (x : ℂ) : ‖flip a x R a‖ = R^2 := by
    simp [LocalSize.flip,Complex.norm_real,abs_of_pos p]
  simp_rw [q] at l
  rw [Finset.prod_const,Finset.prod_mul_distrib,Finset.prod_const,
    ← pow_mul,mul_comm 2, pow_mul,pow_two] at l
  rw [Finset.prod_div_distrib,Finset.prod_const,← mul_div_assoc,
    le_div_iff₀ (by positivity : 0 < R^E.card)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < R^E.card)
  linarith only [l]

public theorem disk_power (p : 0 < R) (E : Finset ℂ)
    (d : ∀ z, AnalyticAt ℂ F z) (b : ∀ z ∈ sphere a R, ‖F z‖ ≤ B)
    (b' : 0 ≤ B) (v : ∀ x ∈ E, F x = 0) (s : ∀ x ∈ E, dist a x ≤ δ*R) :
    ‖F a‖ ≤ B * δ^E.card := by
  refine (disk_product p E d b v).trans (mul_le_mul_of_nonneg_left ?_ b')
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun x _ ↦ by positivity) (fun x t ↦ (div_le_iff₀ p).mpr (s x t))

/-- All earlier centers are zeros of the dynamical derivative at the
specified time. They may have unrelated exact periods. -/
public lemma dyn_vanish (l : i < n) (t : critical i x = 0) : dyn x n = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [dyn_succ]
    rcases (Nat.lt_succ_iff.mp l).eq_or_lt with s|s
    · rw [← s,t,mul_zero,zero_mul]
    rw [ih s,mul_zero]

/-- After dividing out all complete circuits of the marked center, retain
a finite product over any chosen collection of other centers. -/
public theorem orbit_product (H : ↑components) (n : ℕ) (p : 0 < R)
    (E : Finset ℂ) (u : ∀ z ∈ sphere (central H).val R, ‖dyn z n‖ ≤ B)
    (v : ∀ x ∈ E, x ≠ (central H).val ∧ ∃ i < n, critical i x = 0) :
    (R * Periods.jac H)^(n/period H) * ‖dyn (central H) (n%period H)‖ ≤
      B * ∏ x ∈ E, (dist (central H).val x / R) := by
  obtain ⟨g,w,e,y⟩ := remove_cycles H n
  let F := fun z ↦ (R:ℂ)^(n/period H) * g z
  have d : ∀ z, AnalyticAt ℂ F z := fun z ↦ analyticAt_const.mul (w z)
  have b : ∀ z ∈ sphere (central H).val R, ‖F z‖ ≤ B := by
    intro z t
    have h := u z t
    rw [e,norm_mul,norm_pow,← dist_eq_norm,mem_sphere.mp t] at h
    unfold F
    rwa [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg p.le]
  have j : ∀ x ∈ E, F x = 0 := by
    intro x t
    obtain ⟨q,i,l,r⟩ := v x t
    have k := dyn_vanish l r
    rw [e] at k
    unfold F
    rw [(mul_eq_zero.mp k).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr q)),mul_zero]
  have h := disk_product p E d b j
  unfold F at h
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg p.le,y,← mul_assoc,
    ← mul_pow] at h
  exact h

end
end MandelbrotArea.Periods.Distortion
