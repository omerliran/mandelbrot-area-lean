module

public import MandelbrotArea.DistortionTargets
public import MandelbrotArea.CenterProducts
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
# Counting postponed critical returns using single moving targets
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

open scoped Classical in
@[expose] public def nearby (a : ℂ) (R : ℝ) (n : ℕ) : Finset ℂ :=
  (CenterCount.params n 0).filter (· ∈ ball a R)

public lemma nearby_iff : x ∈ nearby a R n ↔ x ∈ ball a R ∧ critical n x = 0 := by
  classical
  rw [nearby,Finset.mem_filter,CenterCount.mem (Nat.zero_le _),CenterCount.at_zero,and_comm]

/-- Lifting one dynamical preimage gives a moving point. If the price
at the chosen center is high enough, this moving point must be hit. -/
public theorem preimage_hit (p : 0 < R) (v : critical n a = 0) (q : 0 < m)
    (u : clear a R m) (r : (quad a)^[m] z = 0)
    (b : 25344*π*(nearby a R n).card*(‖dyn a n‖*‖z‖) < R*‖centerDerivative a n‖) :
    ∃ G : ℂ → ℂ, Pull a R m G ∧ G a = z ∧ ∃ x ∈ ball a R, critical n x = G x := by
  obtain ⟨G,h,t⟩ := Punctures.extend u (mem_ball_self p) le_rfl r
  refine ⟨G,h,t,?_⟩
  by_contra! w
  have k : ∀ x ∈ ball a R, G x ≠ 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero q.ne'
    exact h.nonzero u (Nat.lt_succ_self _)
  have s : Avoids n a R id G (nearby a R n) :=
    ⟨p,analyticOnNhd_id,h.ana,k,w,fun _ d e ↦ nearby_iff.mpr ⟨d,e⟩⟩
  have y := s.bound v
  rw [id_eq,deriv_id,norm_one,mul_one,t] at y
  exact b.not_ge y

public lemma late (v : Pull a R m G) (y : x ∈ ball a R) (s : critical n x = G x) :
    x ∈ nearby a R (n+m) := by
  have z : critical (n+m) x = (quad x)^[m] (critical n x) := by
    rw [critical_eq,critical_eq,add_comm,iterate_add_apply]
  exact nearby_iff.mpr ⟨y,by rw [z,s,v.ends x y]⟩

/-- Distinct dynamical points give distinct parameters even if there are
intermediate collisions of *other* critical orbit points. -/
public theorem preimage_count (p : 0 < R) (v : critical n a = 0) (q : 0 < m)
    (u : clear a R m) (T : Finset ℂ)
    (r : ∀ z ∈ T, (quad a)^[m] z = 0)
    (b : ∀ z ∈ T, 25344*π*(nearby a R n).card*(‖dyn a n‖*‖z‖) <
      R*‖centerDerivative a n‖) :
    T.card ≤ (nearby a R (n+m)).card := by
  classical
  choose! G h t x y s using fun z e ↦ preimage_hit p v q u (r z e) (b z e)
  have i : InjOn x T := by
    intro z e w d j
    have a' := (h z e).unique (h w d) u le_rfl (y z e)
      ((s z e).symm.trans (by rw [j,s w d]))
    exact (t z e).symm.trans ((a' (mem_ball_self p)).trans (t w d))
  rw [← Finset.card_image_iff.mpr i]
  apply Finset.card_le_card
  intro c k
  obtain ⟨z,e,rfl⟩ := Finset.mem_image.mp k
  exact late (h z e) (y z e) (s z e)

/-- The two signs already force two different neighbors. -/
public theorem pair (p : 0 < R) (v : critical n a = 0) (q : 0 < m)
    (u : clear a R m) (r : (quad a)^[m] z = 0)
    (b : 25344*π*(nearby a R n).card*(‖dyn a n‖*‖z‖) < R*‖centerDerivative a n‖) :
    2 ≤ (nearby a R (n+m)).card := by
  classical
  have w : z ≠ 0 := by
    intro h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero q.ne'
    rw [h,zero_start] at r
    exact u a (mem_ball_self p) _ (Nat.lt_succ_self _) r
  have d : z ≠ -z := by
    intro h
    exact w (by linear_combination h/2)
  have t : (quad a)^[m] (-z) = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero q.ne'
    rw [iterate_succ_apply,show quad a (-z) = quad a z by simp [quad],← iterate_succ_apply,r]
  have k := preimage_count p v q u {z,-z} (by simp [r,t]) (by simp [b])
  simpa [d] using k

/-- A finite test using only roots of parameter polynomials
and one dynamical preimage. -/
public theorem paired_bound (p : 0 < R) (v : critical n a = 0) (q : 0 < m)
    (u : clear a R m) (r : (quad a)^[m] z = 0)
    (t : (nearby a R (n+m)).card ≤ 1) :
    R*‖centerDerivative a n‖ ≤ 25344*π*(nearby a R n).card*(‖dyn a n‖*‖z‖) :=
  le_of_not_gt (fun e ↦ (by decide : ¬(2:ℕ) ≤ 1) ((pair p v q u r e).trans t))

public theorem orbit_pair (p : 0 < R) (v : critical n a = 0) (l : i < n)
    (u : clear a R (n-i))
    (t : (nearby a R (n+(n-i))).card ≤ 1) :
    R*‖centerDerivative a n‖ ≤ 25344*π*(nearby a R n).card*(‖dyn a n‖*‖critical i a‖) := by
  refine paired_bound p v (Nat.sub_pos_of_lt l) u ?_ t
  rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l.le,← critical_eq,v]

end
end MandelbrotArea.Periods.Distortion
