module

public import MandelbrotArea.DistortionShift
public import MandelbrotArea.DistortionTransfer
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
# A postponed return test independent of the original valence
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

public lemma reflected (v : Pull a R m G) (q : 0 < m) : Pull a R m (-G) := by
  refine ⟨v.ana.neg,fun x y ↦ ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero q.ne'
  rw [iterate_succ_apply,Pi.neg_apply,show quad x (-G x) = quad x (G x) by simp [quad],
    ← iterate_succ_apply]
  exact v.ends x y

public lemma sign_bound (p : 0 < R) (v : critical n a = 0) (q : 0 < m)
    (u : clear a R m) (h : Pull a R m G)
    (e : ∀ x ∈ ball a R, critical n x = G x ∨ critical n x = -G x → x ∈ E)
    (t : E.card ≤ 1) :
    R*‖centerDerivative a n‖ ≤ 202752*π*(‖dyn a n‖*‖G a‖) := by
  have k : ∀ x ∈ ball a R, G x ≠ 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero q.ne'
    exact h.nonzero u (Nat.lt_succ_self _)
  have d : AnalyticOnNhd ℂ (critical n) (ball a R) :=
    fun x _ ↦ (critical_entire n).analyticAt x
  have w := two_graphs d p v h.ana k E e t
  rw [centerDerivative,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  linarith only [mul_le_mul_of_nonneg_left w (norm_nonneg (dyn a n))]

/-- Only the later parameter polynomial needs a bound on its number of roots. -/
public theorem later_bound (p : 0 < R) (v : critical n a = 0) (q : 0 < m)
    (u : clear a R m) (r : (quad a)^[m] z = 0)
    (t : (nearby a R (n+m)).card ≤ 1) :
    R*‖centerDerivative a n‖ ≤ 202752*π*(‖dyn a n‖*‖z‖) := by
  obtain ⟨G,h,k⟩ := Punctures.extend u (mem_ball_self p) le_rfl r
  rw [← k]
  refine sign_bound p v q u h ?_ t
  intro x y w
  exact w.elim (late h y) (late (reflected h q) y)

public theorem earlier_bound (p : 0 < R) (v : critical n a = 0) (l : i < n)
    (u : clear a R (n-i))
    (t : (nearby a R (n+(n-i))).card ≤ 1) :
    R*‖centerDerivative a n‖ ≤ 202752*π*(‖dyn a n‖*‖critical i a‖) := by
  refine later_bound p v (Nat.sub_pos_of_lt l) u ?_ t
  rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l.le,← critical_eq,v]

/-- A short clearance test and a sparse later return. -/
@[expose] public def LaterTest (c : ℂ) (H : ↑components) (K B : ℝ) : Prop :=
  let a := (central H).val
  let n := period H - 1
  ∃ R m z, 0 < R ∧ dist c a ≤ K*R ∧ 0 < m ∧ clear a R m ∧
    (quad a)^[m] z = 0 ∧ ‖dyn a n‖*‖z‖ ≤ B ∧ (nearby a R (n+m)).card ≤ 1

public theorem LaterTest.score (s : LaterTest c H K B) (q : 0 ≤ K) :
    dist c (central H).val * Periods.jac H ≤ K * (202752*π*B) := by
  obtain ⟨R,m,z,p,l,v,u,r,w,t⟩ := s
  have j : R*Periods.jac H ≤ 202752*π*B :=
    (later_bound p (central_hit H).hit v u r t).trans
      (mul_le_mul_of_nonneg_left w (by positivity))
  refine (mul_le_mul_of_nonneg_right l (jac_pos H).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left j q

public theorem later_coverage (q : 0 < K) (b : 0 < B)
    (t : {H | LaterTest c H K B}.Infinite) : Ample c := by
  refine infinite_scores (B:=(K*(202752*π*B))^2) (by positivity) (t.mono ?_)
  intro H e
  exact pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos H).le)
    (LaterTest.score e q.le) _

public theorem later_sequence (q : 0 < K) (b : 0 < B)
    (V : ℕ → ↑components) (i : Injective V)
    (t : ∀ j : ℕ, LaterTest c (V j) K (B*√((j:ℝ)+1))) : Ample c := by
  refine ample_of_scores V i (K:=(K*(202752*π*B))^2) (by positivity) ?_
  intro j
  refine (pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos (V j)).le)
    ((t j).score q.le) 2).trans ?_
  rw [← mul_assoc (202752*π),← mul_assoc K,mul_pow,Real.sq_sqrt (by positivity)]

/-- Failure of coverage forces at least two later centers for every
eligible earlier visit, beyond a common period threshold. -/
public theorem forced_neighbors (h : ¬Ample c) (q : 0 < K) (b : 0 < B) :
    ∀ᶠ j : ℕ in atTop, ∀ H : ↑components, j ≤ period H →
      let a := (central H).val
      let n := period H - 1
      ∀ R i, 0 < R → dist c a ≤ K*R → i < n → clear a R (n-i) →
        ‖dyn a n‖*‖critical i a‖ ≤ B → 2 ≤ (nearby a R (n+(n-i))).card := by
  have d : Set.Finite {H | LaterTest c H K B} :=
    not_infinite.mp (fun t ↦ h (later_coverage q b t))
  have g := (d.eventually_all (p:=fun H j ↦ period H < j)).mpr
    (fun H _ ↦ eventually_gt_atTop (period H))
  filter_upwards [g] with j s H l
  dsimp only
  intro R i p w k u v
  by_contra! t
  refine (s H ⟨R,period H-1-i,critical i (central H).val,p,w,Nat.sub_pos_of_lt k,u,
    ?_,v,by omega⟩).not_ge l
  rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel k.le,← critical_eq,(central_hit H).hit]

end
end MandelbrotArea.Periods.Distortion
