module

public import MandelbrotArea.DistortionEnvelope
public import Mathlib.Analysis.Complex.JensenFormula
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
# Geometric means of entire functions on parameter circles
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

open Susceptibility

open MeasureTheory MeromorphicOn Real


/-- Geometric mean on a circle. We apply it to nonzero entire functions
so that the isolated point values of log at zeros are irrelevant. -/
@[expose] public def mean (a : ℂ) (R : ℝ) (F : ℂ → ℂ) : ℝ :=
  Real.exp (circleAverage (fun x ↦ Real.log ‖F x‖) a R)

public lemma mean_pos : 0 < mean a R F := Real.exp_pos _

public theorem mean_lower (p : 0 < R) (d : ∀ z, AnalyticAt ℂ F z) (v : F a ≠ 0) :
    ‖F a‖ ≤ mean a R F := by
  have h : AnalyticOnNhd ℂ F (closedBall a |R|) := fun z _ ↦ d z
  rw [mean,h.circleAverage_log_norm p.ne' v]
  refine le_trans (le_of_eq (Real.exp_log (norm_pos_iff.mpr v)).symm)
    (Real.exp_le_exp.mpr (le_add_of_nonneg_left ?_))
  apply finsum_nonneg
  intro x
  by_cases l : x ∈ closedBall a |R|
  · by_cases b : x = a
    · subst x
      rw [h.divisor_apply (by simp),(d a).analyticOrderAt_eq_zero.mpr v]
      simp
    apply mul_nonneg (mod_cast h.divisor_nonneg ..)
    apply Real.log_nonneg
    rw [← div_eq_mul_inv,one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm b)))]
    rwa [mem_closedBall,dist_eq_norm',abs_of_pos p] at l
  simp [l]

public lemma away (d : ∀ z, AnalyticAt ℂ F z) (v : ∃ z, F z ≠ 0) :
    ∀ᶠ x in codiscreteWithin (sphere a |R|), F x ≠ 0 := by
  have h : AnalyticOnNhd ℂ F univ := fun z _ ↦ d z
  obtain ⟨z,w⟩ := v
  refine (h.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).elim
    (fun e ↦ (w (e (mem_univ z))).elim) ?_
  exact fun b ↦ b.filter_mono (codiscreteWithin_mono (subset_univ _))

public theorem mean_mul (p : 0 < R)
    (d : ∀ z, AnalyticAt ℂ F z) (v : ∃ z, F z ≠ 0)
    (e : ∀ z, AnalyticAt ℂ G z) (w : ∃ z, G z ≠ 0) :
    mean a R (fun z ↦ F z * G z) = mean a R F * mean a R G := by
  have f : AnalyticOnNhd ℂ F (sphere a |R|) := fun z _ ↦ d z
  have g : AnalyticOnNhd ℂ G (sphere a |R|) := fun z _ ↦ e z
  unfold mean
  rw [← Real.exp_add,← circleAverage_fun_add f.meromorphicOn.circleIntegrable_log_norm
    g.meromorphicOn.circleIntegrable_log_norm]
  apply congrArg Real.exp
  refine circleAverage_congr_codiscreteWithin ?_ p.ne'
  filter_upwards [away (a:=a) (R:=R) d v,away (a:=a) (R:=R) e w] with x l j
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr l) (norm_ne_zero_iff.mpr j)]

public lemma mean_linear (p : 0 < R) (x : ℂ) :
    mean a R (fun z ↦ z-x) = max R (dist a x) := by
  unfold mean
  rcases le_total (dist a x) R with l|l
  · have t : x ∈ closedBall a |R| := by rwa [mem_closedBall,dist_comm,abs_of_pos p]
    rw [circleAverage_log_norm_sub_const_of_mem_closedBall t,Real.exp_log p,max_eq_left l]
  have d := p.trans_le l
  rcases l.eq_or_lt with u|u
  · have t : x ∈ closedBall a |R| := by rw [mem_closedBall,dist_comm,abs_of_pos p,u]
    rw [circleAverage_log_norm_sub_const_of_mem_closedBall t,Real.exp_log p,max_eq_right l,u]
  have h : AnalyticOnNhd ℂ (fun z : ℂ ↦ z-x) (closedBall a |R|) :=
    fun z _ ↦ analyticAt_id.sub analyticAt_const
  have w : ∀ z ∈ closedBall a |R|, z-x ≠ 0 := by
    intro z b y
    rw [sub_eq_zero.mp y,mem_closedBall,dist_comm,abs_of_pos p] at b
    exact u.not_ge b
  rw [h.circleAverage_log_norm_of_ne_zero w,← dist_eq_norm,Real.exp_log d,max_eq_right l]

/-- Each distinct zero in the disk improves the geometric mean bound
by a factor equal to its normalized distance. -/
public theorem mean_zeros (p : 0 < R) (E : Finset ℂ)
    (d : ∀ z, AnalyticAt ℂ F z) (v : F a ≠ 0)
    (h : ∀ z ∈ E, z ∈ ball a R ∧ F z = 0) :
    ‖F a‖ ≤ mean a R F * ∏ z ∈ E, (dist a z / R) := by
  classical
  induction E using Finset.induction_on generalizing F with
  | empty => simpa using mean_lower p d v
  | @insert z S l ih =>
    obtain ⟨k,u⟩ := h z (Finset.mem_insert_self _ _)
    let G := dslope F z
    have e : ∀ x, AnalyticAt ℂ G x := fun x ↦ (d x).dslope
    have t (x) : F x = (x-z) * G x := by
      have y := sub_smul_dslope F z x
      rw [smul_eq_mul,u,sub_zero] at y
      exact y.symm
    have w : G a ≠ 0 := by
      intro b
      exact v (by rw [t,b,mul_zero])
    have q : ∀ x ∈ S, x ∈ ball a R ∧ G x = 0 := by
      intro x y
      obtain ⟨o,g⟩ := h x (Finset.mem_insert_of_mem y)
      rw [t] at g
      exact ⟨o,(mul_eq_zero.mp g).resolve_left (sub_ne_zero.mpr (fun j ↦ l (j ▸ y)))⟩
    have j : mean a R F = R * mean a R G := by
      have f : ∀ x, AnalyticAt ℂ (fun x ↦ x-z) x := fun _ ↦ analyticAt_id.sub analyticAt_const
      have b : ∃ x : ℂ, x-z ≠ 0 := ⟨1+z,by simp⟩
      rw [funext t,mean_mul p f b e ⟨a,w⟩,mean_linear p,max_eq_left]
      rw [dist_comm]
      exact (mem_ball.mp k).le
    rw [j,t,norm_mul,← dist_eq_norm,Finset.prod_insert l]
    refine (mul_le_mul_of_nonneg_left (ih e w q) dist_nonneg).trans_eq ?_
    field_simp

public theorem mean_orbit (H : ↑components) (p : 0 < R) (l : m < period H)
    (E : Finset ℂ)
    (v : ∀ x ∈ E, x ∈ ball (central H).val R ∧ x ≠ (central H).val ∧
      ∃ i < period H+m, critical i x = 0) :
    R * Periods.jac H * ‖dyn (central H) m‖ ≤
      mean (central H).val R (fun x ↦ dyn x (period H+m)) *
      ∏ x ∈ E, (dist (central H).val x / R) := by
  let a := (central H).val
  obtain ⟨g,h,e,t⟩ := remove_cycles H (period H + m)
  have d : (period H + m) / period H = 1 := by
    rw [Nat.add_comm,Nat.add_div_right _ (period_pos H),Nat.div_eq_of_lt l]
  simp_rw [d,pow_one] at e t
  rw [Nat.add_comm,Nat.add_mod_right,Nat.mod_eq_of_lt l] at t
  have w : g a ≠ 0 := by
    have k : 0 < ‖dyn (central H) m‖ :=
      norm_pos_iff.mpr (dyn_before_return (fun i q ↦ (central_hit H).earlier i (by omega)))
    exact norm_pos_iff.mp (show 0 < ‖g (central H)‖ by rw [t]; exact mul_pos (jac_pos H) k)
  have z : ∀ x ∈ E, x ∈ ball a R ∧ g x = 0 := by
    intro x y
    obtain ⟨u,b,i,j,r⟩ := v x y
    have k := dyn_vanish j r
    rw [e] at k
    exact ⟨u,(mul_eq_zero.mp k).resolve_left (sub_ne_zero.mpr b)⟩
  have k := mean_zeros p E h w z
  have b : ∃ x : ℂ, x-a ≠ 0 := ⟨1+a,by simp⟩
  change ‖g (central H).val‖ ≤ _ at k
  rw [t] at k
  have f : ∀ x, AnalyticAt ℂ (fun x ↦ x-a) x := fun _ ↦ analyticAt_id.sub analyticAt_const
  have j : mean a R (fun x ↦ dyn x (period H+m)) = R * mean a R g := by
    rw [funext e,mean_mul p f b h ⟨a,w⟩,mean_linear p,dist_self,max_eq_left p.le]
  rw [j,mul_assoc R,mul_assoc R]
  exact mul_le_mul_of_nonneg_left k p.le

public lemma mean_const (a : ℂ) (R : ℝ) (w : ℂ) (h : w ≠ 0) :
    mean a R (fun _ ↦ w) = ‖w‖ := by
  rw [mean,circleAverage_const,Real.exp_log (norm_pos_iff.mpr h)]

public theorem mean_factors (p : 0 < R) (E : Finset ℂ) {w : ℂ} (h : w ≠ 0) :
    mean a R (fun x ↦ w * ∏ z ∈ E, (x-z)) = ‖w‖ * ∏ z ∈ E, max R (dist a z) := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [mean_const _ _ w h]
  | @insert z S l ih =>
    let G := fun x ↦ w * ∏ y ∈ S, (x-y)
    have d : ∀ x, AnalyticAt ℂ G x := fun x ↦
      analyticAt_const.mul (S.analyticAt_fun_prod (f:=fun y x : ℂ ↦ x-y) (fun _ _ ↦ analyticAt_id.sub analyticAt_const))
    have b : ∃ x, G x ≠ 0 := by
      obtain ⟨x,t⟩ := Infinite.exists_notMem_finset S
      exact ⟨x,mul_ne_zero h (Finset.prod_ne_zero_iff.mpr
        (fun y j ↦ sub_ne_zero.mpr (fun e ↦ t (e.symm ▸ j))))⟩
    have v : ∃ x : ℂ, x-z ≠ 0 := ⟨1+z,by simp⟩
    have f : ∀ x, AnalyticAt ℂ (fun x ↦ x-z) x := fun _ ↦ analyticAt_id.sub analyticAt_const
    have u (x : ℂ) : w * ∏ y ∈ insert z S, (x-y) = (x-z) * G x := by
      rw [Finset.prod_insert l]; unfold G; ring
    simp_rw [u]
    rw [mean_mul p f v d b,mean_linear p,Finset.prod_insert l]
    unfold G
    rw [ih]
    ring

end
end MandelbrotArea.Periods.Distortion
