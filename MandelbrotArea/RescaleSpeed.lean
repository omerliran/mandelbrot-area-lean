module

public import MandelbrotArea.RescaleWindow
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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Logarithmic speed and normalization of all iterates
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b M K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

@[expose] public def speed (c : ℂ) (i : ℕ) (x : ℂ) :=
  ‖deriv ((quad c)^[i]) x / (quad c)^[i] x‖

public lemma speed_nn (c : ℂ) (i : ℕ) (x : ℂ) : 0 ≤ speed c i x := norm_nonneg _

public lemma log_derivative (o : IsOpen U)
    (a : AnalyticOnNhd ℂ g U) (d : ∀ z ∈ U, f z = Complex.exp (g z)) (p : z ∈ U) :
    deriv g z = deriv f z / f z := by
  have h : HasDerivAt f (Complex.exp (g z) * deriv g z) z :=
    (a z p).differentiableAt.hasDerivAt.cexp.congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U,o.mem_nhds p,d⟩)
  rw [h.deriv,d z p,mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

public lemma inject_slow (o : 0 < r)
    (d : ∀ i < n, ∀ z ∈ ball a r, (quad c)^[i] z ≠ 0)
    (s : ∀ i < n, ∀ z ∈ ball a r, r * speed c i z ≤ 1) :
    InjOn ((quad c)^[n]) (ball a r) := by
  refine inject_of_side fun i l z p w t e ↦ ?_
  obtain ⟨g,u,_,b⟩ := ((iterate_entire c i).mono (subset_univ _)).exists_log (d i l)
  have v (x) (m : x ∈ ball a r) : ‖deriv g x‖ ≤ 1/r := by
    rw [log_derivative isOpen_ball u b m,le_div_iff₀ o,mul_comm]; exact s i l x m
  have j := (convex_ball a r).norm_image_sub_le_of_norm_deriv_le
    (fun x m ↦ (u x m).differentiableAt) v t p
  apply no_opposite (x:=g z) (y:=g w) (j.trans_lt ?_)
  · rw [← b z p,← b w t]
    exact e
  rw [← dist_eq_norm,one_div,inv_mul_lt_iff₀ o]
  have i := dist_triangle_right z w a
  linarith only [i,mem_ball.mp p,mem_ball.mp t,mul_lt_mul_of_pos_left Real.pi_gt_three o,o]

public lemma log_scaled (a : ∀ z ∈ ball 0 r, (quad c)^[i] (w+v*z) ≠ 0)
    (p : 0 < r) :
    ∃ g, AnalyticOnNhd ℂ g (ball 0 r) ∧ g 0 = 0 ∧
      (∀ z ∈ ball 0 r, (quad c)^[i] (w+v*z) = (quad c)^[i] w * Complex.exp (g z)) ∧
      ∀ z ∈ ball 0 r, ‖deriv g z‖ = ‖v‖*speed c i (w+v*z) := by
  let Y := fun z ↦ w+v*z
  have e : AnalyticOnNhd ℂ Y (ball 0 r) :=
    fun _ _ ↦ analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  obtain ⟨f,b,_,s⟩ := ((iterate_entire c i).comp e (mapsTo_univ _ _)).exists_log a
  refine ⟨fun z ↦ f z-f 0,b.fun_sub analyticOnNhd_const,sub_self _,?_,?_⟩
  · intro z m
    have l := s 0 (mem_ball_self p)
    simp only [comp_apply,Y,mul_zero,add_zero] at l
    rw [l,Complex.exp_sub,mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
    exact s z m
  intro z m
  have u : HasDerivAt Y v z := by
    simpa only [mul_one] using (((hasDerivAt_id' z).const_mul v).const_add w)
  have j := ((iterate_entire c i _ (mem_univ (Y z))).differentiableAt.hasDerivAt.comp z u).deriv
  rw [((b z m).differentiableAt.hasDerivAt.sub_const _).deriv,
    log_derivative isOpen_ball b s m,j,speed,norm_div,norm_mul,norm_div,comp_apply]
  unfold Y
  ring

public lemma open_window (p : 0 < R) (b : R ≤ r) (e : 0 < ε) (l : 3*R ≤ r*ε)
    (u : v ≠ 0) (a : ∀ i < n, ∀ z ∈ ball 0 r, (quad c)^[i] (w+v*z) ≠ 0)
    (f : ∀ i < n, ∀ z ∈ ball 0 r, ‖v‖*speed c i (w+v*z) ≤ 2)
    (g : ∀ i < n, ‖v‖*speed c i w ≤ 1) (m : ∃ i < n, ‖v‖*speed c i w = 1) :
    ∃ L, Window c n w v L R ε := by
  have v0 := p.trans_le b
  have s : ball (0:ℂ) R ⊆ ball 0 r := ball_subset_ball b
  choose! L o h d t using fun i (q : i < n) ↦ log_scaled (a i q) v0
  have y (i) (q : i < n) : ‖deriv (L i) 0‖ = ‖v‖ * speed c i w := by
    simpa using t i q 0 (mem_ball_self v0)
  refine ⟨L,p,e,u,fun i q ↦ ?_,fun i q ↦ (o i q).mono s,h,fun i q z k ↦ d i q z (s k),
    fun i q ↦ (y i q).trans_le (g i q),?_,?_⟩
  · simpa using a i q 0 (mem_ball_self v0)
  · obtain ⟨i,q,q'⟩ := m
    exact ⟨i,q,(y _ q).trans q'⟩
  intro i q z k
  have g' : MapsTo (deriv (L i)) (ball 0 r) (closedBall (deriv (L i) 0) 3) := by
    intro x m
    rw [mem_closedBall,dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    rw [t i q _ m,y i q]
    linarith only [f i q _ m,g i q]
  rw [← dist_eq_norm]
  apply (Complex.dist_le_div_mul_dist_of_mapsTo_ball (o i q).deriv.differentiableOn g' (s k)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ v0]
  linarith only [mem_ball.mp k,l]

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
