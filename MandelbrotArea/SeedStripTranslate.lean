module

public import MandelbrotArea.SeedStripBasic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-!
# Moving a point with a translation germ

A half turn about the initial point followed by a half turn about
the midpoint gives the desired translation. Make both angles constant
near the relevant points and zero outside balls in the open set.
Preconnectedness propagates the local translations by composition.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {U : Set ℂ} {a x y z : ℂ} {r : ℝ}

private def localSpin (a : ℂ) (θ : ℝ → ℝ) (w : ℂ) : ℂ :=
  a + Complex.exp ((θ (dist w a) : ℂ) * Complex.I) * (w - a)

private lemma spin_cancel (a : ℂ) (θ : ℝ → ℝ) (w : ℂ) :
    localSpin a (-θ) (localSpin a θ w) = w := by
  have e : dist (localSpin a θ w) a = dist w a := by
    rw [localSpin,dist_eq_norm,add_sub_cancel_left,norm_mul,
      Complex.norm_exp_ofReal_mul_I,one_mul,dist_eq_norm]
  rw [localSpin,e,localSpin,add_sub_cancel_left,← mul_assoc,Pi.neg_apply,
    Complex.ofReal_neg,neg_mul,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,
    one_mul,add_sub_cancel]

private def spinEquiv (a : ℂ) (θ : ℝ → ℝ) (h : Continuous θ) : ℂ ≃ₜ ℂ where
  toFun := localSpin a θ
  invFun := localSpin a (-θ)
  left_inv := spin_cancel a θ
  right_inv w := by simpa only [neg_neg] using spin_cancel a (-θ) w
  continuous_toFun := by unfold localSpin; fun_prop
  continuous_invFun := by unfold localSpin; fun_prop

private lemma half_turn_at (u : ball a r ⊆ U) (v : x ∈ ball a r) :
    ∃ T : ℂ ≃ₜ ℂ, EqOn T id Uᶜ ∧ ∀ᶠ y in 𝓝 x, T y = a + (a-y) := by
  obtain ⟨s,q,p⟩ := exists_between (mem_ball.mp v)
  let θ := fun t : ℝ => π * min 1 (max 0 (r-t) / (r-s))
  have h : Continuous θ := by unfold θ; fun_prop
  refine ⟨spinEquiv a θ h,?_,?_⟩
  · intro w hw
    have out : r ≤ dist w a := not_lt.mp fun e => hw (u (mem_ball.mpr e))
    have zero : θ (dist w a) = 0 := by simp [θ,max_eq_left (sub_nonpos.mpr out)]
    change localSpin a θ w = w
    simp [localSpin,zero]
  filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr q)] with y hy
  have flat : θ (dist y a) = π := by
    have b : r-s ≤ max 0 (r-dist y a) :=
      le_max_of_le_right (sub_le_sub_left (mem_ball.mp hy).le r)
    unfold θ
    rw [min_eq_left ((one_le_div (sub_pos.mpr p)).mpr b),mul_one]
  change localSpin a θ y = _
  rw [localSpin,flat,Complex.exp_pi_mul_I]
  ring

private lemma near_translation (u : ball x r ⊆ U) (v : y ∈ ball x r) :
    ∃ T : ℂ ≃ₜ ℂ, EqOn T id Uᶜ ∧ ∀ᶠ w in 𝓝 x, T w = y + (w-x) := by
  let b := (x+y)/2
  have near : dist x b < r/2 := by
    rw [dist_eq_norm,show x-b = (x-y)/2 by unfold b; ring,norm_div,Complex.norm_ofNat,
      ← dist_eq_norm,dist_comm]
    exact div_lt_div_of_pos_right (mem_ball.mp v) zero_lt_two
  have small : ball b (r/2) ⊆ U := by
    apply Subset.trans _ u
    apply ball_subset_ball'
    rw [dist_comm]
    exact (add_le_add le_rfl near.le).trans_eq (add_halves _)
  obtain ⟨A,a,e⟩ := half_turn_at u (mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp v)))
  obtain ⟨B,c,f⟩ := half_turn_at small (mem_ball.mpr near)
  have lim := A.continuous.tendsto x
  rw [show A x = x by simpa only [sub_self,add_zero] using e.self_of_nhds] at lim
  refine ⟨A.trans B,fun w hw => (congrArg B (a hw)).trans (c hw),?_⟩
  filter_upwards [e,lim.eventually f] with w ew fw
  rw [Homeomorph.trans_apply,fw,ew]
  unfold b
  ring

public theorem germ_move (o : IsOpen U) (c : IsPreconnected U) (v : a ∈ U) (u : z ∈ U) :
    ∃ T : ℂ ≃ₜ ℂ, EqOn T id Uᶜ ∧ ∀ᶠ y in 𝓝 a, T y = z + (y-a) := by
  refine c.induction₂' (fun x y => ∃ T : ℂ ≃ₜ ℂ, EqOn T id Uᶜ ∧
    ∀ᶠ w in 𝓝 x, T w = y + (w-x)) ?_ ?_ v u
  · intro x hx
    obtain ⟨r,p,s⟩ := Metric.isOpen_iff.mp o x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos p))] with y hy
    have small : ball y (r/2) ⊆ U :=
      (ball_subset_ball' ((add_le_add le_rfl (mem_ball.mp hy).le).trans_eq (add_halves _))).trans s
    exact ⟨near_translation s (ball_subset_ball (half_lt_self p).le hy),
      near_translation small (mem_ball'.mpr (mem_ball.mp hy))⟩
  rintro x y z _ _ _ ⟨A,l,e⟩ ⟨B,r,f⟩
  have lim := A.continuous.tendsto x
  rw [show A x = y by simpa only [sub_self,add_zero] using e.self_of_nhds] at lim
  refine ⟨A.trans B,fun w hw => (congrArg B (l hw)).trans (r hw),?_⟩
  filter_upwards [e,lim.eventually f] with w ew fw
  rw [Homeomorph.trans_apply,fw,ew,add_sub_cancel_left]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
