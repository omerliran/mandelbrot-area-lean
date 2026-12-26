module

public import MandelbrotArea.PrimaryLiftMarked
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moving a mark inside a connected open set

A rotation with angle depending continuously on the radius can exchange
two nearby points while fixing the exterior of a small closed ball.
Preconnectedness propagates these moves by finite composition.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {D : Set ℂ} {a x y z : ℂ} {r : ℝ}

private def twist (q : ℂ) (θ : ℝ → ℝ) (w : ℂ) : ℂ :=
  q + Complex.exp ((θ (dist w q) : ℂ) * Complex.I) * (w - q)

private lemma twist_inverse (q : ℂ) (θ : ℝ → ℝ) (w : ℂ) :
    twist q (-θ) (twist q θ w) = w := by
  have e : dist (twist q θ w) q = dist w q := by
    rw [twist,dist_eq_norm,add_sub_cancel_left,norm_mul,
      Complex.norm_exp_ofReal_mul_I,one_mul,dist_eq_norm]
  rw [twist,e,twist,add_sub_cancel_left,← mul_assoc,Pi.neg_apply,
    Complex.ofReal_neg,neg_mul,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,
    one_mul,add_sub_cancel]

private def twistHomeomorph (q : ℂ) (θ : ℝ → ℝ) (h : Continuous θ) : ℂ ≃ₜ ℂ where
  toFun := twist q θ
  invFun := twist q (-θ)
  left_inv := twist_inverse q θ
  right_inv w := by simpa only [neg_neg] using twist_inverse q (-θ) w
  continuous_toFun := by unfold twist; fun_prop
  continuous_invFun := by unfold twist; fun_prop

private lemma near_move (u : ball x r ⊆ D) (v : y ∈ ball x r) :
    ∃ P : ℂ ≃ₜ ℂ, P x = y ∧ ∃ K, IsCompact K ∧ K ⊆ D ∧ ∀ w ∉ K, P w = w := by
  let q : ℂ := (x+y)/2
  have near : dist x q < r/2 := by
    rw [dist_eq_norm,show x-q = (x-y)/2 by unfold q; ring,norm_div,Complex.norm_ofNat,
      ← dist_eq_norm,dist_comm]
    exact div_lt_div_of_pos_right (mem_ball.mp v) (by norm_num)
  let θ := fun t : ℝ ↦ π * (max 0 (r/2-t) / (r/2-dist x q))
  have h : Continuous θ := by unfold θ; fun_prop
  refine ⟨twistHomeomorph q θ h,?_,closedBall q (r/2),isCompact_closedBall _ _,?_,?_⟩
  · change twist q θ x = y
    have at_x : θ (dist x q) = π := by
      unfold θ
      rw [max_eq_right (sub_pos.mpr near).le,
        div_self (sub_pos.mpr near).ne',mul_one]
    rw [twist,at_x,Complex.exp_pi_mul_I]
    unfold q
    ring
  · intro w hw
    apply u
    rw [mem_ball]
    linarith only [dist_triangle_right w x q,mem_closedBall.mp hw,near]
  intro w hw
  change twist q θ w = w
  have at_w : θ (dist w q) = 0 := by
    have e := not_le.mp (mt mem_closedBall.mpr hw)
    simp only [θ,max_eq_left (sub_nonpos.mpr e.le),zero_div,mul_zero]
  simp [twist,at_w]

public theorem compact_move (o : IsOpen D) (p : IsPreconnected D) (ha : a ∈ D) (hz : z ∈ D) :
    ∃ P : ℂ ≃ₜ ℂ, P a = z ∧ ∃ K, IsCompact K ∧ K ⊆ D ∧ ∀ w ∉ K, P w = w := by
  refine p.induction₂' (fun x y ↦ ∃ P : ℂ ≃ₜ ℂ, P x = y ∧
    ∃ K, IsCompact K ∧ K ⊆ D ∧ ∀ w ∉ K, P w = w) ?_ ?_ ha hz
  · intro x hx
    obtain ⟨r,hr,s⟩ := Metric.isOpen_iff.mp o x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with y hy
    obtain ⟨P,e,K,k,d,b⟩ := near_move s hy
    exact ⟨⟨P,e,K,k,d,b⟩,⟨P.symm,P.symm_apply_eq.mpr e.symm,K,k,d,
      fun w hw ↦ P.symm_apply_eq.mpr (b w hw).symm⟩⟩
  rintro x y z _ _ _ ⟨P,e,K,k,d,b⟩ ⟨Q,f,L,l,t,c⟩
  refine ⟨P.trans Q,?_,K ∪ L,k.union l,union_subset d t,?_⟩
  · exact (congrArg Q e).trans f
  intro w hw
  exact (congrArg Q (b w (fun h ↦ hw (Or.inl h)))).trans (c w (fun h ↦ hw (Or.inr h)))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
