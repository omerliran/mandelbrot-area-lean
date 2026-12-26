module

public import MandelbrotArea.LateAccessBasic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Complex.Basic

/-!
# Escape along the negative real tail

After the first squaring the leading term is positive real. At each
fixed subsequent step the scale squares and the compactly supported
push is eventually the identity.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m d : ℕ} {x : ℂ} {D : Set ℂ} {P : ℂ ≃ₜ ℂ}

private lemma real_escape {u : ℝ → ℂ} {r : ℝ → ℝ} (large : Tendsto r atTop atTop)
    (lim : Tendsto (fun t ↦ u t / (r t : ℂ)) atTop (𝓝 1)) :
    Tendsto (fun t ↦ (u t).re) atTop atTop := by
  have re : Tendsto (fun t ↦ (u t).re / r t) atTop (𝓝 1) := by
    simpa only [comp_def,Complex.div_ofReal_re,Complex.one_re] using
      (Complex.continuous_re.tendsto _).comp lim
  refine (re.pos_mul_atTop one_pos large).congr' ?_
  filter_upwards [large.eventually_gt_atTop 0] with t ht
  exact div_mul_cancel₀ _ ht.ne'

private lemma push_scale (h : Push m x D P) {u : ℝ → ℂ} {r : ℝ → ℝ}
    (large : Tendsto r atTop atTop)
    (lim : Tendsto (fun t ↦ (u t)^2 / (r t : ℂ)) atTop (𝓝 1)) :
    Tendsto (fun t ↦ P (quad x (u t)) / (r t : ℂ)) atTop (𝓝 1) := by
  have small : Tendsto (fun t ↦ x / (r t : ℂ)) atTop (𝓝 0) := by
    simpa only [comp_def,Pi.inv_apply,Complex.ofReal_inv,Complex.ofReal_zero,div_eq_mul_inv,mul_zero] using
      ((Complex.continuous_ofReal.tendsto _).comp large.inv_tendsto_atTop).const_mul x
  have raw : Tendsto (fun t ↦ quad x (u t) / (r t : ℂ)) atTop (𝓝 1) := by
    simpa only [quad,add_div,add_zero] using lim.add small
  obtain ⟨K,k,_,fix⟩ := h.support
  obtain ⟨C,c⟩ := k.bddAbove_image Complex.continuous_re.continuousOn
  refine raw.congr' ?_
  filter_upwards [(real_escape (u := fun t ↦ quad x (u t)) large raw).eventually_gt_atTop C]
    with t ht
  have out : quad x (u t) ∉ K := fun v ↦ ht.not_ge (c ⟨_,v,rfl⟩)
  rw [fix _ out]

/-- Every positive iterate of the pushed quadratic sends the negative
real tail to points whose real parts tend to positive infinity. -/
public theorem negative_escape (h : Push m x D P) (p : 0 < d) :
    Tendsto (fun t : ℝ => ((P ∘ quad x)^[d] (-(t:ℂ))).re) atTop atTop := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have scale : ∃ r : ℝ → ℝ, Tendsto r atTop atTop ∧
      Tendsto (fun t : ℝ ↦ (P ∘ quad x)^[n+1] (-(t:ℂ)) / (r t : ℂ)) atTop (𝓝 1) := by
    clear p
    induction n with
    | zero =>
      have large : Tendsto (fun t : ℝ ↦ t^2) atTop atTop := tendsto_pow_atTop (by decide)
      refine ⟨_,large,push_scale h (u := fun t ↦ -(t:ℂ)) large ?_⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      rw [neg_sq,Complex.ofReal_pow,div_self (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne'))]
    | succ n ih =>
      obtain ⟨r,large,lim⟩ := ih
      have big : Tendsto (fun t ↦ (r t)^2) atTop atTop :=
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp large
      refine ⟨_,big,?_⟩
      simp only [iterate_succ_apply' _ (n+1),comp_apply]
      apply push_scale h big
      simpa only [div_pow,one_pow,Complex.ofReal_pow] using lim.pow 2
  obtain ⟨r,large,lim⟩ := scale
  exact real_escape large lim

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
