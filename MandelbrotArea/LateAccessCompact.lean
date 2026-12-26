module

public import MandelbrotArea.LateAccessBasic
import MandelbrotArea.LateAccessNegative
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-!
# Compactness of ray meetings

On the seed the real part tends to negative infinity, while the real
part of its positive iterate tends to positive infinity. At a meeting
the latter equals the real part at the second seed parameter.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m d : ℕ} {x : ℂ} {D : Set ℂ} {P : ℂ ≃ₜ ℂ} {β : ℕ → C(ℝ,ℂ)}

/-- If both functions grow to positive infinity, a zero of their sum
with nonnegative second argument has bounded first argument. -/
private lemma bound_first {f g : ℝ → ℝ} (cf : Tendsto f atTop atTop)
    (cg : Tendsto g atTop atTop) (c : Continuous g) :
    ∃ R : ℝ, ∀ u v : ℝ, 0 ≤ v → f u + g v = 0 → u ≤ R := by
  obtain ⟨A,a⟩ := eventually_atTop.mp (cg.eventually_ge_atTop 0)
  obtain ⟨L,l⟩ := (isCompact_Icc (a := (0:ℝ)) (b := A)).bddBelow_image c.continuousOn
  obtain ⟨R,r⟩ := eventually_atTop.mp (cf.eventually_gt_atTop (-(min 0 L)))
  refine ⟨R,fun u v hv e => le_of_not_gt fun p => ?_⟩
  have gv : min 0 L ≤ g v := by
    rcases le_total A v with q|q
    · exact (min_le_left _ _).trans (a v q)
    exact (min_le_right _ _).trans (l ⟨v,⟨hv,q⟩,rfl⟩)
  exact (r u p.le).not_ge ((add_eq_zero_iff_eq_neg.mp e).le.trans (neg_le_neg gv))

public theorem Rays.compact (h : Rays m x P β) (a : Push m x D P) (p : 0 < d) :
    IsCompact (meetings (β 0) (β d)) := by
  let f := fun t : ℝ => ((P ∘ quad x)^[d] (β 0 t)).re
  let g := fun t : ℝ => -(β 0 t).re
  have ef : Tendsto f atTop atTop := by
    refine (negative_escape a p).congr' ?_
    filter_upwards [h.straight] with t ht
    simp only [f,ht]
  have eg : Tendsto g atTop atTop := by
    refine tendsto_id.congr' ?_
    filter_upwards [h.straight] with t ht
    simp only [g,ht,Complex.neg_re,Complex.ofReal_re,neg_neg,id]
  have cq : Continuous (quad x) := (continuous_id.pow 2).add continuous_const
  have cf : Continuous f := Complex.continuous_re.comp
    (((P.continuous.comp cq).iterate d).comp (β 0).continuous)
  have cg : Continuous g := (Complex.continuous_re.comp (β 0).continuous).neg
  obtain ⟨R,r⟩ := bound_first ef eg cg
  obtain ⟨S,s⟩ := bound_first eg ef cf
  have closed : IsClosed (meetings (β 0) (β d)) :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_eq ((β 0).continuous.comp continuous_fst) ((β d).continuous.comp continuous_snd)))
  refine (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0:ℝ) R ×ˢ Icc (0:ℝ) S)).of_isClosed_subset closed ?_
  rintro ⟨u,v⟩ ⟨hu,hv,e⟩
  change β 0 u = β d v at e
  have eq := h.project 0 d (s := v) hv
  rw [Nat.zero_add,← e] at eq
  have z : f u + g v = 0 := by
    rw [show f u = (β 0 v).re from congrArg Complex.re eq]
    exact add_neg_cancel _
  exact ⟨⟨hu,r u v hv z⟩,⟨hv,s v u hu ((add_comm _ _).trans z)⟩⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
