module

public import MandelbrotArea.OppositeCrossing
public import MandelbrotArea.RecordCenter
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A real crossing principle on an interval

A continuous function crossing every zero upwards cannot return to
zero after a positive value. In particular same-sign endpoint values
rule out any interior zero.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

variable {c a b : ℝ} {f : ℝ → ℝ}

/-- Each interior zero has strictly positive derivative. -/
@[expose] public def Up (f : ℝ → ℝ) (c a : ℝ) :=
  ∀ t ∈ Ioo c a, f t = 0 → ∃ v : ℝ, 0 < v ∧ HasDerivAt f v t

namespace Up
variable (h : Up f c a) (g : Continuous f)
include h

public lemma on_left (l : b ∈ Ioo c a) (e : f b = 0) :
    ∀ᶠ t in 𝓝[<] b, f t < 0 := by
  obtain ⟨v,p,d⟩ := h b l e
  have s := d.tendsto_slope.mono_left (nhdsLT_le_nhdsNE b)
  filter_upwards [s.eventually (lt_mem_nhds p),self_mem_nhdsWithin] with t ht u
  change t < b at u
  rwa [slope_def_field,e,sub_zero,lt_div_iff_of_neg (sub_neg.mpr u),zero_mul] at ht

public lemma on_right (l : b ∈ Ioo c a) (e : f b = 0) :
    ∀ᶠ t in 𝓝[>] b, 0 < f t := by
  obtain ⟨v,p,d⟩ := h b l e
  have s := d.tendsto_slope.mono_left (nhdsGT_le_nhdsNE b)
  filter_upwards [s.eventually (lt_mem_nhds p),self_mem_nhdsWithin] with t ht u
  change b < t at u
  rwa [slope_def_field,e,sub_zero,lt_div_iff₀ (sub_pos.mpr u),zero_mul] at ht

include g

public lemma stays (p : 0 < f c) (v : b ∈ Ico c a) : 0 < f b := by
  by_contra! t
  have s : IsCompact (Icc c b ∩ {z | f z ≤ 0}) :=
    isCompact_Icc.inter_right (isClosed_le g continuous_const)
  obtain ⟨x,hx,m⟩ := s.exists_isMinOn ⟨b,⟨v.1,le_rfl⟩,t⟩ continuousOn_id
  have k : c < x := lt_of_le_of_ne hx.1.1 (by
    rintro rfl
    exact p.not_ge hx.2)
  have d : ∀ᶠ y in 𝓝[<] x, f y < 0 := by
    rcases (show f x ≤ 0 from hx.2).lt_or_eq with n|e
    · exact g.continuousWithinAt.eventually (gt_mem_nhds n)
    · exact h.on_left ⟨k,hx.1.2.trans_lt v.2⟩ e
  obtain ⟨y,u,z⟩ := (d.and (eventually_mem_set.mpr (Ico_mem_nhdsLT k))).exists
  exact z.2.not_ge (m ⟨⟨z.1,z.2.le.trans hx.1.2⟩,u.le⟩)

public lemma nonnegative (p : 0 < f c) (l : c < a) : 0 ≤ f a := by
  by_contra! t
  have d : ∀ᶠ x in 𝓝[<] a, f x < 0 := g.continuousWithinAt.eventually (gt_mem_nhds t)
  obtain ⟨y,u,z⟩ := (d.and (eventually_mem_set.mpr (Ico_mem_nhdsLT l))).exists
  exact u.not_ge (h.stays g p z).le

public lemma excludes (p : f c*f a > 0) (l : b ∈ Ioo c a) : f b ≠ 0 := by
  intro e
  rcases mul_pos_iff.mp p with k|k
  · exact (h.stays g k.1 ⟨l.1.le,l.2⟩).ne' e
  · obtain ⟨x,v,u⟩ := ((h.on_right l e).and
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT l.2))).exists
    rcases u.2.lt_or_eq with t|t
    · have w : Up f x a := fun y hy ↦ h y ⟨l.1.trans (u.1.trans hy.1),hy.2⟩
      exact k.2.not_ge (w.nonnegative g v t)
    · exact k.2.not_ge (t ▸ v.le)

end Up

public lemma no_zero (g : Continuous f) (p : f c*f a > 0)
    (s : ∀ t ∈ Ioo c a, f t = 0 → ∃ v : ℝ, 0 < v*b ∧ HasDerivAt f v t)
    (t : ℝ) (ht : t ∈ Icc c a) : f t ≠ 0 := by
  intro e
  have l : c < t := lt_of_le_of_ne ht.1 (fun h ↦ left_ne_zero_of_mul p.ne' (h.symm ▸ e))
  have r : t < a := lt_of_le_of_ne ht.2 (fun h ↦ right_ne_zero_of_mul p.ne' (h ▸ e))
  obtain ⟨_,v,_⟩ := s _ ⟨l,r⟩ e
  have k : Up (fun x ↦ f x*b) c a := by
    intro x hx u
    obtain ⟨d,w,h⟩ := s _ hx ((mul_eq_zero.mp u).resolve_right (right_ne_zero_of_mul v.ne'))
    exact ⟨d*b,w,h.mul_const b⟩
  apply k.excludes (g.mul continuous_const) _ ⟨l,r⟩ (by rw [e,zero_mul])
  linarith [mul_pos p (sq_pos_of_ne_zero (right_ne_zero_of_mul v.ne'))]

end RealBounds

end
end MandelbrotArea.Periods.Renorm
