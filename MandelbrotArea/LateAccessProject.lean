module

public import MandelbrotArea.LateAccessBasic
public import MandelbrotArea.LateAccessCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Projecting two ray prefixes joined at a meeting
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {M : Set ℂ}
  {a₁ a₂ : C(ℝ,ℂ)} {β : ℕ → C(ℝ,ℂ)}

private lemma cross_constant {z : ℝ × ℝ} {t : I} (e : a₁ z.1 = a₂ z.2)
    (l : 1 ≤ 3*t.val) (r : 3*t.val ≤ 2) : cross a₁ a₂ z t = a₁ z.1 := by
  rw [cross_middle _ _ _ l r,← e,sub_self,mul_zero,add_zero]

/-- At a meeting of the open rays the joined path touches labels only
at its two endpoints. -/
public theorem cross_marked (v : FromMark M a₁) (w : FromMark M a₂)
    {z : ℝ × ℝ} (e : a₁ z.1 = a₂ z.2) (p : 0 < z.1) (q : 0 < z.2) :
    Horizontal M (cross a₁ a₂ z) := by
  refine ⟨?_,?_,rfl,rfl,?_⟩
  · rw [cross_left _ _ _ (by norm_num)]
    simpa using v.start
  · rw [cross_right _ _ _ (by norm_num)]
    simpa using w.start
  intro t ht hu
  rcases le_total (3*t.val) 1 with l|l
  · rw [cross_left _ _ _ l]
    have a := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr ht)
    exact v.avoid _ (mul_pos (mul_pos (by norm_num) a) p)
  rcases le_total 2 (3*t.val) with r|r
  · rw [cross_right _ _ _ r]
    have b := unitInterval.coe_lt_one.mpr (unitInterval.lt_one_iff_ne_one.mpr hu)
    exact w.avoid _ (mul_pos (by linarith only [b]) q)
  rw [cross_constant e l r]
  exact v.avoid _ p

/-- The joined prefixes project exactly, since the connector at a
meeting is constant both upstairs and downstairs. -/
public theorem Rays.project_cross (h : Rays m x P β) {z : ℝ × ℝ}
    (i d : ℕ) (v : z ∈ meetings (β i) (β (d+i))) :
    ∀ t, (P ∘ quad x)^[i] (cross (β i) (β (d+i)) z t) = cross (β 0) (β d) z t := by
  have first (s : ℝ) (p : 0 ≤ s) : (P ∘ quad x)^[i] (β i s) = β 0 s := by
    simpa only [Nat.zero_add] using h.project 0 i p
  intro t
  rcases le_total (3*t.val) 1 with l|l
  · rw [cross_left _ _ _ l,cross_left _ _ _ l]
    exact first _ (mul_nonneg (mul_nonneg (by norm_num) t.property.1) v.1)
  rcases le_total 2 (3*t.val) with r|r
  · rw [cross_right _ _ _ r,cross_right _ _ _ r]
    exact h.project d i (mul_nonneg (by linarith only [t.property.2]) v.2.1)
  have e : β 0 z.1 = β d z.2 := by
    rw [← first _ v.1,← h.project d i v.2.1,v.2.2]
  rw [cross_constant v.2.2 l r,cross_constant e l r,first _ v.1]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
