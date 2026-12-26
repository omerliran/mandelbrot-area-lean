module

public import MandelbrotArea.RayStripBasic
import Mathlib.Topology.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous families of bypass segments

Concatenation preserves continuity in the radius. Vertical segments
in the chart stay in the band at positive radii and collapse to its
initial mark at radius zero.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {M : Set ℂ} {α : C(ℝ,ℂ)} {L ε : ℝ} {C₀ : ℝ × ℝ → ℂ}

public theorem splice_family {J : Type} [TopologicalSpace J] (B D : C(J,C(I,ℂ)))
    (h : ∀ r, B r 1 = D r 0) :
    ∃ E : C(J,C(I,ℂ)), ∀ r, E r = splice (B r) (D r) (h r) := by
  let U (r : J) : Path (B r 0) (B r 1) := ⟨B r,rfl,rfl⟩
  let V (r : J) : Path (B r 1) (D r 1) := ⟨D r,(h r).symm,rfl⟩
  let F (z : J × I) := splice (B z.1) (D z.1) (h z.1) z.2
  have c : Continuous F := Path.trans_continuous_family U
    (continuous_eval.comp ((B.continuous.comp continuous_fst).prodMk continuous_snd)) V
    (continuous_eval.comp ((D.continuous.comp continuous_fst).prodMk continuous_snd))
  let E : C(J × I,ℂ) := ⟨F,c⟩
  exact ⟨E.curry,fun _ ↦ rfl⟩

/-- Traverse the vertical chart segment from the upper point to the lower. -/
public theorem RayChart.vertical (h : RayChart M α L C₀) (q : ε < L) :
    ∃ B : C(Icc (0:ℝ) ε, C(I,ℂ)), (∀ r, B r 0 = C₀ (r.val,r.val)) ∧
      (∀ r, B r 1 = C₀ (r.val,-r.val)) ∧
      (∀ r, r.val = 0 → ∀ t, B r t = α 0) ∧
      ∀ r, 0 < r.val → ∀ t, B r t ∈ C₀ '' band L := by
  let V (z : Icc (0:ℝ) ε × I) := (z.1.val,z.1.val - 2 * (z.2.val * z.1.val))
  have cont : Continuous V := by unfold V; fun_prop
  have inner (r : Icc (0:ℝ) ε) (p : 0 < r.val) (t : I) : V (r,t) ∈ band L := by
    have d := r.property.2.trans_lt q
    have lo := mul_nonneg t.property.1 p.le
    have hi := mul_le_of_le_one_left p.le t.property.2
    exact ⟨⟨p,d⟩,show -L < r.val - 2 * (t.val * r.val) from by linarith only [hi,d],
      show r.val - 2 * (t.val * r.val) < L from by linarith only [lo,d]⟩
  have sub (z) : V z ∈ insert (0,0) (band L) := by
    rcases z with ⟨r,t⟩
    rcases r.property.1.eq_or_lt with e|p
    · exact Or.inl (by simp [V,e.symm])
    exact Or.inr (inner r p t)
  let F : C(Icc (0:ℝ) ε × I,ℂ) := ⟨C₀ ∘ V,h.cont.comp_continuous cont sub⟩
  refine ⟨F.curry,?_,?_,?_,fun r p t ↦ ⟨_,inner r p t,rfl⟩⟩
  · intro r
    change C₀ (V (r,0)) = _
    simp [V]
  · intro r
    change C₀ (V (r,1)) = _
    simp [V,two_mul]
  intro r e t
  change C₀ (V (r,t)) = _
  simp [V,e,h.start]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
