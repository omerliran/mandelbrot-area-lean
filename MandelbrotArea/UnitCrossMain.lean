module

public import MandelbrotArea.UnitCrossBasic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A full unit of travel in the enlarged opposite band
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {i k : Idx} {X Y : Side S} {r : ℝ}
  {m j : ℕ} {x y z a b : ℂ} {P : ℂ ≃ₜ ℂ} {G Q R : ℂ → ℂ}
  {M U V : Set ℂ} {γ η ρ τ ξ : C(I,ℂ)}
  {n l u : ℕ} {A : Set ℂ}
  {s : ℝ} {f g : ℂ → ℂ} {w : ℂ} {Z : Side S}
  {X' Y' : Side S}
  {v : I → ℂ} {t t₀ t₁ : I}
  {B : Layout (Fin (m+1))} {ψ φ : ℂ → ℂ} {T : ℕ → ℂ → ℂ} {b₀ : Sizes} {k₀ : ℕ}
  {E : Passage S} {d : ℝ} {Z₀ : I → ℂ}

/-- The two low tails of a passage yield interior points separated
by more than any prescribed distance below one. -/
public theorem Passage.far_tips (E : Passage S)
    (h : LowStart E.start v) (k : LowFinish E.finish v) (p : 0 < d) (q : d < 1) :
    ∃ a b : I, 0 < a ∧ a < b ∧ b < 1 ∧ (E.start.place (v b)).re ∈ E.base ∧
      d < dist (E.start.place (v a)) (E.start.place (v b)) := by
  obtain ⟨t,u⟩ := nonempty_Ioo.mpr (show (0:I) < 1 from zero_lt_one)
  obtain ⟨a,b,l,r,w,y⟩ := low_times h k (half_pos (sub_pos.mpr q)) u u
  have s := w (show a ∈ Ioc (0:I) a from ⟨l.1,le_rfl⟩)
  have v' := y (show b ∈ Ico b (1:I) from ⟨le_rfl,r.2⟩)
  refine ⟨a,b,l.1,l.2.trans r.1,r.2,E.near_finish
    (E.finish.lowBand_mono (show (1-d)/2 ≤ 1/2 by linarith) v'),?_⟩
  have z := E.start.height_sum E.finish E.different v'.1
  rw [dist_comm,dist_eq_norm]
  apply lt_of_lt_of_le _ (Complex.abs_im_le_norm _)
  rw [Complex.sub_im]
  apply lt_of_lt_of_le _ (le_abs_self _)
  linarith only [z,s.2,v'.2]

/-- One compact subinterval of the actual lift travels the
prescribed distance and stays inside the open test band. -/
public theorem RimLift.cross (h : RimLift S Q G η v) (E : Passage S)
    (l : LowStart E.start v) (u : LowFinish E.finish v) (p : 0 < d) (q : d < 1) :
    ∃ s t : I, 0 < s ∧ s < t ∧ t < 1 ∧
      dist (E.start.place (v s)) (E.start.place (v t)) = d ∧
      MapsTo (E.start.place ∘ v) (Icc s t) E.testBand := by
  obtain ⟨a,b,j,k,m,y,r⟩ := E.far_tips l u p q
  have sub : Icc a b ⊆ Ioo (0:I) 1 := fun _ e => ⟨j.trans_le e.1,e.2.trans_lt m⟩
  have c : ContinuousOn E.start.place disk := E.start.orient.channel_reg.continuousOn
  obtain ⟨s,both,e,g⟩ := final_excursion k ((c.comp h.cont h.inside).mono sub) p r.le
  refine ⟨s,b,j.trans_le both.1,both.2,m,e,?_⟩
  intro t v
  have w := sub (show t ∈ Icc a b from ⟨both.1.trans v.1,v.2⟩)
  exact E.test_near (E.start.orient.to_band (h.inside w)) y ((g t v).trans_lt q)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
