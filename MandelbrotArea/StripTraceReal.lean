module

public import MandelbrotArea.StripTraceClock
public import MandelbrotArea.StripTraceInterior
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
# Travel in a physical interval in either orientation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {E : Passage S} {X : Side S}
  {G H Q : ℂ → ℂ} {v : I → ℂ} {η : C(I,ℂ)} {F Z : ℝ → ℂ} {V : ℂ → ℝ}
  {A : Set ℂ} {J : Set ℝ} {a b s t k d : ℝ} {t₀ t₁ : I} {z : ℂ}

/-- A lift on the open part determines a strip trace in the original
time variable, whether the chosen traversal runs forward or backward. -/
public theorem RimLift.trace (h : RimLift S Q G η v) (E : Passage S)
    (l : LowStart E.start v) (u : LowFinish E.finish v)
    (q : a ≠ b) (p : ∀ t : I, η t = F (leafTime a b t)) :
    ∃ Z, StripTrace (G ∘ E.start.lift) E.testBand F Z (Ioo (min a b) (max a b)) := by
  let Z := E.start.place ∘ v ∘ stripTime a b
  have c : ContinuousOn E.start.place disk := E.start.orient.channel_reg.continuousOn
  refine ⟨Z,(c.comp h.cont h.inside).comp (stripTime_cont a b).continuousOn
    (fun _ t => stripTime_in t),?_,?_⟩
  · intro t m
    have e := h.along _ (stripTime_in m)
    rw [p,leafTime_stripTime m] at e
    change F t = G (E.start.lift (E.start.place (v (stripTime a b t))))
    exact e.trans (congrArg G (E.start.orient.inverse.1 (h.inside (stripTime_in m))).symm)
  intro d d₀ d₁
  obtain ⟨l,r,f,g,k,m,e⟩ := h.cross E l u d₀ d₁
  let s := leafTime a b l
  let t := leafTime a b r
  have i : s ∈ Ioo (min a b) (max a b) := leafTime_in q ⟨f,g.trans k⟩
  have j : t ∈ Ioo (min a b) (max a b) := leafTime_in q ⟨f.trans g,k⟩
  have sub := ordConnected_Ioo.uIcc_subset i j
  have test : MapsTo Z (uIcc s t) E.testBand := e.comp (stripTime_maps q g.le)
  have v : dist (Z s) (Z t) = d := by
    simp only [s,t,Z,comp_apply,stripTime_leafTime q]
    exact m
  have ne : s ≠ t := by
    intro w
    rw [w,dist_self] at v
    exact d₀.ne v
  rcases lt_or_gt_of_ne ne with w|w
  · rw [uIcc_of_le w.le] at sub test
    exact ⟨s,t,w,sub,v,test⟩
  rw [uIcc_of_ge w.le] at sub test
  exact ⟨t,s,w,sub,(dist_comm _ _).trans v,test⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
