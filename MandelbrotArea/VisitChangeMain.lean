module

public import MandelbrotArea.VisitChangeClosed
public import MandelbrotArea.VisitChangeGap
public import MandelbrotArea.VisitChangeNear
public import MandelbrotArea.VisitChangeHit
public import MandelbrotArea.VisitChangeOther
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Extract a physical gap whenever a lifted component changes
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G Q : ℂ → ℂ} {U K T W M Z Y : Set ℂ} {D : ℂ → Set ℂ}
  {x y z a : ℂ} {n : ℕ} {i : Idx}
  {s t u v α β : ℝ}
  {b : ℕ} {r τ : ℝ}
  {χ C : ℂ → ℂ → ℂ} {f : DiskFrames M D χ}
  {R : ∀ a ∈ M, DiskRoof (D a) W} {c₀ : List C(I,ℂ) × Set ℂ}
  {h : ℕ} {L : ℝ → ℂ}
  {p q : ℂ} {ω : List C(I,ℂ)} {V H R₀ : Set ℝ}
  {cL : ContinuousOn L (Icc 0 1)}

/-- If the leaf has left the component it touches at the start
and has a new contact, there is an open physical gap with its
two endpoints on different lifted components. Contacts need not
be isolated or transverse. -/
public theorem DiskMatch.change [Finite Idx] (p₀ : DiskMatch B x n M D)
    (d : Recovered x n P (E.physical J) G F) (q₀ : PuncturedLayout B U P)
    (l : s ∈ E.baseInterval) (j : s ∈ J) (y₀ : Y ∈ B.lifted P)
    (u₀ : Icc α β ⊆ Icc (0:ℝ) 1)
    (a₀ : E.rise G s α ∈ Y) (w : t ∈ Icc α β)
    (b₀ : E.rise G s t ∈ B.others P Y) :
    ∃ r ∈ Icc α β, ∃ v ∈ Icc α β, ∃ a z,
      DiskGap M D (E.leaf s) r v a z ∧ E.rise G s r ∈ Y ∧ E.rise G s v ∉ Y := by
  have c := (d.rise_cont l j).mono u₀
  have e := (d.rise_into l j).mono_left u₀
  have k := q₀.times y₀ c e
  have m := times_others q₀ (fun _ h => q₀.alone y₀ h) c e
  have i := left_mem_Icc.mpr (w.1.trans w.2)
  obtain ⟨r,h,v,b,g,f⟩ := time_gap k m inter_subset_left inter_subset_left
    ⟨i,a₀⟩ ⟨t,w,b₀⟩ (B.times_disjoint P Y _ α β)
  obtain ⟨a,x₀⟩ := (p₀.hit_iff d l j (u₀ h.1)).mp (Layout.lifted_exterior y₀ h.2)
  obtain ⟨z,x₁⟩ := (p₀.hit_iff d l j (u₀ b.1)).mp b.2.2.1
  refine ⟨r,h.1,v,b.1,a,z,⟨x₀,x₁,g,?_⟩,h.2,b.2.2.2⟩
  intro t i₀ a₁ a₂ a₃
  have v₀ : t ∈ Icc α β := ⟨h.1.1.trans i₀.1.le,i₀.2.le.trans b.1.2⟩
  have n₀ := (p₀.hit_iff d l j (u₀ v₀)).mpr ⟨a₁,u₀ v₀,a₂,a₃⟩
  exact f t i₀ (.inr ⟨v₀,e v₀,n₀,fun u => f t i₀ (.inl ⟨v₀,u⟩)⟩)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
