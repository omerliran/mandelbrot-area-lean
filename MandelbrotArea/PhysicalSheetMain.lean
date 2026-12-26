module

public import MandelbrotArea.PhysicalSheetCaps
public import MandelbrotArea.PhysicalSheetMove
public import MandelbrotArea.PhysicalSheetProject
public import MandelbrotArea.PhysicalSheetTip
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
# Projection of a marked class before filling additional marks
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

/-- Projecting the full inverse witness forgets the sheet, while
retaining the target sides and the exact cutoff. -/
public theorem FullClass.project (h : FullClass (P ∘ quad x)^[j] G X Y r τ)
    (d : PhysicalSheet S (P ∘ quad x)^[j] G)
    (u : Pairwise (fun i k => Disjoint (S.island i) (S.island k)))
    (q : r ≤ 1/2) : AtSides X Y r ((projectPath x P)^[j] τ) := by
  obtain ⟨i,k,l,n,γ,η,ρ,v,c,b,e,t⟩ := h.caps
  have g := c.project
  have a : (P ∘ quad x)^[j] (τ 0) ∈ S.pool i r :=
    g.first.start ▸ g.first.inside 0
  have z : (P ∘ quad x)^[j] (τ 1) ∈ S.pool k r :=
    g.last.start ▸ g.last.inside 0
  refine ⟨i,k,l,n,?_⟩
  rw [← (S.pool_mark u q a).mp h.first,← (S.pool_mark u q z).mp h.last]
  refine ⟨_,_,_,v,g,b,?_,?_⟩
  · intro w
    rw [project_iterate,e,d.over _ (b.inside w)]
  have s := push_same t
  rw [c.project_path] at s
  exact s

/-- Peripheral status can be tested on the target before filling
the additional inverse marks. -/
public theorem FullClass.peripheral_iff [Fintype Idx]
    (h : FullClass (P ∘ quad x)^[j] G X Y r τ)
    (d : PhysicalSheet S (P ∘ quad x)^[j] G)
    (u : Pairwise (fun i k => Disjoint (S.island i) (S.island k)))
    (p : 0 < r) (q : r < 1/2) (c : Cycles m x P) (pos : 0 < m)
    (e : S.marks = labels m x) :
    Peripheral ((P ∘ quad x)^[j] ⁻¹' S.marks) τ ↔ X = Y := by
  have v := ((h.project d u q.le).byEnds p q).peripheral_iff u
  rw [e] at v ⊢
  exact (push_peripheral c pos).trans v

/-- No choice of a chart on the inverse set is needed. Project both
caps into the one centered target disk and lift the homotopy there. -/
public theorem full_tip_same (c : Cycles m x P) (p : 0 < m)
    (d : CapChart (labels m x) U z R)
    (h : OpenCap ((P ∘ quad x)^[j] ⁻¹' labels m x) ((P ∘ quad x)^[j] ⁻¹' U) a γ)
    (k : OpenCap ((P ∘ quad x)^[j] ⁻¹' labels m x) ((P ∘ quad x)^[j] ⁻¹' U) b η)
    (l : (P ∘ quad x)^[j] a = z) (n : (P ∘ quad x)^[j] b = z) (e : γ 1 = η 1) :
    Same ((P ∘ quad x)^[j] ⁻¹' labels m x) γ η := by
  have u := h.project
  have v := k.project
  rw [l] at u
  rw [n] at v
  exact push_tip_same c p (u.same v d (by rw [project_iterate,project_iterate,e])) k.miss e

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
