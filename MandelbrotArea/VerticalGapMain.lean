module

public import MandelbrotArea.VerticalGapHit
public import MandelbrotArea.VerticalGapClass
public import MandelbrotArea.VerticalGapStage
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
# One essential primary gap for every physical vertical
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {E : Passage S} {X Y : Side S}
  {i k : Idx} {a b z : ℂ} {s r : ℝ} {t : I} {γ η ρ ξ : C(I,ℂ)} {v : I → ℂ}
  {m n j h : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {K M N : Set ℂ} {p : M ⊆ N} {f : DiskFrames N D χ} {L : ℝ → ℂ}
  {T : Layout (Fin (m+1))} {ψ φ : ℂ → ℂ} {G : ℕ → ℂ → ℂ}
  {δ : ℝ} {q : ℕ} {b₀ : Sizes}

/-- The terminal disk charts can be unrelated to the layout charts.
Only the closed islands and the locations of their marks must agree. -/
public theorem Passage.primary_vertical [Fintype Idx] (u : r ∈ E.baseInterval)
    (w : S.AtDisks M D)
    (v : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (l : E.leaf r 0 ∈ S.island i) (z : E.leaf r 1 ∈ S.island k)
    (f : DiskFrames N D χ) (p : M ⊆ N) :
    ∃ g : DiskGap M D (E.leaf r) 0 1 (S.chart i 0) (S.chart k 0),
      g.essential (leaf_cont u) f p := by
  have g := primary_gap u w l z
  exact ⟨g,essential_of_arc u w v (g.join (leaf_cont u) f p) (vertical_arc u g)⟩

/-- In the layout used for the leaf measure, the same primary pair
works across the whole transverse interval of one passage. -/
public theorem Passage.primary_leaves
    (E : Passage T) (z : MarkedBlock δ b₀ m n x ψ φ s G q P)
    (w : Layered m x P ψ φ s G q h D)
    (y : AtStage T x ψ φ s G q h)
    (c : ∀ i, T.chart i 0 = (quad x)^[i.val] 0)
    (d : DiskFrames (markSet m x P h) D χ) :
    ∃ a ∈ labels m x, ∃ b ∈ labels m x, ∀ r ∈ E.baseInterval,
      PrimaryLeaf d (E.leaf r) ∧ DiskHit (markSet m x P 0) D (E.leaf r) 0 a ∧
        DiskHit (markSet m x P 0) D (E.leaf r) 1 b := by
  obtain ⟨i,k,t⟩ := E.rim_islands
  have m₀ := w.at_disks y c
  refine ⟨_,m₀.center i,_,m₀.center k,fun r u => ?_⟩
  have p := markSet_mono z.cycle (Nat.zero_le h)
  obtain ⟨g,e⟩ := primary_vertical u m₀ (y.disjoint_islands z) (t r u).1 (t r u).2 d p
  exact ⟨⟨p,leaf_cont u,_,_,g,e⟩,g.left,g.right⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
