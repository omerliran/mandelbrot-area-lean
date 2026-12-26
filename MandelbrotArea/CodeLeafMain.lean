module

public import MandelbrotArea.CodeLeafTest
public import MandelbrotArea.CodeLeafWord
public import MandelbrotArea.CodeLeafCenters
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
# Paying once for a complete code and choosing one shared departure
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {x a b c y z w : ℂ} {C R : ℂ → ℂ} {P : ℂ ≃ₜ ℂ} {K U Y : Set ℂ}
  {m n h j i k : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {D E J : ℂ → Set ℂ} {u : ℂ → ℂ} {M : Set ℂ}
  {T : ℂ → ℂ} {q : ℕ}
  {r l : ℕ}
  {B : Layout (Fin (m+1))}
  {ρ η γ ξ : C(I,ℂ)} {V : Set ℂ} {t : I} {χ : ℂ → ℂ → ℂ}
  {A : ℂ → ℂ → C(I,ℂ)}
  {L : ℝ → ℂ} {α β α₁ β₁ : ℝ} {N : Set ℂ}
  {ε ζ : ℝ}
  {u₁ u₂ : ℝ × ℝ} {f : DiskFrames N D χ} {p : M ⊆ N} {cL : ContinuousOn L (Icc 0 1)}
  {ω ω' : List C(I,ℂ)}
  {τ : ℝ} {e : K ⊆ M}
  {W : Set ℂ} {s₁ s₂ : ℝ}
  {L' : ℝ → ℂ} {cL' : ContinuousOn L' (Icc 0 1)}
  {α' β' : ℝ} {a' b' : ℂ} {X : Set C(I,ℂ)}
  {F : Set (ℝ → ℂ)} {a₀ : ℝ}
  {d : DiskFrames (markSet m x P h) D χ} {H : Set (Lane B)}
  {S : Layout (Fin (m+1))} {u₀ : ℕ} {α₀ : Fin (m+1) → ℝ}
  {J₀ : Set ℝ} {θ : ℝ}
  {ι : Type} {V₀ W₀ : ℂ → ℝ} {c₀ : ℕ} {U₀ : Set ℂ}
  {T₀ : ℂ → ℂ} {a₁ : ℂ} {l₀ : Lane S × Bool}
  {x₁ x₂ : ℂ} {p₀ : markSet m x P j ⊆ markSet m x P h}

/-- An inexpensive class at any level pays for the entire code.
The test can be reused on every leaf with the same initial mark. -/
public theorem CodeLeaf.cheap_of_gap
    (v : CodeLeaf d a b ω L)
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (u : j ≤ h) (w : Layered m x P ψ φ s G k h D)
    (y : AtStage S x ψ φ s G k (h-j)) (e : S.marks = labels m x)
    (g : DiskGap (markSet m x P j) D L α β x₁ x₂)
    (t : g.essential cL d p₀)
    (r : RunCost S x P j (g.path cL d p₀) 8) : CheapCode d a ω := by
  obtain ⟨V,b,q⟩ := r
  refine ⟨V,b,?_⟩
  intro L' b' v'
  obtain ⟨s₁,s₂,h,c⟩ := v.transfer v' z u w y e g t q
  exact c.single h.interval

/-- Outside the inexpensive codes, every significant occurrence
has both the original and the later lane witnesses. -/
public theorem CodeLeaf.lanes_of_gap
    (v : CodeLeaf d a b ω L)
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (u : j ≤ h) (w : Layered m x P ψ φ s G k h D)
    (y : AtStage S x ψ φ s G k (h-j)) (e : S.marks = labels m x)
    (g : DiskGap (markSet m x P j) D L α β x₁ x₂)
    (t : g.essential cL d p₀)
    (expensive : ¬ CheapCode d a ω) (depth : h ≤ 8*(m+1))
    (apart : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (thin : ThinEnds B S α₀ ε) (small : ε ≤ 1/100) :
    (∃ l : Lane B × Bool, Lane.carries l ((projectPath x P)^[j] (g.path cL d p₀))) ∧
    ∃ l : Lane S × Bool, Lane.carries l ((projectPath x P)^[j] (g.path cL d p₀)) ∧
      RunCost S x P j (g.path cL d p₀) (l.1.rep.span+2) := by
  have bound : h-j+j ≤ 8*(m+1) := (Nat.sub_add_cancel u).trans_le depth
  have useful := g.significant cL w z.cycle d u y e t
  exact (useful.cost_or_lanes y z e bound apart thin small).resolve_left
    (fun r => expensive (v.cheap_of_gap z u w y e g t r))

/-- Choose just one departure per center on the representative.
Its test works on all matching leaves, on an interval that still
has this center as its initial mark. -/
public theorem CodeLeaf.departure {V : Finset ℂ}
    (v : CodeLeaf d a b ω L)
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (u : j ≤ h) (w : Layered m x P ψ φ s G k h D)
    (y : AtStage S x ψ φ s G k (h-j)) (e : S.marks = labels m x)
    (expensive : ¬ CheapCode d a ω) (depth : h ≤ 8*(m+1))
    (apart : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (thin : ThinEnds B S α₀ ε) (small : ε ≤ 1/100)
    (l : a ∈ labels m x) (r : b ∈ labels m x)
    (fam : CrossingFamily m x P K a₀ X) (vl : L ∈ F) (sub : projectedGaps d F j ⊆ X)
    (cross : Crossings (strand x P X j) a b (P ∘ quad x)^[j] V E)
    (c : x₁ ∈ V) :
    ∃ y ∈ E x₁, ∃ γ, ExitPath S x P j X x₁ y γ ∧
      ∀ W, RunTest S x P j γ W → ∀ L' b', CodeLeaf d a b' ω L' →
        ∃ s t, DiskGap (markSet m x P j) D L' s t x₁ y ∧ Tested W L' (Ioo s t) := by
  obtain ⟨ω',v'⟩ := v.refine_marks z u l r
  obtain ⟨b₁,t,s₁,s₂,_,_,g,act⟩ := v'.crossing_gap fam vl sub cross c
  have lane := (v.lanes_of_gap z u w y e g act expensive depth apart thin small).2
  refine ⟨b₁,t,_,⟨g.path_zero,g.path_one,sub (g.projected vl act),lane⟩,?_⟩
  exact fun _ q _ _ vv => v.transfer vv z u w y e g act q

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
