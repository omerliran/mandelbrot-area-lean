module

public import MandelbrotArea.CenterFamilyBasic

/-!
# A shared density for all selected paths at one crossing center
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m j c₀ : ℕ} {x a b x₁ : ℂ} {P : ℂ ≃ₜ ℂ} {S : Layout (Fin (m+1))}
  {X : Set C(I,ℂ)} {V₁ : Finset ℂ} {E : ℂ → Set ℂ} {ι : Type} {θ : ℝ}

public theorem ExitPath.at_center [Fintype ι] [Nonempty ι]
    {target : ι → ℂ} {paths : ι → C(I,ℂ)}
    (apart : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (size : Fintype.card ι ≤ c₀) (width : ∀ i, S.width i ≤ θ)
    (dist : DistinctEndsUp m x P X j)
    (cross : Crossings (strand x P X j) a b (P ∘ quad x)^[j] V₁ E)
    (c : x₁ ∈ V₁) (mem : ∀ i, target i ∈ E x₁)
    (vis : ∀ i, ExitPath S x P j X x₁ (target i) (paths i)) :
    ∃ V, StripCost V (θ + 4*c₀) ∧ ∀ i, RunTest S x P j (paths i) V := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨l,w,_⟩ := (vis i).lane
  have start : (P ∘ quad x)^[j] x₁ ∈ S.marks :=
    ⟨Lane.source l,(Lane.projected_labels w (vis i).left (vis i).right).1⟩
  exact ExitPath.charge_family apart start size width (cross.inject x₁ c)
    (fun y t ↦ (cross.edges x₁ c y t).2) dist mem vis

end MandelbrotArea.Periods.Renorm.Coverage.Surface
