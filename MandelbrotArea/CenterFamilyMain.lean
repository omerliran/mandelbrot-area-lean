module

public import MandelbrotArea.CenterFamilyCross
public import MandelbrotArea.CenterFamilyOne
public import MandelbrotArea.CenterFamilyCheap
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
# One family of tests for each occupied pair of labels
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
  {Z : Finset (List C(I,ℂ))} {V₁ : Finset ℂ} {F' : Set (ℝ → ℂ)}

/-- Choose one representative per occupied code. At each center
reuse a single density for all physical leaves in this group. -/
public theorem costlyLeaves.one_center
    (pos : (costlyLeaves d F a b Z).Nonempty) (size : Z.card ≤ c₀)
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (u : j ≤ h) (depth : h ≤ 8*(m+1))
    (w : Layered m x P ψ φ s G k h D)
    (y : AtStage S x ψ φ s G k (h-j)) (e : S.marks = labels m x)
    (apart : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (thin : ThinEnds B S α₀ ε) (small : ε ≤ 1/100) (width : ∀ i, S.width i ≤ θ)
    (l : a ∈ labels m x) (r : b ∈ labels m x)
    (fam : CrossingFamily m x P K a₀ X) (sub : projectedGaps d F j ⊆ X)
    (dist : DistinctEndsUp m x P X j)
    (cross : Crossings (strand x P X j) a b (P ∘ quad x)^[j] V₁ E) (c : x₁ ∈ V₁) :
    ∃ W, StripCost W (θ + 4*c₀) ∧ ∀ L ∈ costlyLeaves d F a b Z,
      ∃ s t b, DiskGap (markSet m x P j) D L s t x₁ b ∧ Tested W L (Ioo s t) := by
  let R := usedCodes d F a b Z
  have n : Nonempty ↥R := usedCodes.nonempty pos
  have sz : Fintype.card ↥R ≤ c₀ := by
    rw [Fintype.card_coe]
    exact (Finset.card_filter_le _ _).trans size
  choose leaves mem rep using fun i : ↥R => (usedCodes.select i.property).2
  choose target hits paths vis tests using fun i : ↥R =>
    (rep i).departure z u w y e (usedCodes.select i.property).1 depth apart thin small
      l r fam (mem i) sub cross c
  obtain ⟨W,cost,g⟩ := ExitPath.at_center apart sz width dist cross c hits vis
  refine ⟨W,cost,?_⟩
  intro L t
  obtain ⟨ω,h,v⟩ := costlyLeaves.used t
  let i : ↥R := ⟨ω,h⟩
  obtain ⟨s₁,s₂,h',test⟩ := tests i W (g i) L b v
  exact ⟨s₁,s₂,_,h',test⟩

/-- Each occupied ordered pair admits one density giving sixteen
disjoint tests on every leaf in the group. -/
public theorem costlyLeaves.sixteen_cost
    (pos : (costlyLeaves d F a b Z).Nonempty) (size : Z.card ≤ c₀)
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (u : 4*(m+1) ≤ h) (depth : h ≤ 8*(m+1))
    (w : Layered m x P ψ φ s G k h D)
    (y : AtStage S x ψ φ s G k (h-4*(m+1))) (e : S.marks = labels m x)
    (apart : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (thin : ThinEnds B S α₀ ε) (small : ε ≤ 1/100) (width : ∀ i, S.width i ≤ θ)
    (l : a ∈ labels m x) (r : b ∈ labels m x)
    (fam : CrossingFamily m x P K a₀ X) (sub : projectedGaps d F (4*(m+1)) ⊆ X)
    (ne : a ≠ b) :
    ∃ W, StripCost W (16*(θ+4*c₀)) ∧ ∀ L ∈ costlyLeaves d F a b Z, TestCount W L 16 := by
  obtain ⟨dist,V,E,t,cross⟩ := costlyLeaves.crossings pos z u fam sub l r ne
  have one := fun x₁ hx => costlyLeaves.one_center pos size z u depth w y e apart
    thin small width l r fam sub dist cross (x₁ := x₁) hx
  simpa only [Nat.cast_ofNat] using StripCost.at_centers t (w.restrict z.cycle u) one

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
