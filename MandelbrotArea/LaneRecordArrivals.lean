module

public import MandelbrotArea.LaneRecordBasic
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
# Bounding terminal marks by the physical classes
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open scoped ENNReal
variable {Λ : Type} {Idx : Type} {S : Layout Idx} {E : Passage S} {X : Side S}
  {G H : ℂ → ℂ} {V W : ℂ → ℝ} {L : ℝ → ℂ}
  {A D : Set ℂ} {J K : Set ℝ} {a b s t k r : ℝ} {n : ℕ} {z : ℂ}
  {i : Idx} {R : Set (Lane S × Bool)} {F : Λ → ℂ → ℂ} {Q : ℂ → ℂ} {a₀ : ℂ}
  {Y : Side S} {E' : Passage S} {τ ξ η : C(I,ℂ)} {m j u k₀ N : ℕ}
  {x : ℂ} {P : ℂ ≃ₜ ℂ} {B : Layout (Fin (m+1))}
  {ψ φ : ℂ → ℂ} {T : ℕ → ℂ → ℂ} {b₀ : Sizes} {δ : ℝ}
  {l k' : Lane S × Bool} {θ ω : ℝ} {q : ℕ}
  {f g : ↥disk → ℂ} {b₁ : ℂ}

/-- All terminal marks over a directed lane from one starting mark. -/
@[expose] public def Lane.arrivals (l : Lane S × Bool) (Q : ℂ → ℂ) (a₀ : ℂ) :=
  (fun τ : C(I,ℂ) => τ 1) '' Lane.records l Q a₀

/-- A finite set of representatives also bounds the number of possible
terminal marks, because marked homotopies preserve both endpoints. -/
public theorem Lane.arrivals_bound {U : Set ℂ} {Z : Finset C(I,ℂ)} (s : Z.card ≤ n)
    (p : ∀ τ ∈ Lane.records l Q a₀, ∃ ξ ∈ Z, Same U τ ξ) :
    (Lane.arrivals l Q a₀).Finite ∧ (Lane.arrivals l Q a₀).ncard ≤ n := by
  let T := Z.image (fun τ => τ 1)
  have h : Lane.arrivals l Q a₀ ⊆ (T : Set ℂ) := by
    rintro _ ⟨τ,m,rfl⟩
    obtain ⟨ξ,k,a⟩ := p τ m
    exact Finset.mem_image.mpr ⟨ξ,k,a.one⟩
  refine ⟨T.finite_toSet.subset h,(ncard_le_ncard h (T.finite_toSet)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le.trans s

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
