module

public import MandelbrotArea.LaneSelectMain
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
# Fixed directed lanes and inverse sheets encode physical classes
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

/-- The ordered directed lane and the restriction of the physical
sheet encode a class before any inverse mark is forgotten. -/
@[expose] public def Lane.record (l : Lane S × Bool) (Q : ℂ → ℂ)
    (τ : C(I,ℂ)) (f : ↥disk → ℂ) : Prop :=
  ∃ G, PhysicalSheet S Q G ∧
    FullClass Q G (station l).route.start (station l).route.finish (1/4) τ ∧
    (fun z : ↥disk => G z) = f

/-- All possible recorded paths at one inverse starting mark. -/
@[expose] public def Lane.records (l : Lane S × Bool) (Q : ℂ → ℂ) (a₀ : ℂ) :=
  {τ : C(I,ℂ) | τ 0 = a₀ ∧ ∃ f, Lane.record l Q τ f}

public theorem Lane.record.sheet (h : Lane.record l Q τ f) :
    f ∈ sheetSet Q (S.side (Lane.source l)) (1/4) (τ 0) := by
  obtain ⟨G,a,b,rfl⟩ := h
  rw [Lane.source,← (Lane.station l).anchored]
  exact (b.fromMark a).mem

public theorem Lane.record.carries (h : Lane.record l (P ∘ quad x)^[j] τ f)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j))) :
    Lane.carries l ((projectPath x P)^[j] τ) := by
  obtain ⟨_,a,b,_⟩ := h
  exact (b.project a d (by norm_num)).byEnds (by norm_num) (by norm_num)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
