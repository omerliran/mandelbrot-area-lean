module

public import MandelbrotArea.LaneSelectSums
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
# One metric across all selected inverse starting marks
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

/-- Share one density across all possible inverse starting marks. -/
public theorem AtStage.many_departures (h : AtStage B x ψ φ s T k₀ u)
    (d : MarkedBlock δ b₀ m n x ψ φ s T k₀ P)
    (e : B.marks = labels m x) (z : u+j ≤ 8*(m+1)) (b : j ≤ N*(m+1))
    (apart : Pairwise (fun i j => Disjoint (B.island i) (B.island j)))
    {D : Fin (m+1) → Finset ℂ} (v : ∀ i, (D i).card ≤ q) (R : Set (Lane B × Bool))
    {t₀ : ℝ} (w : (∑ i, volume.real (B.rest i R)) ≤ t₀) :
    ∃ V, StripCost V ((q:ℝ) * (2:ℝ)^N * t₀) ∧
      ∀ i a, a ∈ D i → ∀ L J τ, CappedRun B (P ∘ quad x)^[j] L J τ →
        B.departure i R x P j a τ → Tested V L J := by
  let f (i : Fin (m+1)) (a : ℂ) (V : ℂ → ℝ) :=
    ∀ L J τ, CappedRun B (P ∘ quad x)^[j] L J τ →
      B.departure i R x P j a τ → Tested V L J
  obtain ⟨V,c,l⟩ := StripCost.by_label (p := f)
    (r := fun i => (2:ℝ)^N * volume.real (B.rest i R)) v (fun i => by positivity)
    (fun i a _ => h.departure_cost d e z b apart i a R)
    (fun _ _ _ _ g p _ _ _ a s => (g _ _ _ a s).increase p)
  refine ⟨V,c.mono ?_,l⟩
  rw [← Finset.mul_sum,← mul_assoc]
  exact mul_le_mul_of_nonneg_left w (by positivity)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
