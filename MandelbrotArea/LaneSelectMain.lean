module

public import MandelbrotArea.LaneSelectSum
public import MandelbrotArea.LaneSelectBudget
public import MandelbrotArea.LaneSelectDegree
public import MandelbrotArea.LaneSelectEnds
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
# Common costs for rejections and for long paths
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

/-- A common metric for the first rejection at a fixed threshold. -/
public theorem AtStage.rejections (h : AtStage B x ψ φ s T k₀ u)
    (d : MarkedBlock δ b₀ m n x ψ φ s T k₀ P)
    (e : B.marks = labels m x) (z : u+j ≤ 8*(m+1)) (b : j ≤ N*(m+1))
    (apart : Pairwise (fun i j => Disjoint (B.island i) (B.island j)))
    {D : Fin (m+1) → Finset ℂ} (v : ∀ i, (D i).card ≤ q) (p : 0 ≤ θ) :
    ∃ V, StripCost V ((q:ℝ) * (2:ℝ)^N * (((m+1:ℕ):ℝ) * (4 * Real.exp π + (32/5)*θ))) ∧
      ∀ i a, a ∈ D i → ∀ L J τ, CappedRun B (P ∘ quad x)^[j] L J τ →
        B.departure i (B.selected θ) x P j a τ → Tested V L J := by
  apply h.many_departures d e z b apart v
  simpa only [Fintype.card_fin] using B.selected_bound p

/-- The empty prescription tests every nonperipheral departure. -/
public theorem AtStage.all_departures (h : AtStage B x ψ φ s T k₀ u)
    (d : MarkedBlock δ b₀ m n x ψ φ s T k₀ P)
    (e : B.marks = labels m x) (z : u+j ≤ 8*(m+1)) (b : j ≤ N*(m+1))
    (apart : Pairwise (fun i j => Disjoint (B.island i) (B.island j)))
    {D : Fin (m+1) → Finset ℂ} (v : ∀ i, (D i).card ≤ q)
    (w : ∀ i, B.width i ≤ ω) :
    ∃ V, StripCost V ((q:ℝ) * (2:ℝ)^N * (((m+1:ℕ):ℝ) * ω)) ∧
      ∀ i a, a ∈ D i → ∀ L J τ, CappedRun B (P ∘ quad x)^[j] L J τ →
        B.departure i ∅ x P j a τ → Tested V L J := by
  apply h.many_departures d e z b apart v
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (B.rest_le i ∅).trans (w i))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
