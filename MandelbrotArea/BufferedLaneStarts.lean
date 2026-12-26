module

public import MandelbrotArea.BufferedLaneAlternatives
public import MandelbrotArea.BufferedLanePairs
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
# Counting starts through a single point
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
  {cE : ContinuousOn (E.leaf s) (Icc 0 1)}
  {Z₀ : Set ℂ} {𝒱 : Set (Set ℂ)}
  {θ₁ : Set ℂ → ℝ}
  {w : ℂ} {ι : Type} {m : ℕ}

/-- For a family through one point, choose just one list of possible
visits at each starting component. Every pair of starts is accounted
for in at least one of the two lists. -/
public theorem BufferedLane.count_starts [Finite Idx] [Fintype ι]
    (f : ι → BufferedLane A B x n U P h T) (y₀ : ι → ℂ)
    (k : ∀ i, y₀ i ∈ (f i).patch) (c : ∀ i, (f i).G (y₀ i) = w) :
    (Set.range fun i => (f i).start).ncard ≤ 4*h+5 := by
  let V := Set.range fun i => (f i).start
  have e : ∀ Z ∈ V, ∃ L : Set (Set ℂ), ∃ i, (f i).start = Z ∧ (f i).visits = L := by
    rintro _ ⟨i,rfl⟩
    exact ⟨_,i,rfl,rfl⟩
  choose! L a₀ using e
  have b₀ : ∀ Z ∈ V, (L Z).Finite ∧ (L Z).ncard ≤ 2*(h+1) := by
    intro Z j
    obtain ⟨i,_,q⟩ := a₀ Z j
    rw [← q]
    exact (f i).size
  have m₀ : V.ncard ≤ 2*(2*(h+1))+1 := by
    refine bounded_graph (finite_range _) b₀ ?_
    intro Z j W p₀
    obtain ⟨i,k₀,r₀⟩ := a₀ Z j
    obtain ⟨i',k₁,r₁⟩ := a₀ W p₀
    rw [← r₀,← r₁,← k₀,← k₁]
    exact (f i).compare (f i') (k i) (k i') ((c i).trans (c i').symm)
  exact m₀.trans (by omega)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
