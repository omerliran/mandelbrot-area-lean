module

public import MandelbrotArea.BufferedLaneFiber
public import MandelbrotArea.BufferedLaneStart
public import MandelbrotArea.BufferedLaneStarts
public import MandelbrotArea.BufferedLaneValue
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
# Multiplicity at one auxiliary point and terminal
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {E : Passage S} {l : Lane S}
  {a b x z : ℂ} {M Z K W : Set ℂ} {D : ℂ → Set ℂ}
  {χ : ℂ → ℂ → ℂ} {f : DiskFrames M D χ}
  {C : ℂ → ℂ → ℂ} {s r t y β β' : ℝ}
  {ω ω' ξ : List C(I,ℂ)}
  {F : ∀ b ∈ M, DiskRoof (D b) Z}
  {T : Finset (List C(I,ℂ))} {h b₁ d j m n k : ℕ}
  {P : ℂ ≃ₜ ℂ} {ψ φ : ℂ → ℂ} {δ s₀ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {B A : Layout (Fin (m+1))}
  {Y : ℂ → Finset (List C(I,ℂ))}
  {ι : DiskFrames (markSet m x P j) D χ}
  {Q : ∀ b ∈ markSet m x P j, DiskRoof (D b) Z}
  {H U J : ℂ → ℂ} {ρ : ℝ}
  {c₀ : List C(I,ℂ) × Set ℂ}
  {f₀ : DiskFrames (markSet m x P (8*(m+1))) D χ}
  {F₀ : ∀ b ∈ markSet m x P (8*(m+1)), DiskRoof (D b) (rawBad x (8*(m+1)))}
  {τ : ℂ → Fin (m+1)} {N : ℕ}
  {δ₀ : ℝ} {R : ℝ}

  {α : ℝ} {L : ℝ → ℂ} {i u : Fin (m+1)}
  {η : C(I,ℂ)} {ν ζ : I → ℂ} {γ ρ₀ ξ₀ : C(I,ℂ)}
  {Q₀ : ℂ → ℂ} {r₀ : ℝ} {J₀ : Set ℝ}
open Visits.Rescaling.Span
variable {Z₀ T₀ K₀ : Set ℂ}
variable [Fintype (Lane A)] {w : SignedLayout A B x P ψ φ s₀ G k} {l₀ : Lane A}
  {κ : Type} {w₀ : ℂ} {Y₀ : Set ℂ}

/-- A common start costs at most one raw fiber inside a primary
disk. A single value in the start determines the whole inverse sheet
even when the point at which it is counted is outside that start. -/
public theorem SignedLayout.count_start
    (v : AtStage B x ψ φ s₀ G k 0) (d₀ : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (f : κ → BufferedLane A B x (8*(m+1)) (punctured (rawPost x (8*(m+1))) w.radius)
      w.proj h T₀) (p : κ → ℂ) (e : Injective p)
    (l : ∀ i, p i ∈ (f i).patch) (q : ∀ i, (f i).G (p i) = w₀)
    (r₀ : Y₀ ∈ Set.range fun i => (f i).start) :
    {i | (f i).start = Y₀}.ncard ≤ 256 := by
  obtain ⟨i,rfl⟩ := r₀
  obtain ⟨u,y₀,u₀⟩ := (f i).start_point
  have y₁ : ∀ j, (f j).start = (f i).start → u ∈ (f j).start := fun _ b => b.symm ▸ y₀
  obtain ⟨r₁,b,_,_⟩ := w.primary_target v d₀ (f i).label
  obtain ⟨g₀,g₁⟩ := w.layer.fiber d₀.cycle le_rfl r₁ le_rfl (w.proj u)
  refine count_injection (f := fun j => (f j).F u) g₀ g₁ ?_ ?_
  · intro j m₀
    have y₂ := y₁ j m₀
    refine ⟨?_,(f j).data.recovers.sheet.over _ u₀⟩
    rw [← b, (f i).label_eq (f j) y₀ y₂]
    exact (f j).data.start.back y₂
  intro j _ j' _ a₀
  have h₀ := (f j).sheet_eq (f j') (disjoint_left.mpr fun _ u t => u.2 t) u₀ a₀
  obtain ⟨z₀,t₀⟩ := (f j).value (l j) (q j)
  apply e
  exact t₀.symm.trans ((h₀ z₀).trans ((f j').value (l j') (q j')).2)

/-- Multiplicity for all buffered positions at one auxiliary point
and one terminal, simultaneously over all first-arrival ranks. -/
public theorem SignedLayout.count_buffered [Fintype κ]
    (v : AtStage B x ψ φ s₀ G k 0) (d₀ : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (f : κ → BufferedLane A B x (8*(m+1)) (punctured (rawPost x (8*(m+1))) w.radius)
      w.proj h T₀) (p : κ → ℂ) (e : Injective p)
    (l : ∀ i, p i ∈ (f i).patch) (q : ∀ i, (f i).G (p i) = w₀) :
    Fintype.card κ ≤ (4*h+5)*256 :=
  range_fibers _ (BufferedLane.count_starts f p l q)
    (fun _ s => SignedLayout.count_start (w := w) v d₀ f p e l q s)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
