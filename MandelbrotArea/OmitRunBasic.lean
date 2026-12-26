module

public import MandelbrotArea.OmitBandMain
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
# Actual departures with all inverse marks retained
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

/-- No mark on the inverse plane has been filled. The ordered
projection must avoid every prescribed pair of target ends. -/
@[expose] public def Layout.departure (S : Layout Idx) (i : Idx) (R : Set (Lane S × Bool))
    (x : ℂ) (P : ℂ ≃ₜ ℂ) (j : ℕ) (a₀ : ℂ) (τ : C(I,ℂ)) : Prop :=
  τ 0 = a₀ ∧ (P ∘ quad x)^[j] a₀ = S.chart i 0 ∧
  ¬ Peripheral ((P ∘ quad x)^[j] ⁻¹' S.marks) τ ∧
  ∀ k ∈ R, ¬ ByEnds (Lane.station k).route.start (Lane.station k).route.finish
    ((projectPath x P)^[j] τ)

public theorem Passage.avoids_of_departure
    (d : S.departure i R x P j a₀ τ)
    (v : ByEnds E.start E.finish ((projectPath x P)^[j] τ)) : E.avoids R :=
  fun k p h => d.2.2.2 k p (h.ends.mp v)

public theorem Passage.free_subset (e : E.start = S.side i) (v : E.avoids R) :
    E.testBand ⊆ S.freeStrips i R :=
  fun _ z => ⟨E,e,v,z⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
