module

public import MandelbrotArea.DiskShortMain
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
# Subintervals of the physical contact set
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

/-- Active intervals in a closed part of the original parameter range. -/
@[expose] public def gapsWithin (f : DiskFrames N D χ) (p : M ⊆ N)
    (cL : ContinuousOn L (Icc 0 1)) (α β : ℝ) :=
  {u ∈ activeGaps f p cL | α ≤ u.1 ∧ u.2 ≤ β}

public theorem gapsWithin_finite (k : M.Finite) :
    (gapsWithin f p cL α β).Finite :=
  (f.active_finite p k cL).subset (fun _ h => h.1)

/-- A closed piece with a fixed marked contact at both ends and no
significant gap between them. It may contain infinitely many contacts. -/
public structure Connector (f : DiskFrames N D χ) (p : M ⊆ N)
    (cL : ContinuousOn L (Icc 0 1)) (α β : ℝ) (a : ℂ) : Prop where
  left : DiskHit M D L α a
  right : DiskHit M D L β a
  le : α ≤ β
  quiet : gapsWithin f p cL α β = ∅

public theorem DiskGap.active (g : DiskGap M D L α β a b) (h : g.essential cL f p) :
    (α,β) ∈ activeGaps f p cL := ⟨a,b,g,h⟩

public theorem activeGaps.lt (e : u₁ ∈ activeGaps f p cL) : u₁.1 < u₁.2 := by
  obtain ⟨_,_,g,_⟩ := e
  exact g.lt

public theorem DiskHit.ordered (t : DiskHit M D L α a)
    (w : DiskHit M D L β b) {r : ℝ} (u : r ∈ Icc α β) :
    r ∈ Icc (0:ℝ) 1 := Icc_subset_Icc t.time.1 w.time.2 u

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
