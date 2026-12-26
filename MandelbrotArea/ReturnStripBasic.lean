module

public import MandelbrotArea.ChosenReturnMain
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
# Extending the chosen inverse to one full physical strip
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {m n k u i j : ℕ} {x a z y : ℂ} {ψ φ : ℂ → ℂ}
  {δ h s : ℝ} {b : Sizes} {G : ℕ → ℂ → ℂ} {P : ℂ ≃ₜ ℂ}
  {S T : Layout (Fin (m+1))} {K U V D W : Set ℂ} {H F Q : ℂ → ℂ}
  {α β : ℂ → ℂ} {t : ℝ} {g : ℂ → ℂ}
  {f : ℂ → ℂ} {w : ℂ}

/-- The lift of the initial strip through the full iterate. Its
quadratic image agrees with the chosen regular inverse on a low band.
No sign of the period is assumed. -/
public structure ReturnStrip (S : Layout (Fin (m+1))) (x : ℂ) (K : Set ℂ)
    (h : ℝ) (H g : ℂ → ℂ) : Prop where
  pair : ReturnPair S x K h
  inv : ReturnInverse x m (S.pool 0 h) H
  pos : 0 < h
  small : h < 1/2
  over : OverStrip S 0 x (m+1) g
  agree : ∀ z ∈ band h, quad x (g z) = H (S.strip 0 z)

public theorem ReturnStrip.misses (d : ReturnStrip S x K h H g)
    (p : z ∈ band 1) : g z ∉ K := by
  intro e
  apply (S.stripEnd 0).misses z p
  rw [← d.over.over z p,← d.pair.image]
  exact mem_image_of_mem _ e

public theorem ReturnStrip.nonzero (d : ReturnStrip S x K h H g)
    (p : z ∈ band 1) : g z ≠ 0 := fun e => d.misses p (e.symm ▸ d.pair.zero)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
