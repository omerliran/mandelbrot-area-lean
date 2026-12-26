module

public import MandelbrotArea.ReturnStripMain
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
# The full double period of the distinguished strip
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
  {B C : ℝ} {L N : ℕ} {r ε : ℝ}
  {c : Fin (m+1) → ℝ}

public theorem ReturnStrip.double (d : ReturnStrip S x K h H g)
    (c₀ : ∃ Q, ClosedChart Q K) :
    StripShift g 1 (2*S.width 0) 0 := by
  refine ⟨mul_pos zero_lt_two (S.width_pos 0),d.over.map.reg,?_⟩
  intro z i
  rw [two_mul,Complex.ofReal_add,← add_assoc,d.switch c₀ _ ((band_shift _ (S.width 0) _).mpr i),
    d.switch c₀ _ i,neg_neg,Complex.ofReal_zero,add_zero]

public theorem ReturnStrip.period (d : ReturnStrip S x K h H g)
    (c₀ : ∃ Q, ClosedChart Q K) (i : z ∈ band 1) (j : ℤ) :
    g (z + (j:ℂ)*((2*S.width 0:ℝ):ℂ)) = g z := by
  simpa using (d.double c₀).int_step i j

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
