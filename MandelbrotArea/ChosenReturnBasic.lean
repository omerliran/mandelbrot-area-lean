module

public import MandelbrotArea.ReturnIslandsMain
public import MandelbrotArea.InverseDomain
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
# The regular inverse selected by the physical critical value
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

/-- The single regular inverse of the last m steps, selected over the
physical target by the critical value of the full return. -/
public structure ReturnInverse (x : ℂ) (m : ℕ) (V : Set ℂ) (H : ℂ → ℂ) : Prop where
  reg : AnalyticOnNhd ℂ H V
  over : ∀ z ∈ V, (quad x)^[m] (H z) = z
  center : H ((quad x)^[m+1] 0) = x

/-- Pull back the first, quadratic step in full. -/
@[expose] public def chosenSource (x : ℂ) (V : Set ℂ) (H : ℂ → ℂ) :=
  quad x ⁻¹' (H '' V)

public theorem ReturnInverse.inj (d : ReturnInverse x m V H) : InjOn H V :=
  LeftInvOn.injOn (show LeftInvOn (quad x)^[m] H V from fun _ j => d.over _ j)

public theorem ReturnInverse.value (d : ReturnInverse x m V H)
    (p : y ∈ V) (e : quad x z = H y) : (quad x)^[m+1] z = y := by
  rw [iterate_succ_apply,e,d.over y p]

public theorem ReturnInverse.maps (d : ReturnInverse x m V H) :
    MapsTo (quad x)^[m+1] (chosenSource x V H) V := by
  rintro z ⟨y,j,e⟩
  rw [d.value j e.symm]
  exact j

public theorem ReturnInverse.back (d : ReturnInverse x m V H)
    (p : z ∈ chosenSource x V H) : H ((quad x)^[m+1] z) = quad x z := by
  obtain ⟨y,j,e⟩ := p
  rw [d.value j e.symm]
  exact e

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
