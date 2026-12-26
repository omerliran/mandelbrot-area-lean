module

public import MandelbrotArea.DiskDepthMain
public import MandelbrotArea.FiniteExteriorFibers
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
# Critical values of the raw polynomial in the physical disks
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

/-- The raw positive critical orbit, ending at the specified time.
Repeated values only occur once. -/
@[expose] public def rawPost (x : ℂ) (h : ℕ) : Set ℂ :=
  (fun r : ℕ => (quad x)^[r] 0) '' Ioc 0 h

/-- Inverse images of all branch values under the raw polynomial. -/
@[expose] public def rawBad (x : ℂ) (h : ℕ) : Set ℂ :=
  ((quad x)^[h]) ⁻¹' rawPost x h

public theorem rawPost_finite (x : ℂ) (h : ℕ) : (rawPost x h).Finite :=
  (finite_Ioc 0 h).image _

public theorem mem_rawPost : z ∈ rawPost x h ↔
    ∃ r : ℕ, (0 < r ∧ r ≤ h) ∧ (quad x)^[r] 0 = z := Iff.rfl

/-- At a retained inverse mark the disk maps into the island
labelled by the pushed orbit, for either choice of dynamics. -/
public theorem Layered.mapsTo_hole (l : Layered m x P ψ φ s G k h D)
    (e : T = quad x ∨ T = P ∘ quad x) (p : j ≤ h) (r : i ≤ m)
    (b : (P ∘ quad x)^[j] a = (quad x)^[i] 0) :
    MapsTo (T^[j]) (D a) (hole m x ψ φ s G k (h-j) i) :=
  fun z t => (l.cut T e j p i r z).mpr ⟨a,b,t⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
