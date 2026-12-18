module

public import MandelbrotArea.MarkedWindow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Recovering the unweighted radial sum from windows of one continued branch
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Marked
open Carve

variable {ι : Type*} {l : Filter ι} {U : ι → ↑components} {radii : ι → ℝ}

public theorem mass_limit [l.IsCountablyGenerated]
    (v : ∀ᶠ i in l, Continues (U i) (radii i))
    (h : Tendsto (fun i ↦ radii i * jac (U i)) l atTop) (k : ℕ) :
    Tendsto (fun i ↦ Shape.mass (U i) k) l (𝓝 (Periods.area k)) := by
  obtain ⟨r,s,d⟩ := extract v h
  exact Shape.mass_limit s d k

public theorem area_limit (v : ∀ᶠ i in l, Continues (U i) (radii i))
    (h : Tendsto (fun i ↦ radii i * jac (U i)) l atTop) :
    Tendsto (fun i ↦ jac (U i)^2 * volume.real (U i).val) l (𝓝 (3*π/2)) := by
  obtain ⟨r,s,d⟩ := extract v h
  exact Shape.area_limit s d

public theorem radial [l.IsCountablyGenerated] [l.NeBot]
    (v : ∀ᶠ i in l, Continues (U i) (radii i))
    (h : Tendsto (fun i ↦ radii i * jac (U i)) l atTop) :
    TendstoUniformlyOn (fun i ↦ Shape.localAtom (U i)) scaledRadial l {w : ℂ | ‖w‖ = 1} ∧
    HasSum (fun k ↦ -2 * ((limUnder l (fun i ↦ Shape.mass (U i) k) : ℝ) : ℂ)) Shape.radialTotal := by
  obtain ⟨r,s,d⟩ := extract v h
  exact ⟨Shape.uniform_atoms s d,Shape.total_from_centers s d⟩

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
