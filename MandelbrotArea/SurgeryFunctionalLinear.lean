module

public import MandelbrotArea.SurgeryFunctionalLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Linear extension from the space of admissible sequences
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {M : ℝ} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
namespace Obstruction
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

public abbrev Dual := (ℕ → ℂ) →ₗ[ℂ] ℂ

/-- We use the extension only on the admissible subspace. -/
public theorem linear_limit (e : 0 < δ) (h : Witness c δ N S) :
    ∃ L : Dual, ∀ a, Admissible c a →
      Tendsto (fun n ↦ action c (S n) (N n) a) tailFilter (𝓝 (L a)) := by
  let f : space c →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦ limitValue c N S a
      map_add' := by
        intro a b
        have w := (action_limit e h (a:=a) a.property).add (action_limit e h (a:=b) b.property)
        apply tendsto_nhds_unique (action_limit e h (a:=(a:ℕ → ℂ)+(b:ℕ → ℂ)) ((space c).add_mem a.property b.property))
        simpa only [action_add] using w
      map_smul' := by
        intro z a
        have w := (action_limit e h (a:=a) a.property).const_mul z
        apply tendsto_nhds_unique (action_limit e h (a:=z • (a:ℕ → ℂ))
          ((space c).smul_mem z a.property))
        simpa only [action_smul,smul_eq_mul,RingHom.id_apply] using w }
  obtain ⟨L,u⟩ := LinearMap.exists_extend f
  refine ⟨L,fun a v ↦ ?_⟩
  change Tendsto _ _ (𝓝 ((L.comp (space c).subtype) ⟨a,v⟩))
  rw [u]
  exact action_limit e h v
end Obstruction
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
