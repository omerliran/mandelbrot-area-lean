module

public import MandelbrotArea.FaberPullDensityCompact
public import Ray.Analytic.Log
public import Ray.Koebe.Koebe
public import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Zero planar measure of the Julia boundary at almost every landing angle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (iterate_entire)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Periods (ThickAt thick_ae)
open Periods.Renorm.Tip (bounded_of)
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


public theorem ae_interior (a : Regular c) : body c =ᵐ[volume] interior (body c) := by
  have m := (body_compact a.mem).measurableSet
  filter_upwards [(ae_restrict_iff' m).mp (thick_ae _),
    (ae_restrict_iff' m).mp (frequent a)] with x h d
  exact propext ⟨fun e ↦ thick_interior a.mem e (h e) (d e),fun e ↦ interior_subset e⟩

public theorem julia_null (a : Regular c) : volume (frontier (body c)) = 0 := by
  rw [frontier,(body_compact a.mem).isClosed.closure_eq]
  exact (ae_eq_set.mp (ae_interior a)).1

public theorem body_area (a : Regular c) :
    volume (body c) = volume (interior (body c)) :=
  measure_congr (ae_interior a)

public theorem typical_julia_null : ∀ᵐ θ ∂volume.restrict angles,
    volume (frontier (body (land θ))) = 0 :=
  typical.mono fun _ h ↦ julia_null h

public theorem typical_body_area : ∀ᵐ θ ∂volume.restrict angles,
    volume (body (land θ)) = volume (interior (body (land θ))) :=
  typical.mono fun _ h ↦ body_area h
end
end MandelbrotArea.Faber.Pull
