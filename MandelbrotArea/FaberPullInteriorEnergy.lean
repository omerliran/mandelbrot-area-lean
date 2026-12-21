module

public import MandelbrotArea.FaberPullInteriorIdentity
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
# Evaluation of the whole weighted coefficient table and vanishing normalized derivative energy
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (iterate_entire)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Periods.Renorm.Recurrence
open Periods.Renorm.Tip (bounded_of)
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


/-- All normalized energy is accounted for by the dyadic layers. -/
public theorem full : Layers.total = 1 := Harmonic.saturation.mpr typical_null

public theorem table :
    ∑' m : ℕ, (2*(m:ℝ)+1)*∑' j, ‖Layers.value m j‖^2 = 1 := by
  have t := full
  rw [Layers.total,Layers.summable_weights.tsum_prod] at t
  simpa only [Layers.weights,Layers.moment,tsum_mul_left] using t

public theorem orbit_decay : Tendsto Layers.internal atTop (𝓝 0) :=
  Harmonic.small_orbit typical_null

public theorem derivative_energy :
    Tendsto (fun n : ℕ ↦ (∫ c in M, ‖deriv (critical n) c‖^2) / (π * (2:ℝ)^n))
      atTop (𝓝 0) := by
  simpa only [Layers.internal,density,Block.degree,Nat.cast_pow,Nat.cast_ofNat] using
    (show Tendsto (fun n ↦ Layers.internal n) atTop (𝓝 0) from orbit_decay)

public theorem charges :
    Tendsto (fun n : ℕ ↦ ∑' i, Layers.charge n i) atTop (𝓝 1) := by
  have d := (tendsto_const_nhds (x:=(1:ℝ))).sub orbit_decay
  rw [sub_zero] at d
  exact d.congr fun n ↦ (Layers.exact_cost n).tsum_eq.symm

public theorem mean_zero :
    Tendsto (fun R ↦ Real.circleAverage (fun z ↦ Dynamical.size (Passage.param z)) 0 R)
      (𝓝[<] 1) (𝓝 0) :=
  Dynamical.saturation_iff.mp full
end
end MandelbrotArea.Faber.Pull
