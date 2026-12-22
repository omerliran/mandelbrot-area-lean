module

public import MandelbrotArea.SurgeryResponseRows
public import MandelbrotArea.SurgeryResponseCompact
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

import Mathlib.Analysis.Complex.LocallyUniformLimit

import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The entire test table can be differentiated with respect to the parameter
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response


variable {c t x y z w v u₀ : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding

open Obstruction MandelbrotArea.Univalent
open Renorm.Julia
open ExteriorKernel
open HolomorphicTests
open KernelModulus
namespace TestResponse
variable {f g : ℂ → ℂ} {φ : ℕ → ℂ → ℂ}
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

variable {P : ℂ → ℕ → ℂ → ℂ} {T : ℂ → ℂ → ℂ} {Y : ℕ → ℂ → ℂ}
  {ι : Type} {Z : ι → ℂ → ℂ}
@[expose] public def term (P : ℂ → ℕ → ℂ → ℂ) (i n : ℕ) (z : ℂ) :=
  HolomorphicTests.row z (P z n) n i

@[expose] public def series (P : ℂ → ℕ → ℂ → ℂ) (i : ℕ) (z : ℂ) :=
  ∑' n, term P i n z

public structure Tests (P : ℂ → ℕ → ℂ → ℂ) (B : ℝ) (U : Set ℂ) : Prop where
  op : IsOpen U
  small : U ⊆ M
  family : ∀ z ∈ U, Family (P z) B
  analytic : ∀ j i, AnalyticOnNhd ℂ (fun z ↦ P z j (critical i z)) U

public lemma Tests.row (h : Tests P B U) (i n : ℕ) :
    AnalyticOnNhd ℂ (term P i n) U :=
  row_analytic h.op h.small h.family h.analytic n n i

public lemma Tests.absolute (h : Tests P B U) (i : ℕ) (t : c ∈ U) (J : Finset ℕ) :
    ∑ n ∈ J, ‖term P i n c‖ ≤ 35840 * B :=
  absolute_sum (h.small t) (h.family _ t) i J

public lemma Tests.partial (h : Tests P B U) (i : ℕ) (J : Finset ℕ) :
    DifferentiableOn ℂ (fun z ↦ ∑ n ∈ J, term P i n z) U :=
  DifferentiableOn.fun_sum (fun n _ ↦ (h.row i n).differentiableOn)

public theorem Tests.limit (h : Tests P B U) (i : ℕ) :
    TendstoLocallyUniformlyOn (fun J : Finset ℕ ↦ fun z ↦ ∑ n ∈ J, term P i n z)
      (series P i) atTop U := by
  apply local_limit h.op (h.partial i)
    (B:=35840*B) (fun J z m ↦ (norm_sum_le _ _).trans (h.absolute i m J))
  intro z m
  exact (weighted (h.small m) (h.family _ m) i).of_norm.hasSum

public theorem Tests.holomorphic (h : Tests P B U) (i : ℕ) :
    AnalyticOnNhd ℂ (series P i) U :=
  ((h.limit i).differentiableOn (Eventually.of_forall (h.partial i)) h.op).analyticOnNhd h.op

public theorem Tests.differentiate (h : Tests P B U) (i : ℕ) (t : c ∈ U) :
    HasSum (fun n ↦ deriv (term P i n) c) (deriv (series P i) c) := by
  apply (((h.limit i).deriv (Eventually.of_forall (h.partial i)) h.op).tendsto_at t).congr'
  refine Eventually.of_forall (fun J ↦ ?_)
  exact (HasDerivAt.fun_sum (u:=J) (fun n _ ↦
    (h.row i n _ t).differentiableAt.hasDerivAt)).deriv
end TestResponse
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
