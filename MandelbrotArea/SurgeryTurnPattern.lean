module

public import MandelbrotArea.SurgeryTurnNoRays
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
# Compactness of periodic directions at any fixed period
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
open Obstruction.Sliding
open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
namespace TurningGap
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

public structure Pattern (q : ℕ) (u : ℕ → ℂ) : Prop where
  unit : ∀ i, ‖u i‖=1
  repeats : ∀ k i, u (k*q+i) = u i

public lemma shifted_pattern (h : Pattern q u) (n : ℕ) : Pattern q (fun i ↦ u (n+i)) := by
  refine ⟨fun _ ↦ h.unit _,fun k i ↦ ?_⟩
  rw [add_left_comm,h.repeats]

public lemma pattern_compact (q : ℕ) : IsCompact {u | Pattern q u} := by
  have y : IsCompact {u : ℕ → ℂ | ∀ i, u i ∈ sphere 0 1} :=
    isCompact_pi_infinite fun _ ↦ isCompact_sphere _ _
  have e : IsClosed (⋂ k : ℕ, ⋂ i : ℕ, {u : ℕ → ℂ | u (k*q+i) = u i}) :=
    isClosed_iInter fun k ↦ isClosed_iInter fun i ↦
      isClosed_eq (continuous_apply _) (continuous_apply _)
  convert y.inter_right e using 1
  ext u
  simp only [mem_ofPred_eq,mem_inter_iff,mem_sphere,dist_zero_right,mem_iInter]
  exact ⟨fun h ↦ ⟨h.unit,h.repeats⟩,fun h ↦ ⟨h.1,h.2⟩⟩

public lemma aligned (b : ‖w‖=1) (e : loss (z * conj w)=0) : z=w*(‖z‖:ℂ) := by
  have E := loss_zero e
  rw [norm_mul,Complex.norm_conj,b,mul_one] at E
  rw [← E,mul_left_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,b,one_pow,
    Complex.ofReal_one,mul_one]
end TurningGap
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
