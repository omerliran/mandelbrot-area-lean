module

public import MandelbrotArea.SurgeryTurnMonotone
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
# Exclusion of persistent alignment on periodic rays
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

/-- Even on the closure of the critical orbit, no choice of periodic
rays can contain a forward trajectory forever. -/
public theorem no_rays (s : InfiniteReturns c) (v : x ∈ orbitSet c) (g : 0 < q)
    (b : ∀ i, ‖u i‖=1) (p : ∀ k i : ℕ, u (k*q+i) = u i)
    (h : ∀ i, point c x i=u i*(‖point c x i‖:ℂ)) : False := by
  let X := fun k : ℕ ↦ ‖point c x (k*q)‖
  let Y := fun k : ℕ ↦ point c x (k*2*q)
  have H : ordered X (fun k ↦ X (k+1)) := by
    simpa only [X,Nat.succ_mul] using shifted_order b p h q
  obtain ⟨R,a⟩ : ∃ R, Tendsto (fun k ↦ X (k*2)) atTop (𝓝 R) := by
    rcases even_order H with k|k
    · exact ⟨_,tendsto_atTop_ciSup k ⟨2,by
        rintro _ ⟨i,rfl⟩
        exact orbit_closed_bound s (orbit_closed_forward v _)⟩⟩
    exact ⟨_,tendsto_atTop_ciInf k ⟨0,by rintro _ ⟨i,rfl⟩; exact norm_nonneg _⟩⟩
  have y : Tendsto Y atTop (𝓝 (u 0 * (R:ℂ))) := by
    refine (a.ofReal.const_mul (u 0)).congr' (Eventually.of_forall fun n ↦ ?_)
    have t := p (n*2) 0
    rw [add_zero] at t
    simpa only [Y,X,t] using (h (n*2*q)).symm
  have l := (orbitSet_compact s).isClosed.mem_of_tendsto y
    (Eventually.of_forall fun i ↦ orbit_closed_forward v _)
  apply no_periodic s l (mul_pos (by decide : 0 < 2) g)
  apply tendsto_nhds_unique (((cont_point c (2*q)).tendsto _).comp y)
  refine (y.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall fun n ↦ ?_)
  simp only [Y,comp_apply,point,Nat.succ_mul,add_mul]
  rw [← iterate_add_apply,add_comm]
  simp only [zero_mul,zero_add]
end TurningGap
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
