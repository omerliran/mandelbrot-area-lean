module

public import MandelbrotArea.SurgeryCauchySeeds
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
# Koebe disks for all inverse depths
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w v u₀ : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding
open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Obstruction MandelbrotArea.Univalent
namespace ExteriorKernel
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

public lemma gap (a : 5 ≤ ‖w‖) (e : ‖y‖ ≤ 2) : y ∉ ball w 1 := by
  intro h
  have b := dist_triangle w y 0
  rw [dist_zero_right,dist_zero_right,dist_comm w y] at b
  linarith only [mem_ball.mp h,b,e,a]

public lemma free (s : c ∈ M) (a : 5 ≤ ‖w‖) : misses c w 1 :=
  fun i ↦ gap a (critical_bound s i)

public lemma member_bound (s : c ∈ M) : ‖c‖ ≤ 2 := by
  simpa only [critical_eq,iterate_zero_apply] using critical_bound s 0

/-- Uniform fractions of inverse derivative lengths work at all depths. -/
@[expose] public def room (c : ℂ) (n : ℕ) (x : ℂ) := ‖mulAt c x n‖⁻¹/8

public lemma node_disk (s : c ∈ M) (a : 5 ≤ ‖w‖) (e : x ∈ nodes c w n) :
    0 < room c n x ∧ ∀ y ∈ ball x (2*room c n x),
      (quad c)^[n] y ∈ ball w 1 ∧ ((quad c)^[n] y = w → y = x) := by
  obtain ⟨g,h,rfl⟩ := pullback zero_lt_one (free s a) (mem_nodes.mp e)
  have b := h.slope Charts.center_mem
  have p : ‖mulAt c (g 0) n‖ ≠ 0 := left_ne_zero_of_mul (by rw [b]; norm_num)
  have r : 2 * room c n (g 0) = ‖deriv g 0‖ / 4 := by
    rw [room,show ‖mulAt c (g 0) n‖⁻¹ = ‖deriv g 0‖ from inv_eq_of_mul_eq_one_right b]
    ring
  refine ⟨by unfold room; positivity,?_⟩
  rw [r]
  intro y d
  obtain ⟨v,u,rfl⟩ := koebe_quarter h.ana h.inj d
  rw [h.solves v u,Complex.ofReal_one,one_mul]
  refine ⟨by simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using
    (show v ∈ ball 0 1 from u),?_⟩
  intro l
  rw [show v=0 by simpa using l]
end ExteriorKernel
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
