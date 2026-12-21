module

public import MandelbrotArea.SurgeryTurnOrder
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
# Monotone subsequence at twice the return period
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

public lemma shifted_order (b : ∀ i, ‖u i‖=1)
    (p : ∀ k i : ℕ, u (k*q+i) = u i)
    (h : ∀ i, point c x i=u i*(‖point c x i‖:ℂ)) (i : ℕ) :
    ordered (fun k ↦ ‖point c x (k*q)‖) (fun k ↦ ‖point c x (k*q+i)‖) := by
  induction i with
  | zero => exact Or.inl fun _ _ e ↦ e
  | succ i ih =>
    apply transitive ih
    have g (k : ℕ) :
        ‖point c x (k*q+(i+1))‖ =
          rayStep c (u i) (u (i+1)) ‖point c x (k*q+i)‖ := by
      rw [← add_assoc,ray b h,p,add_assoc,p]
    simp_rw [g]
    exact ray_order _ _ _ fun _ ↦ norm_nonneg _

public lemma even_order {X : ℕ → ℝ} (h : ordered X (fun k ↦ X (k+1))) :
    Monotone (fun k ↦ X (k*2)) ∨ Antitone (fun k ↦ X (k*2)) := by
  have b := twice h
  rcases le_total (X 0) (X 2) with e|e
  · left
    apply monotone_nat_of_le_succ
    intro k
    induction k with
    | zero => simpa using e
    | succ k ih =>
      simpa only [Nat.succ_mul] using b _ _ ih
  right
  apply antitone_nat_of_succ_le
  intro k
  induction k with
  | zero => simpa using e
  | succ k ih =>
    simpa only [Nat.succ_mul] using b _ _ ih
end TurningGap
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
