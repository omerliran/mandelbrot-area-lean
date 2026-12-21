module

public import MandelbrotArea.SurgeryTurnValues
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
# A gap for the Fourier variation at every fixed period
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

open Obstruction

public theorem variation_strict (s : InfiniteReturns c) (g : 0 < q) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ U V, Level c q U V →
      ∀ t, IsPrimitiveRoot t q → optimalCost c * Spectrum.variation c t q ≤ R := by
  obtain ⟨R,d,r,f⟩ := functional s g
  refine ⟨R,d,r,?_⟩
  intro U V v t p
  rcases (optimal_range c).1.eq_or_lt with e|e
  · rw [← e,zero_mul]; exact d.le
  obtain ⟨N,S,L,y,l,b⟩ := Sharp.attaining s e
  let a := fun j ↦ correction (profile c t q j)
  have h : Pattern q (fun i ↦ a (i%q)) := by
    refine ⟨fun _ ↦ correction_unit _,fun k i ↦ ?_⟩
    rw [Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod]
  have z := f e b _ h.unit (step_pattern h)
  rw [value_periodic s (half_pos e) y.base l v p a] at z
  unfold a at z
  simp_rw [correct] at z
  rwa [← Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at z

public lemma geometric (b : ‖x‖=1) :
    Pattern 1 (increment (fun i ↦ x^i)) := by
  have g (n : ℕ) : increment (fun i ↦ x^i) n = x := by
    rw [increment,pow_succ,← mul_assoc,mul_comm (conj _),Complex.mul_conj,
      Complex.normSq_eq_norm_sq,norm_pow,b,one_pow,one_pow,Complex.ofReal_one,one_mul]
  exact ⟨fun i ↦ by rw [g,b],fun _ _ ↦ by rw [g,g]⟩
end TurningGap
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
