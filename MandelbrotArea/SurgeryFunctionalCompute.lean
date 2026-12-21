module

public import MandelbrotArea.SurgeryFunctionalFiber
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
# Joint evaluation of all shifted tests from different levels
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

/-- Finite linear tests may mix levels, residues and time shifts. -/
public inductive Computes (c : ℂ) : (ℕ → ℂ) → ℂ → Prop
  | one : Computes c 1 1
  | mass {q j : ℕ} {U V : Set ℂ} {t : ℂ}
      (v : Level c q U V) (p : IsPrimitiveRoot t q) (y : j < q) :
      Computes c (fiber q j 1) (profile c t q j)
  | position {q j : ℕ} {U V : Set ℂ} {t : ℂ}
      (v : Level c q U V) (p : IsPrimitiveRoot t q) (y : j < q) :
      Computes c (fiber q j (fun i ↦ critical i c)) (location c t q j)
  | add {a b : ℕ → ℂ} {z w : ℂ} (f : Computes c a z) (g : Computes c b w) :
      Computes c (a+b) (z+w)
  | scale {a : ℕ → ℂ} {z : ℂ} (w : ℂ) (f : Computes c a z) :
      Computes c (w • a) (w*z)
  | shift {a : ℕ → ℂ} {z : ℂ} (f : Computes c a z) :
      Computes c (transfer c a) z

public theorem compute (s : InfiniteReturns c) (e : 0 < δ) (h : Witness c δ N S)
    {L : Dual} (v : Realizes c N S L) (u : Computes c a z) :
    Limited a ∧ L a = z := by
  have G := law s e h v
  induction u with
  | one => exact ⟨limited_one,G.one⟩
  | mass g p y => exact ⟨fiber_limited _ _ limited_one,masses s e h v g p y⟩
  | position g p y =>
    exact ⟨fiber_limited _ _ ⟨2,by norm_num,fun i ↦ critical_bound s.exceptional_mem.1 i⟩,
      positions s e h v g p y⟩
  | add _ _ k l => exact ⟨limited_add k.1 l.1,by rw [map_add,k.2,l.2]⟩
  | scale w _ k => exact ⟨limited_mul w k.1,by rw [map_smul,k.2,smul_eq_mul]⟩
  | shift _ k => exact ⟨transfer_limit s k.1,(G.fixed k.1).trans k.2⟩
end Obstruction
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
