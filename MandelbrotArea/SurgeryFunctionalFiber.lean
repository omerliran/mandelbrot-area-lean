module

public import MandelbrotArea.SurgeryFunctionalDuality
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
# The same functional realizes all Fourier data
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

@[expose] public def fiber (q j : ℕ) (a : ℕ → ℂ) :=
  fun i ↦ if i%q=j then a i else 0

public lemma fiber_limited (q j : ℕ) (h : Limited a) : Limited (fiber q j a) := by
  obtain ⟨R,v,u⟩ := h
  refine ⟨R,v,fun i ↦ ?_⟩
  rw [fiber]
  split
  · exact u _
  simpa only [norm_zero] using v

public lemma action_fiber (c : ℂ) (F : Finset (ℕ × ℕ)) (n q j : ℕ) (a : ℕ → ℂ) :
    action c F n (fiber q j a) =
      part (fun i ↦ mask c F i * (dyn c i)⁻¹ * a i) n q j / shifted c F 0 := by
  simp only [action,fiber,mul_ite,mul_zero,part,Finset.sum_filter]

public lemma masses (s : InfiniteReturns c) (e : 0 < δ) (h : Witness c δ N S)
    {L : Dual} (b : Realizes c N S L)
    (v : Level c q U V) (p : IsPrimitiveRoot t q) (y : j < q) :
    L (fiber q j 1) = profile c t q j := by
  apply tendsto_nhds_unique (b _ (admissible_of_limited c (fiber_limited q j (a:=1) limited_one)))
  simp only [action_fiber,Pi.one_apply,mul_one]
  exact (Spectrum.coefficient s e h v p y).mono_left (Ultrafilter.of_le _)

public lemma positions (s : InfiniteReturns c) (e : 0 < δ) (h : Witness c δ N S)
    {L : Dual} (b : Realizes c N S L)
    (v : Level c q U V) (p : IsPrimitiveRoot t q) (y : j < q) :
    L (fiber q j (fun i ↦ critical i c)) = location c t q j := by
  have w : Limited (fun i ↦ critical i c) :=
    ⟨2,by norm_num,fun _ ↦ critical_bound s.exceptional_mem.1 _⟩
  apply tendsto_nhds_unique (b _ (admissible_of_limited c (fiber_limited q j w)))
  simp only [action_fiber]
  exact (located s e h v p y).mono_left (Ultrafilter.of_le _)
end Obstruction
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
