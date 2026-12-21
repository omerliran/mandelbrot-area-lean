module

public import MandelbrotArea.SurgeryFourierSum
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
# Compatibility and monotonicity under divisibility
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


namespace Spectrum
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

/-- Every coarser profile is the exact sum on the corresponding
residue classes. This holds without assuming a failure of cancellation. -/
public theorem project (c : ℂ) (u : IsPrimitiveRoot x p) (v : IsPrimitiveRoot t q)
    (g : 0 < q) (d : p ∣ q) (l : j < p) :
    profile c x p j = ∑ i ∈ Finset.range q with i%p=j, profile c t q i := by
  cases q with
  | zero => omega
  | succ q =>
    have b : 0 < p := by omega
    obtain ⟨w,_,H⟩ := v.eq_pow_of_pow_eq_one ((u.pow_eq_one_iff_dvd _).mpr d)
    have E : (fun k ↦ response c (x^k)) =
        fun k ↦ ∑ i ∈ Finset.range p, part (profile c t (q+1)) q p i * (x^k)^i := by
      ext k
      rw [← combine b u,← H,← pow_mul,← value v g c]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm ..
    rw [profile,E,invert u l]
    rfl

public theorem monotone (c : ℂ) (u : IsPrimitiveRoot x p) (v : IsPrimitiveRoot t q)
    (g : 0 < q) (d : p ∣ q) : variation c x p ≤ variation c t q := by
  have y := Nat.pos_of_dvd_of_pos d g
  cases q with
  | zero => omega
  | succ q =>
    unfold variation
    refine le_trans (Finset.sum_le_sum ?_) (group (n:=q) y
      (fun i ↦ ‖profile c t (q+1) i‖)).le
    intro i m
    rw [project c u v g d (Finset.mem_range.mp m)]
    exact norm_sum_le _ _

public theorem independent (c : ℂ) (u : IsPrimitiveRoot x q) (v : IsPrimitiveRoot t q)
    (g : 0 < q) : variation c x q = variation c t q :=
  le_antisymm (monotone c u v g dvd_rfl) (monotone c v u g dvd_rfl)
end Spectrum
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
