module

public import MandelbrotArea.SurgeryFourierLocation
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
# A uniform test by independent affine functions on the return classes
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

public theorem affine_norm (h : Separate (n+1) F) {z w : ℂ}
    (b : ∀ i : ℕ, i%q=j → ‖z + w*critical i c‖ ≤ 1) :
    ‖z * part (fun i ↦ mask c F i * (dyn c i)⁻¹) n q j +
      w * part (fun i ↦ mask c F i * (dyn c i)⁻¹ * critical i c) n q j‖ ≤
      ∑ i ∈ Finset.range (n+1) with i%q=j, ‖dyn c i‖⁻¹ := by
  rw [part,part,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i g ↦ ?_)
  rw [show z * (mask c F i * (dyn c i)⁻¹) +
          w * (mask c F i * (dyn c i)⁻¹ * critical i c) =
        (z + w*critical i c)*mask c F i*(dyn c i)⁻¹ by ring,
    norm_mul,norm_mul,norm_inv]
  exact mul_le_of_le_one_left (by positivity)
    ((mul_le_of_le_one_left (norm_nonneg _) (b i (Finset.mem_filter.mp g).2)).trans
      (mask_le c h i))

@[expose] public def test (c t : ℂ) (q : ℕ) (a b : ℕ → ℂ) :=
  ∑ j ∈ Finset.range q, ‖a j * profile c t q j + b j * location c t q j‖

public theorem affine (s : InfiniteReturns c) (e : 0 < δ) (h : Witness c δ N S)
    (v : Level c q U V) (p : IsPrimitiveRoot t q)
    (g : ∀ i, ‖a (i%q) + b (i%q)*critical i c‖ ≤ 1) : test c t q a b ≤ 1/δ := by
  apply le_of_tendsto (tendsto_finsetSum (Finset.range q) fun j m ↦
    (((coefficient s e h v p (Finset.mem_range.mp m)).const_mul (a j)).add
      ((located s e h v p (Finset.mem_range.mp m)).const_mul (b j))).norm)
  filter_upwards with n
  simp only [← mul_div_assoc,← add_div,norm_div,← Finset.sum_div]
  rw [div_le_div_iff₀ (norm_pos_iff.mpr (nonzero e h n)) e,one_mul,mul_comm]
  apply le_trans _ (h.big n).le
  apply mul_le_mul_of_nonneg_left _ e.le
  refine (Finset.sum_le_sum ?_).trans_eq (group v.pos (fun i ↦ ‖dyn c i‖⁻¹))
  intro j _
  apply affine_norm (h.separate n)
  rintro i rfl
  exact g i
end Spectrum
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
