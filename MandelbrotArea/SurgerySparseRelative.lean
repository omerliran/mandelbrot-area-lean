module

public import MandelbrotArea.SurgerySparseLimit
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
# A relative derivative budget on one finite interval
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Envelope Renorm.Expansion Renorm.Julia
open SummableOrbit

namespace Diffuse

variable {c x y z w : ℂ} {n i j k m q : ℕ} {s t : ℤ}
  {r R A C B ε δ : ℝ} {a b u : ℤ → ℂ} {Z : ℕ → ℂ}


@[expose] public def interval (i m : ℕ) := Finset.Icc (i-m) (i+m)

@[expose] public def relative (c : ℂ) (i m : ℕ) (t : ℤ) :=
  if t ∈ Finset.Icc (-(m:ℤ)) (m:ℤ) then dyn c i/dyn c ((i:ℤ)+t).toNat else 0

public lemma relative_bound (l : m ≤ i) (J : Finset ℤ) :
    ∑ t ∈ J, ‖relative c i m t‖ ≤ ‖dyn c i‖ *
      ∑ j ∈ interval i m, ‖dyn c j‖⁻¹ := by
  let L := Finset.Icc (-(m:ℤ)) (m:ℤ)
  calc
    _ = ∑ t ∈ J ∩ L, ‖dyn c i‖ * ‖dyn c ((i:ℤ)+t).toNat‖⁻¹ := by
      rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
      exact Finset.sum_congr rfl fun t _ ↦ by
        simp only [relative,apply_ite norm,norm_mul,norm_inv,norm_zero,div_eq_mul_inv,L]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum_of_injOn (fun t ↦ ((i:ℤ)+t).toNat) ?_ ?_
        (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ by positivity)
      · intro a h b k eq
        have u := Finset.mem_Icc.mp (Finset.mem_inter.mp h).2
        have v := Finset.mem_Icc.mp (Finset.mem_inter.mp k).2
        dsimp at eq
        omega
      · intro a v
        obtain ⟨t,j,rfl⟩ := Finset.mem_image.mp v
        have u := Finset.mem_Icc.mp (Finset.mem_inter.mp j).2
        exact Finset.mem_Icc.mpr (by omega)
end Diffuse

end
end MandelbrotArea.Periods.Surgery.RootFloor
