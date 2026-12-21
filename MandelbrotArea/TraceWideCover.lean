module

public import MandelbrotArea.TraceWidePhase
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

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Measurable stopping pieces and the two derivative contributions
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Wide
open Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ}

@[expose] public def tile (c z : ℂ) (h : ℕ) (i : Slot h) :=
  part c z h i ∩ patch c z h ∩ {x | Ready c x h i}

public lemma tile_borel (c z : ℂ) (h : ℕ) (i : Slot h) :
    MeasurableSet (tile c z h i) :=
  ((borel ..).inter (patch_borel ..)).inter ((ready_open h i).preimage
    (continuous_const.prodMk continuous_id)).measurableSet

public theorem cover (e : ‖c‖ ≤ 3) (l : depth h ≤ n) (z : ℂ) :
    {x | ‖(quad c)^[n] x‖ ≤ 1} ∩ patch c z h ⊆ ⋃ i : Slot h, tile c z h i := by
  rintro x ⟨a,b⟩
  have g := confined e l a
  obtain ⟨i,k⟩ := (tests g b.2).2
  refine mem_iUnion.mpr ⟨i,⟨⟨b.1,g,?_,k.2.1.le,?_⟩,b⟩,k⟩
  · exact fun j y ↦ (k.1 ⟨j,y⟩).le
  rcases k.2.2.2 with rfl|u
  · exact g _ le_rfl
  exact u.le

public theorem transfer (l : m ≤ n)
    (q : ‖response c z m‖ < total h * ‖mulAt c z m‖)
    (v : 1 ≤ loss h j * ‖mulAt c z m‖) :
    param n c z ≤ charge (total h) * phase n c z + charge (loss h j) *
      (jac (mulAt c z m) * param (n-m) c ((quad c)^[m] z)) := by
  have d := pos_of_mul_pos_right (one_pos.trans_le v) (loss_pos _ _).le
  have Q : ‖response c z m / mulAt c z m‖ ≤ total h := by
    rw [norm_div,div_le_iff₀ d]
    exact q.le
  have B := split c z m (n-m)
  rw [Nat.add_sub_of_le l] at B
  have f := norm_pos_iff.mp (pos_of_mul_pos_right (one_pos.trans_le v) (loss_pos _ _).le)
  have E : response c z n = response c ((quad c)^[m] z) (n-m) +
      mulAt c z n * (response c z m / mulAt c z m) := by
    rw [B.2,B.1]
    field_simp
  have G := debit _ _ _ _ _ Q E v
  unfold param phase diskMass
  rw [← iterate_add_apply,Nat.sub_add_cancel l]
  split_ifs <;> simp_all only [one_mul,zero_mul,mul_zero,add_zero,le_refl]
end Wide
end Tube

end
end MandelbrotArea.Periods.Backward
