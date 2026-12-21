module

public import MandelbrotArea.CubicGuardRecord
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

/-!
# Time and radius records among bounded exits
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Shield

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}
  {α β w κ η B₀ : ℝ} {U : Set ℂ}

open Trimmed


/-- A record is taken only over visits of bounded exit derivative. -/
@[expose] public def cost (c : ℂ) (q n : ℕ) : ℝ :=
  ((n+1:ℕ):ℝ)*‖critical n c‖^q

public structure Chosen (c : ℂ) (K : ℝ) (q n : ℕ) : Prop where
  exit : ‖dyn c (n+1)‖ ≤ K
  least : ∀ i ≤ n, ‖dyn c (i+1)‖ ≤ K → cost c q n ≤ cost c q i

public lemma choose (q : ℕ) (h : ‖dyn c (n+1)‖ ≤ K) :
    ∃ i ≤ n, Chosen c K q i ∧ cost c q i ≤ cost c q n := by
  classical
  let I := (Finset.range (n+1)).filter fun j ↦ ‖dyn c (j+1)‖ ≤ K
  have a : n ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩
  obtain ⟨i,l,z⟩ := I.exists_min_image (cost c q) ⟨n,a⟩
  obtain ⟨t,w⟩ := Finset.mem_filter.mp l
  have y := Finset.mem_range.mp t
  exact ⟨i,by omega,⟨w,fun j u r ↦ z j
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),r⟩)⟩,z _ a⟩

public theorem chosen_share (d : Carve.Budget C) (b : 65536*limit C ≤ K)
    (s : InfiniteReturns c) (h : Chosen c K q n) (l : i ≤ n)
    (e : ‖dyn c (i+1)‖ ≤ K) :
    ∃ j ≤ i, share (j+1) (i+1)^OrbitPower.exponent ≤ 256 * ‖dyn c (i+1)‖ ∧
      1 ≤ share (j+1) (i+1) * (16384*‖critical i c‖/‖critical n c‖)^q := by
  classical
  have p := norm_pos_iff.mpr (s.no_center i)
  have a := norm_pos_iff.mpr (s.no_center n)
  let P (j : ℕ) := ‖critical j c‖ < 16384*‖critical i c‖ ∧ ‖dyn c (j+1)‖ ≤ K
  have y : P i := ⟨by linarith only [p],e⟩
  have W : ∃ j, P j := ⟨_,y⟩
  let j := Nat.find W
  have H : j ≤ i := Nat.find_min' W y
  have U : P j := Nat.find_spec W
  have V := Trimmed.returns d (no_short s _) (Nat.succ_pos j) (Nat.succ_le_succ H)
    (fun k o z ↦ lt_of_not_ge fun w ↦ Nat.find_min W (by omega : k < j) ⟨z,w.trans b⟩)
  refine ⟨j,H,V,?_⟩
  rw [share,div_pow,div_mul_div_comm,le_div_iff₀ (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ l :
      ((i+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ)) (by positivity : 0 ≤ ‖critical n c‖^q)).trans
    ((h.least j (H.trans l) U.2).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) U.1.le _) (by positivity)))
end Shield

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
