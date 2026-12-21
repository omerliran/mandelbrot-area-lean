module

public import MandelbrotArea.CubicGuardPower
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
# Selecting records from polynomially small bounded returns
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


/-- Polynomially small returns with bounded exit derivative. -/
@[expose] public def Timely (c : ℂ) :=
  ∃ q : ℕ, ∃ K T : ℝ, 0 < q ∧
    ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K ∧ cost c q n ≤ T

public theorem small (s : InfiniteReturns c)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K ∧ cost c q n ≤ t)
    (p : 0 < ε) :
    ∃ n, ‖dyn c (n+1)‖ ≤ K ∧ cost c (q+1) n < ε := by
  let L := max 1 t
  have z := lt_of_lt_of_le zero_lt_one (le_max_left 1 t)
  have l : 0 < L := z
  have g : 0 < ε/L := div_pos p l
  obtain ⟨N,y⟩ := exists_nat_gt (L/(ε/L)^q)
  obtain ⟨n,⟨e,b⟩,w⟩ := (h.and_eventually (eventually_ge_atTop N)).exists
  have o := norm_pos_iff.mpr (s.no_center n)
  have B := b.trans (le_max_right (1:ℝ) _)
  have d : ‖critical n c‖ < ε/L := by
    by_contra! k
    have A : L < ((n+1:ℕ):ℝ)*(ε/L)^q :=
      (div_lt_iff₀ (pow_pos g _)).mp
        (y.trans_le (by exact_mod_cast (show N ≤ n+1 by omega)))
    exact A.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ g.le k q)
      (Nat.cast_nonneg _)).trans B)
  refine ⟨n,e,?_⟩
  rw [cost,pow_succ,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right B o.le).trans_lt ((lt_div_iff₀' l).mp d)

public theorem records (s : InfiniteReturns c)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K ∧ cost c q n ≤ t)
    (b : K ≤ L) (p : 0 < ε) :
    ∃ i, Chosen c L (q+1) i ∧ ‖critical i c‖ < ε := by
  obtain ⟨n,e,g⟩ := small s h (pow_pos p (q+1))
  obtain ⟨i,_,I,u⟩ := choose (q+1) (e.trans b)
  refine ⟨i,I,lt_of_pow_lt_pow_left₀ (q+1) p.le ?_⟩
  exact (le_mul_of_one_le_left (pow_nonneg (norm_nonneg _) (q+1))
    (Nat.one_le_cast.mpr (Nat.succ_pos i))).trans_lt (u.trans_lt g)

public theorem slow (h : ¬ Timely c) (q : ℕ) (a : 0 < q) (K T : ℝ) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K → T < cost c q n := by
  by_contra v
  apply h
  refine ⟨q,K,T,a,(not_eventually.mp v).mono ?_⟩
  intro n b
  push Not at b
  exact b
end Shield

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
