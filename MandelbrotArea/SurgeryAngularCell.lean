module

public import MandelbrotArea.SurgeryAngularEstimate
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A small neighborhood of any point on the comparison circle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Angular

open Visits Layer
open scoped Classical ComplexConjugate
open Crowd Energy

variable {H G : ↑components} {I J : Finset (↑components)} {D d α : ℝ}

variable {N : ℕ}


@[expose] public def cell (c : ℂ) (D : ℝ) (N : ℕ) (x : ℂ) (H : ↑components) :=
  if (N:ℝ)*‖1-x*coordinate c D H‖^2 < 16 then (1:ℝ) else 0

@[expose] public def cellMass (c : ℂ) (n : ℕ) (D : ℝ) (J : Finset (↑components))
    (N : ℕ) (x : ℂ) :=
  ∑ H ∈ J, times n H * cell c D N x H

public lemma radial_part (s : c ∉ attracting) (v : dist c (central H).val ≤ D) (w : ‖x‖ = 1) :
    1 - ‖x * coordinate c D H‖^2 ≤ 2 * Real.log (D / dist c (central H).val) := by
  have p := center_dist_pos s H
  have q := p.trans_le v
  rw [norm_mul,w,one_mul,coordinate,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos q,← dist_eq_norm,dist_comm]
  have t := Real.log_le_sub_one_of_pos (div_pos p q)
  rw [Real.log_div p.ne' q.ne'] at t
  rw [Real.log_div q.ne' p.ne']
  linarith only [t,sq_nonneg (1-dist c (central H).val/D)]

public lemma estimate (s : c ∉ attracting) (v : dist c (central H).val ≤ D)
    (w : ‖x‖ = 1) (j : 0 < N) :
    (test N (x*coordinate c D H)).re ≤ -(3*N/8:ℝ) +
      (N:ℝ)^2 / 16 * Real.log (D / dist c (central H).val) + 2*(N:ℝ)^2 * cell c D N x H := by
  have p := center_dist_pos s H
  have q := p.trans_le v
  have u : ‖x*coordinate c D H‖ ≤ 1 := by rw [norm_mul,w,one_mul]; exact unit q v
  rw [cell]
  split
  · have a : 1 ≤ (N:ℝ) := by exact_mod_cast j
    have y := Real.log_nonneg ((one_le_div p).mpr v)
    linarith only [coarse N u,a,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) N),
      mul_nonneg (sq_nonneg (N:ℝ)) y]
  rename_i k
  linarith only [far u (le_of_not_gt k),
    mul_le_mul_of_nonneg_left (radial_part s v w) (sq_nonneg (N:ℝ))]

end Angular

end
end MandelbrotArea.Periods.Surgery
