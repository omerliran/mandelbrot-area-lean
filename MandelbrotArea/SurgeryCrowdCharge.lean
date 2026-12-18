module

public import MandelbrotArea.SurgeryCircuitDegree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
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
# Logarithmic contributions of the local centers with exact multiplicity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Crowd

open Visits Cluster Circuit
open scoped Classical
variable {H G : ↑components} {I J : Finset (↑components)} {d t₀ : ℝ}

@[expose] public def times (n : ℕ) (G : ↑components) : ℝ :=
  ((n/period G:ℕ):ℝ)

public lemma times_nonneg (n : ℕ) (G : ↑components) : 0 ≤ times n G := Nat.cast_nonneg _

public lemma times_one (h : period G ≤ n) : 1 ≤ times n G := by
  unfold times
  exact_mod_cast Nat.div_pos h (period_pos G)

public lemma times_mono (j : i ≤ n) (G : ↑components) :
    times i G ≤ times n G := by
  unfold times
  exact_mod_cast Nat.div_le_div_right j

@[expose] public def charge (c : ℂ) (n : ℕ) (d : ℝ) (G : ↑components) :=
  times n G * Real.log (1 + d / dist c (central G).val)

@[expose] public def total (c : ℂ) (n : ℕ) (d : ℝ) (I : Finset (↑components)) :=
  ∑ G ∈ I, charge c n d G

public lemma charge_nonneg (c : ℂ) (n : ℕ) (p : 0 ≤ d) (G : ↑components) :
    0 ≤ charge c n d G :=
  mul_nonneg (times_nonneg _ _) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))

public lemma total_nonneg (c : ℂ) (n : ℕ) (p : 0 ≤ d) (I : Finset (↑components)) :
    0 ≤ total c n d I := Finset.sum_nonneg (fun _ _ ↦ charge_nonneg c n p _)

public lemma charge_le (p : 0 ≤ d) (h : G ∈ I) : charge c n d G ≤ total c n d I :=
  Finset.single_le_sum (f:=charge c n d) (fun V _ ↦ charge_nonneg c n p V) h

public lemma log_lower (p : 0 ≤ t) : t/(1+t) ≤ Real.log (1+t) := by
  have h : 0 < 1+t := by positivity
  have y := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at y
  have k : t/(1+t) = 1-(1+t)⁻¹ := by field_simp; ring
  linarith only [y,k]

public lemma log_scale (p : 0 ≤ t) (a : 1 ≤ L) :
    Real.log (1+L*t) ≤ L*Real.log (1+t) := by
  have y := zero_le_one.trans a
  have z : 0 < 1+t := by positivity
  have k := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+L*t)/(1+t))
  rw [Real.log_div (by positivity) z.ne'] at k
  have u : (1+L*t)/(1+t)-1 = (L-1)*(t/(1+t)) := by field_simp; ring
  linarith only [k,u,mul_le_mul_of_nonneg_left (log_lower p) (sub_nonneg.mpr a)]

public lemma charge_scale (c : ℂ) (n : ℕ) (p : 0 ≤ d) (a : 1 ≤ L) (G : ↑components) :
    charge c n (L*d) G ≤ L * charge c n d G := by
  rw [charge,charge,mul_div_assoc,mul_left_comm L]
  exact mul_le_mul_of_nonneg_left (log_scale (by positivity) a) (times_nonneg _ _)

end Crowd

end
end MandelbrotArea.Periods.Surgery
