module

public import MandelbrotArea.SurgeryDoubleAdvance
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
# An explicit scale for dyadic counts of turns
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Double

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture

open Shield

variable {T α : ℝ}


@[expose] public def scale (t : ℝ) := 10^50/t^8

public lemma scale_large (p : 0 < t) (h : t ≤ 1) : 10^50 ≤ scale t := by
  rw [scale,le_div_iff₀ (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ p.le h)

public lemma scale_small (p : 1/2 ≤ t) : scale t ≤ 10^53 := by
  have v : 0 < t := by linarith only [p]
  rw [scale,div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (by norm_num) p 8]

public lemma step (p : 0 < t) (h : t ≤ 1/2) :
    Step (scale t) (scale (2*t)) t := by
  have e : scale t = 256*scale (2*t) := by
    unfold scale
    field_simp
    ring
  have l := scale_large (show 0 < 2*t by positivity) (by linarith only [h])
  refine ⟨e,by linarith only [l],?_,p,h⟩
  rw [e,sq,mul_assoc]
  have v : 10^30*256 ≤ scale (2*t)*t := by
    rw [scale,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_pow]
    linarith only [pow_le_of_le_one p.le (show t ≤ 1 by linarith only [h])
      (by decide : (8:ℕ) ≠ 0),p]
  linarith only [mul_le_mul_of_nonneg_left v (show 0 ≤ scale (2*t) by linarith only [l])]

public lemma factor_bound (p : 0 < t) (h : t ≤ 1) : 4*Shield.factor t ≤ scale t := by
  rw [scale,Shield.factor,div_pow,← mul_div_assoc]
  have e : 10^50/t^7 ≤ 10^50/t^8 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_of_le_one p.le h (by decide))
  exact (div_le_div_of_nonneg_right (by norm_num) (by positivity : 0 ≤ t^7)).trans e

public lemma start_exp (p : 0 < t) (h : t ≤ 1) :
    3*Shield.factor t^2 ≤ Real.exp (scale t) := by
  have k := factor_bound p h
  have b := factor_large p h
  have v := Real.add_one_le_exp (scale t/2)
  have u := pow_le_pow_left₀ (by linarith only [b] : 0 ≤ 2*Shield.factor t)
    (show 2*Shield.factor t ≤ Real.exp (scale t/2) by linarith only [k,v]) 2
  rw [sq (Real.exp _),← Real.exp_add,add_halves] at u
  linarith only [u,sq_nonneg (Shield.factor t)]

end Double

end
end MandelbrotArea.Periods.Surgery
