module

public import MandelbrotArea.SurgeryEnergySaving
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
# A single nonzero angular moment can pay all costs on a thin annulus
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Energy

open Visits Layer
open scoped Classical ComplexConjugate
open Crowd

variable {H G : ↑components} {I J : Finset (↑components)} {D d α : ℝ}


public lemma mode (l : 0 < i) (p : 0 < ε) (q : (i:ℝ)*ε ≤ 1/2) (x M : ℝ)
    (w : 4*i*ε*M^2 ≤ x^2) :
    2*ε*M^2 ≤ (1-ε)^i / (i:ℝ) * x^2 := by
  have a : 1 ≤ (i:ℝ) := by exact_mod_cast l
  have j := one_pos.trans_le a
  have e : ε ≤ 1/2 := (le_mul_of_one_le_left p.le a).trans q
  have z : 1/2 ≤ (1-ε)^i := by
    have v := one_add_mul_le_pow (by linarith only [e] : -2 ≤ -ε) i
    rw [← sub_eq_add_neg] at v
    linarith only [q,v]
  rw [div_mul_eq_mul_div,le_div_iff₀ j]
  linarith only [w,mul_le_mul_of_nonneg_right z (sq_nonneg x)]

public theorem mode_contact (s : c ∉ attracting) (a : 1 ≤ C) (m : Low c C n)
    (b : D ≤ R) (l : 0 < i) (p : 0 < ε) (q : (i:ℝ)*ε ≤ 1/2)
    (v : J ⊆ Circuit.near c n D) (y : J.Nonempty)
    (g : costSum c C n R D J ≤ ε * (Layer.mass n J)^2)
    (w : 4*i*ε*(Layer.mass n J)^2 ≤ ‖moment J (times n) (coordinate c D) i‖^2) :
    ∃ H ∈ J, dist c (central H).val * jac H ≤ C / ε := by
  have e : ε ≤ 1/2 := (le_mul_of_one_le_left p.le (show 1 ≤ (i:ℝ) by exact_mod_cast l)).trans q
  apply saving_contact s a m b p e v y {i}
  rw [saving,Finset.sum_singleton]
  exact le_trans (by linarith only [g]) (mode l p q _ _ w)

public theorem mode_chart (s : c ∉ attracting) (a : 1 ≤ C) (m : Low c C n)
    (b : D ≤ R) (l : 0 < i) (p : 0 < ε) (q : (i:ℝ)*ε ≤ 1/2)
    (v : J ⊆ Circuit.near c n D) (y : J.Nonempty)
    (g : costSum c C n R D J ≤ ε * (Layer.mass n J)^2)
    (w : 4*i*ε*(Layer.mass n J)^2 ≤ ‖moment J (times n) (coordinate c D) i‖^2) :
    ∃ H ∈ J, Distortion.Chart c H (1/(4*(C/ε))) (16*π) := by
  obtain ⟨H,h,t⟩ := mode_contact s a m b l p q v y g w
  exact ⟨H,h,chart_at_center s (div_pos (one_pos.trans_le a) p) t⟩

end Energy

end
end MandelbrotArea.Periods.Surgery
