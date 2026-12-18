module

public import MandelbrotArea.SurgeryAngularRadial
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
# A missing direction or low angular mass supplies an actual parameter chart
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


public lemma threshold (j : 0 < N) (t : (64:ℝ)*N^3*ε ≤ 1) (p : 0 < ε) :
    N*ε ≤ (1/2:ℝ) := by
  have a : (1:ℝ) ≤ N := by exact_mod_cast j
  have b := pow_le_pow_right₀ a (show 1 ≤ (3:ℕ) by norm_num)
  rw [pow_one] at b
  linarith only [t,mul_le_mul_of_nonneg_right b p.le]

public lemma pays (j : i ≤ N) (t : (64:ℝ)*N^3*ε ≤ 1) (p : 0 < ε)
    (a : 0 ≤ M) (u : M ≤ 4*N*‖x‖) :
    4*i*ε*M^2 ≤ ‖x‖^2 := by
  have l : (i:ℝ) ≤ N := by exact_mod_cast j
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a u 2)
    (by positivity : (0:ℝ) ≤ 4*i*ε)).trans
  have h := mul_le_mul_of_nonneg_right l (show (0:ℝ) ≤ 64*N^2*ε by positivity)
  have k := mul_le_mul_of_nonneg_right (show (64:ℝ)*i*N^2*ε ≤ 1 by linarith only [h,t])
    (sq_nonneg ‖x‖)
  linarith only [k]

public theorem contact (s : c ∉ attracting) (a : 1 ≤ C) (m : Low c C n)
    (b : D ≤ R) (v : J ⊆ Circuit.near c n D) (y : J.Nonempty)
    (j : 0 < N) (t : (64:ℝ)*N^3*ε ≤ 1) (p : 0 < ε)
    (g : costSum c C n R D J ≤ ε * (Layer.mass n J)^2)
    (w : ‖x‖ = 1) (h : 32*N*cellMass c n D J N x ≤ Layer.mass n J) :
    ∃ H ∈ J, dist c (central H).val * jac H ≤ C / ε := by
  have e := threshold j t p
  have z : N * (costSum c C n R D J) ≤ (Layer.mass n J)^2 := by
    rw [← one_mul ((Layer.mass n J)^2)]
    apply (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg N)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [e]) (sq_nonneg _)
  obtain ⟨i,l,k,u⟩ := exists_mode s v w j (depth s b v y z) h
  have q : (i:ℝ)*ε ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast k : (i:ℝ) ≤ N) p.le).trans e
  exact mode_contact s a m b l p q v y g (pays k t p (Layer.mass_nonneg _ _) u)

end Angular

end
end MandelbrotArea.Periods.Surgery
