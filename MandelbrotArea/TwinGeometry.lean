module

public import MandelbrotArea.TwinReturns
public import MandelbrotArea.OriginCoverage
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# What is uniform if the critical derivative has a lower bound?
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity

open Rigidity.Backward Rigidity.Moving

@[expose] public def cap (ε L η : ℝ) := (L/η) ^ ε⁻¹

public lemma Paired.growth (h : Paired c i ε L φ) (e : 0 < ε) (a : 0 < η)
    (b : η ≤ ‖dyn c (i+1)‖) : twinSize c i (φ 0) ≤ cap ε L η := by
  have p := one_pos.trans_le (twinSize_one c i (φ 0))
  have l : twinSize c i (φ 0) ^ ε ≤ L/η := by
    rw [le_div_iff₀' a]
    exact (mul_le_mul_of_nonneg_right b (Real.rpow_nonneg p.le _)).trans h.bound
  have t := Real.rpow_le_rpow (Real.rpow_nonneg p.le _) l (inv_nonneg.mpr e.le)
  rwa [Real.rpow_rpow_inv p.le e.ne'] at t

public lemma size_parts (p : 0 < ‖critical i c‖) (b : twinSize c i y ≤ B) :
    1 ≤ B ∧ ‖mulAt c y (i+1)‖^2 ≤ B ∧ ‖y‖^2 ≤ B * ‖critical i c‖^2 ∧
    2 * ‖y‖ * ‖mulAt c y (i+1)‖ ≤ B * ‖critical i c‖ := by
  have a := (twinSize_one _ _ _).trans b
  unfold twinSize at b
  have t := mul_le_mul_of_nonneg_right b (sq_nonneg ‖critical i c‖)
  rw [add_mul,div_mul_cancel₀ _ (sq_pos_of_pos p).ne'] at t
  refine ⟨a,by linarith [show 0 ≤ ‖y‖^2 / ‖critical i c‖^2 by positivity],?_,?_⟩
  · exact (le_add_of_nonneg_left (by positivity)).trans t
  apply le_of_mul_le_mul_right _ p
  linarith only [t,sq_nonneg (‖y‖-‖mulAt c y (i+1)‖ * ‖critical i c‖),
    sq_nonneg ‖critical i c‖]

public lemma Paired.controls (h : Paired c i ε L φ) (b : twinSize c i (φ 0) ≤ B) :
    ∃ r ψ, CentralInverse c i r ψ ∧ c ≠ ψ 0 ∧ quad c (φ 0) = ψ 0 ∧
      4 * phaseValue c i (ψ 0) ≤ B ∧
      8*‖c-ψ 0‖*‖derivative c (ψ 0) i‖ ≤ 32*B*r := by
  obtain ⟨r,ψ,_,d,m⟩ := h.link
  have p : 0 < ‖critical i c‖ := by have := h.inv.pos; unfold spanRadius at this; linarith
  obtain ⟨a,t,_,l⟩ := size_parts p b
  obtain ⟨x,y⟩ := square_phase i m
  refine ⟨r,ψ,d.inv,d.off,m,y.symm.trans_le t,?_⟩
  have v : ‖mulAt c (φ 0) (i+1)‖ = 2 * ‖φ 0‖ * ‖derivative c (ψ 0) i‖ := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [y,phaseValue,← x,derivative,gain_state]
    ring
  rw [v] at l
  rw [← x]
  linarith only [l,mul_le_mul_of_nonneg_left d.depth (by linarith : 0 ≤ B)]

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
