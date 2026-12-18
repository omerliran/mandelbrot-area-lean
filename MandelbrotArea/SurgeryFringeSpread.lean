module

public import MandelbrotArea.SurgeryFringeLocal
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
# Controlled extension for marks at inverse logarithmic multiplier depth
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Fringe

open Visits Crowd Approach NeutralCycle
open scoped Classical ComplexConjugate
variable {G H : ↑components} {D δ T Q : ℝ} {F : ℂ → ℂ}

public lemma power_bounds (p : 0 < δ) (v : δ ≤ 1) (t : n*δ ≤ 1/2) :
    (1:ℝ)/2 ≤ (1-δ/2)^n ∧ (1+δ)^n ≤ 2 := by
  have b : (1:ℝ)/2 ≤ (1-δ)^n := by
    have y := one_add_mul_le_pow (show -2 ≤ -δ by linarith only [v]) n
    rw [sub_eq_add_neg]
    linarith only [t,y]
  constructor
  · exact b.trans (pow_le_pow_left₀ (sub_nonneg.mpr v) (by linarith only [p]) n)
  have e := mul_le_mul_of_nonneg_right b (pow_nonneg (show 0 ≤ 1+δ by positivity) n)
  rw [← mul_pow] at e
  have a : (1-δ)*(1+δ) ≤ 1 := by linarith only [sq_nonneg δ]
  have k : ((1-δ)*(1+δ))^n ≤ 1 := pow_le_one₀ (mul_nonneg (sub_nonneg.mpr v) (by positivity)) a
  linarith only [e,k]

public lemma propagate (s : c ∉ attracting) (b : ‖c‖ ≤ 2) (h : Collar G r)
    (v : ‖z‖ < 1) (p : dist (Dirichlet.g G z) c ≤ D)
    (m : 8 ≤ 2048*D*(1+r)^n) (t : n*(1-‖z‖) ≤ 1/2)
    (a : 1 ≤ ‖x‖) (j : ‖x‖ ≤ 1+r) (u : ‖x‖ ≤ 1+(1-‖z‖)) :
    ‖weighted c z G x‖ ≤ 4096*D := by
  have d := dist_nonneg.trans p
  have e := h.pos
  have l : 0 < 1-(1-‖z‖)/2 := by linarith only [norm_nonneg z]
  obtain ⟨f,k⟩ := power_bounds (sub_pos.mpr v) (by linarith only [norm_nonneg z]) t
  have y := (pow_le_pow_left₀ (norm_nonneg _) u n).trans k
  apply le_trans _ (show 2048*D*‖x‖^n ≤ 4096*D by
    linarith only [mul_le_mul_of_nonneg_right y d])
  refine power l (by positivity) (fun _ g q ↦ weighted_analytic c h v g q)
    (fun _ w ↦ ?_) (fun _ w ↦ (outer b h v w).trans m)
    (by linarith only [a,v]) j
  exact (inner s v p w).trans (by linarith only [mul_le_mul_of_nonneg_right f d])

public theorem extension (s : c ∉ attracting) (b : ‖c‖ ≤ 2) (h : Collar G r)
    (v : ‖z‖ < 1) (p : dist (Dirichlet.g G z) c ≤ D)
    (m : 8 ≤ 2048*D*(1+r)^n) (t : n*(1-‖z‖) ≤ 1/2)
    (a : 1 ≤ ‖x‖) (j : ‖x‖ ≤ 1+r) (u : ‖x‖ ≤ 1+(1-‖z‖))
    (q : dist x z ≤ 3*(1-‖z‖)) :
    dist (Arc.extended G x) c ≤ 331776*D := by
  have d := dist_nonneg.trans p
  have e := sub_pos.mpr v
  have k : 0 < ‖x-z‖ := by linarith only [v,a,norm_sub_norm_le x z]
  have y := propagate s b h v p m t a j u
  rw [weighted_norm c G v,div_le_iff₀ (by positivity)] at y
  rw [dist_eq_norm] at q
  apply le_of_mul_le_mul_right _ (pow_pos e 4)
  exact y.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ k.le q 4)
    (by positivity : 0 ≤ 4096*D)).trans_eq (by ring))

end Fringe

end
end MandelbrotArea.Periods.Surgery
