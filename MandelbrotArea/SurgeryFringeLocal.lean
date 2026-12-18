module

public import MandelbrotArea.SurgeryFringeAnnulus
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
# Localizing the chart without any boundary derivative estimate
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

@[expose] public def weighted (c z : ℂ) (G : ↑components) (x : ℂ) :=
  (Arc.extended G x-c) * ((↑(1-‖z‖:ℝ) : ℂ)^4/(x-z)^4)

public lemma weighted_norm (c : ℂ) (G : ↑components) (v : ‖z‖ < 1) (x : ℂ) :
    ‖weighted c z G x‖ = dist (Arc.extended G x) c * (1-‖z‖)^4 / ‖x-z‖^4 := by
  rw [weighted,norm_mul,norm_div,norm_pow,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr v.le),dist_eq_norm,mul_div_assoc]

public lemma weighted_analytic (c : ℂ) (h : Collar G r) (v : ‖z‖ < 1)
    (l : 1-(1-‖z‖)/2 ≤ ‖x‖) (u : ‖x‖ ≤ 1+r) :
    AnalyticAt ℂ (weighted c z G) x := by
  have p : x-z ≠ 0 := sub_ne_zero.mpr (fun t ↦ (show ‖z‖ < ‖x‖ by linarith only [l,v]).ne
    (congrArg norm t.symm))
  exact ((h.analytic _ (mem_closedBall_zero_iff.mpr u)).sub analyticAt_const).mul
    (analyticAt_const.fun_div ((analyticAt_id.sub analyticAt_const).fun_pow 4)
      (pow_ne_zero _ p))

public lemma inner (s : c ∉ attracting) (v : ‖z‖ < 1)
    (p : dist (Dirichlet.g G z) c ≤ D) (t : ‖x‖ = 1 - (1-‖z‖)/2) :
    ‖weighted c z G x‖ ≤ 1024 * D := by
  have q : 0 < ‖x-z‖ := by linarith only [t,v,norm_sub_norm_le x z]
  rw [weighted_norm c G v,div_le_iff₀ (by positivity)]
  exact circle_bound s G v t p

public lemma outer (s : ‖c‖ ≤ 2) (h : Collar G r) (v : ‖z‖ < 1)
    (t : ‖x‖ = 1+r) : ‖weighted c z G x‖ ≤ 8 := by
  have q : 1-‖z‖ ≤ ‖x-z‖ := by linarith only [t,h.pos,norm_sub_norm_le x z]
  have p := sub_pos.mpr v
  have b := p.trans_le q
  have k : dist (Arc.extended G x) c ≤ 8 := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [s,h.bound (mem_closedBall_zero_iff.mpr t.le)])
  rw [weighted_norm c G v,div_le_iff₀ (by positivity)]
  exact mul_le_mul k (pow_le_pow_left₀ p.le q 4) (by positivity) (by norm_num)

end Fringe

end
end MandelbrotArea.Periods.Surgery
