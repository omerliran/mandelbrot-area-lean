module

public import MandelbrotArea.SurgeryCircuitLift
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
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
# Uniform comparison throughout each multiplier disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Circuit

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

public theorem phase (h : ReturnJet.Phase c p n) (m : ℕ) :
    (1-‖mulAt c p (n+1)‖)^2 * ‖dyn c m‖ ≤ 16*‖dyn c (m%(n+1))‖ := by
  have t := ReturnJet.near_one ‖mulAt c p (n+1)‖
  have j := (((tendsto_const_nhds (x:=(1:ℝ)) (f:=𝓝[>] (1:ℝ))).sub t).pow 2).mul_const
    ‖dyn c m‖
  apply le_of_tendsto j
  filter_upwards [self_mem_nhdsWithin,t.eventually (gt_mem_nhds h.multiplier_lt)] with k hk small
  obtain ⟨U,W,φ,ψ,w,y,b⟩ := h.almost hk small
  have v := comparison y (m/(n+1)) (Nat.le_of_lt_succ (Nat.mod_lt m (Nat.succ_pos _))) small b
  rwa [mul_comm (m/(n+1)),Nat.mod_add_div] at v

public theorem inside (a : ↑centers) (v : z ∈ Renorm.disk) (m : ℕ) :
    (1-‖z‖)^2 * ‖dyn ((inverseBranch a).g z) m‖ ≤
      16*‖dyn ((inverseBranch a).g z) (m%(index a + 1))‖ := by
  obtain ⟨h,e⟩ := (inverseBranch a).multiplier v
  obtain ⟨p,b,d,t⟩ := ReturnJet.critical_phase h
  have s := phase ⟨NeutralCycle.layer_graph a v,b,d⟩ m
  rwa [t,mulAt,e] at s

end Circuit

end
end MandelbrotArea.Periods.Surgery
