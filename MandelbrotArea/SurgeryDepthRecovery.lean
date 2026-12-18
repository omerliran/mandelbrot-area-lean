module

public import MandelbrotArea.SurgeryDepthRatio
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
# Recovering a multiplier from logarithmic derivative ratios
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Depth

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture


@[expose] public def level (x : ℂ) (m : ℕ) := Real.log ‖dyn x m‖

@[expose] public def read (G : ↑components) (k : ℕ) (x : ℂ) :=
  level x (period G*(5*k)) - level x (period G*(4*k))

public theorem recover (G : ↑components) (b : ‖z‖ < 1) (l : 1/32 ≤ ‖z‖)
    (v : 8 ≤ k*(1-‖z‖)) (u : dyn (Dirichlet.g G z) (period G*(4*k)) ≠ 0) :
    |read G k (Dirichlet.g G z) - k*Real.log ‖z‖| ≤ 7 := by
  have a := mem_ball_zero_iff.mpr b
  let y := central G
  obtain ⟨h,e⟩ := (inverseBranch y).multiplier a
  obtain ⟨p,r,d,t⟩ := ReturnJet.critical_phase h
  have j : ReturnJet.Phase ((inverseBranch y).g z) p (Periods.index y) :=
    ⟨NeutralCycle.layer_graph y a,r,d⟩
  have m : mulAt ((inverseBranch y).g z) p (Periods.index y+1) = z := by rw [t,mulAt,e]
  have f := phase j (k:=k) (by rwa [m]) (by rwa [m])
  rw [m] at f
  have q : period G = Periods.index y + 1 := by
    dsimp [y]
    rw [Periods.index,central_spec,Nat.sub_add_cancel (period_pos G)]
  have i : ‖dyn (Dirichlet.g G z) (period G*(4*k))‖*‖z‖^k ≤
      8*‖dyn (Dirichlet.g G z) (period G*(5*k))‖ ∧
      ‖dyn (Dirichlet.g G z) (period G*(5*k))‖ ≤
      8*(‖dyn (Dirichlet.g G z) (period G*(4*k))‖*‖z‖^k) := by
    rw [q]
    exact f
  have p := norm_pos_iff.mpr u
  have o : 0 < ‖z‖ := by linarith only [l]
  have s := mul_pos p (pow_pos o k)
  have g := pos_of_mul_pos_right (s.trans_le i.1) (by norm_num)
  have X := Real.log_le_log s i.1
  have Y := Real.log_le_log g i.2
  rw [Real.log_mul (by norm_num) s.ne',Real.log_mul p.ne' (by positivity),Real.log_pow] at Y
  rw [Real.log_mul p.ne' (by positivity),Real.log_pow,Real.log_mul (by norm_num) g.ne'] at X
  rw [read,level,level,abs_le]
  constructor <;> linarith only [X,Y,Real.log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)]

public lemma gap (v : ‖y‖ < 1) (l : 0 < ‖z‖) (e : 1-‖y‖ = (1-‖z‖)/2) :
    (1-‖z‖)/2 ≤ Real.log ‖y‖ - Real.log ‖z‖ := by
  have p : 0 < ‖y‖ := by linarith only [l,e]
  have t := Real.log_le_sub_one_of_pos (div_pos l p)
  rw [Real.log_div l.ne' p.ne'] at t
  apply le_of_mul_le_mul_right _ p
  have h := mul_le_mul_of_nonneg_right t p.le
  rw [sub_mul (‖z‖/‖y‖),div_mul_cancel₀ _ p.ne'] at h
  linarith only [h,e,mul_le_of_le_one_right (sub_nonneg.mpr v.le) v.le,
    congrArg (· * ‖y‖) e]

end Depth

end
end MandelbrotArea.Periods.Surgery
