module

public import MandelbrotArea.SurgeryFlowPhysical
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
# A logarithmic lower bound for every complete-cycle derivative, independent of period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Flow

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}


public theorem Model.reverse (d : Model c p n U W φ ψ f w) (k : ℕ) :
    -Real.log ‖dyn c (k*(n+1))‖ ≤
      25*k*(1-‖mulAt c p (n+1)‖) + 111 - 50*Real.log (1-‖mulAt c p (n+1)‖) := by
  obtain ⟨g,a,m,l,q,y,e,v⟩ := d.lifted k
  have h := d.transfer a m l q e
  have j := sub_pos.mpr d.unit
  have t := Real.log_le_log (mul_pos (pow_pos j 2) e) h
  have r : 0 < ‖dyn c (k*(n+1))‖ := pos_of_mul_pos_right
    ((mul_pos (pow_pos j 2) e).trans_le h) (by norm_num)
  rw [Real.log_mul (by positivity) e.ne',Real.log_pow,Real.log_mul (by norm_num) r.ne'] at t
  norm_num at t
  have b : (1-‖mulAt c p (n+1)‖)/2 ≤ gap (w^2) 0 := by
    rw [gap,mobius_zero,room]
    have s := d.toModel.upper_w.trans (Fringe.defect d.w_lt).1
    rw [← norm_pow] at s
    exact s.trans (Fringe.defect d.a_lt).1
  have o := Real.log_le_log (half_pos j) b
  rw [Real.log_div j.ne' (by norm_num)] at o
  have z := Real.log_nonpos (valid d.a_lt y.disk).le
    (show gap (w^2) (g 0) ≤ 1 from sub_le_self _ (sq_nonneg _))
  linarith only [v,o,t,z,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 64)]

public theorem phase (a : ReturnJet.Phase c p n) (h : 1/2 ≤ ‖mulAt c p (n+1)‖) (k : ℕ) :
    -Real.log ‖dyn c (k*(n+1))‖ ≤
      25*k*(1-‖mulAt c p (n+1)‖) + 111 - 50*Real.log (1-‖mulAt c p (n+1)‖) := by
  obtain ⟨U,W,φ,ψ,f,w,d⟩ := model a h
  exact d.reverse k

public theorem reverse (G : ↑components) (v : ‖z‖ < 1) (l : 1/2 ≤ ‖z‖) (k : ℕ) :
    -Real.log ‖dyn (Dirichlet.g G z) (k*period G)‖ ≤
      25*k*(1-‖z‖) + 111 - 50*Real.log (1-‖z‖) := by
  have b := mem_ball_zero_iff.mpr v
  let a := central G
  obtain ⟨h,e⟩ := (inverseBranch a).multiplier b
  obtain ⟨p,r,d,t⟩ := ReturnJet.critical_phase h
  have j : ReturnJet.Phase ((inverseBranch a).g z) p (Periods.index a) :=
    ⟨NeutralCycle.layer_graph a b,r,d⟩
  have m : mulAt ((inverseBranch a).g z) p (Periods.index a+1) = z := by rw [t,mulAt,e]
  have u := phase j (by rwa [m]) k
  rw [m] at u
  have q : period G = Periods.index a + 1 := by
    dsimp [a]
    rw [Periods.index,central_spec,Nat.sub_add_cancel (period_pos G)]
  rw [q]
  exact u

end Flow

end
end MandelbrotArea.Periods.Surgery
