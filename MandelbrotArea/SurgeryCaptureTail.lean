module

public import MandelbrotArea.SurgeryCaptureCompare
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
# The late critical orbit recovers all complex powers of the multiplier
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Capture

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}


@[expose] public def derivative (c : ℂ) (i m : ℕ) :=
  mulAt c ((quad c)^[i] 0) m

public theorem phase (s : ReturnJet.Phase c p n)
    (h : ‖mulAt c p (n+1)‖^i ≤ 1/256) (k : ℕ) :
    ‖derivative c ((n+1)*i) ((n+1)*k) - mulAt c p (n+1)^k‖ ≤
      784*‖mulAt c p (n+1)‖^i := by
  obtain ⟨g,U,d⟩ := large s
  obtain ⟨z,_,b,t⟩ := d.coordinate (by linarith only [h] :
    2*‖mulAt c p (n+1)‖^i < 1)
  rw [derivative,← t]
  exact (d.compare k (show ‖z‖ ≤ 1/128 by linarith only [h,b])).trans (by linarith only [b])

public theorem tail (G : ↑components) (v : ‖z‖ < 1) (u : ‖z‖^i ≤ 1/256) (k : ℕ) :
    ‖derivative (Dirichlet.g G z) (period G*i) (period G*k) - z^k‖ ≤ 784*‖z‖^i := by
  have b := mem_ball_zero_iff.mpr v
  let a := central G
  obtain ⟨h,e⟩ := (inverseBranch a).multiplier b
  obtain ⟨p,r,d,t⟩ := ReturnJet.critical_phase h
  have j : ReturnJet.Phase ((inverseBranch a).g z) p (Periods.index a) :=
    ⟨NeutralCycle.layer_graph a b,r,d⟩
  have m : mulAt ((inverseBranch a).g z) p (Periods.index a+1) = z := by rw [t,mulAt,e]
  have y := phase j (i:=i) (by rwa [m]) k
  rw [m] at y
  have q : period G = Periods.index a + 1 := by
    dsimp [a]
    rw [Periods.index,central_spec,Nat.sub_add_cancel (period_pos G)]
  rw [q]
  exact y

public theorem contact (G : ↑components) (v : ‖z‖ < 1)
    (h : 8 ≤ i*(1-‖z‖)) (k : ℕ) :
    ‖derivative (Dirichlet.g G z) (period G*i) (period G*k) - z^k‖ ≤
      784*Real.exp (-(i*(1-‖z‖))) := by
  have u : ‖z‖^i ≤ Real.exp (-(i*(1-‖z‖))) := by
    rw [neg_mul_eq_neg_mul,show -(i:ℝ)*(1-‖z‖) = i*(‖z‖-1) by ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith only [Real.add_one_le_exp (‖z‖-1)]) i
  have p : 8*Real.log 2 ≤ i*(1-‖z‖) := by
    linarith only [h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have l := (Real.exp_le_exp.mpr (neg_le_neg p))
  rw [Real.exp_neg (8*Real.log 2),show 8*Real.log 2 = (8:ℕ)*Real.log 2 by norm_num,
    Real.exp_nat_mul,Real.exp_log (by norm_num)] at l
  exact (tail G v (i:=i) (u.trans (l.trans (by norm_num))) k).trans
    (mul_le_mul_of_nonneg_left u (by norm_num))

end Capture

end
end MandelbrotArea.Periods.Surgery
