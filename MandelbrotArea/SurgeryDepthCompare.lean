module

public import MandelbrotArea.SurgeryDepthHarnack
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
# Uniform logarithmic oscillation of complete-cycle spatial derivatives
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


public lemma price (b : 0 < τ) (v : τ ≤ 1)
    (e : -t ≤ 25*k*τ + 111 - 50*Real.log τ) :
    Real.log (10^6*((32/τ)^7)^6) - t ≤ 1500*(1-Real.log τ) + 25*k*τ := by
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_pow,Real.log_pow,Real.log_div (by norm_num) b.ne']
  norm_num
  linarith only [e,Real.log_nonpos b.le v,Real.log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num),
    Real.log_le_sub_one_of_pos (show (0:ℝ) < 32 by norm_num)]

public theorem compare (G : ↑components) (w : ‖z‖ < 1) (l : 1/2 ≤ ‖z‖)
    (p : 0 < R) (u : 0 ≤ s) (v : s ≤ 1/4) (b : 0 < k)
    (h : Schottky.clear (Dirichlet.g G z) R n) (a : (k+1)*period G ≤ n)
    (q : dist y (Dirichlet.g G z) ≤ s*safe R) :
    |level y (period G*k) - level (Dirichlet.g G z) (period G*k)| ≤
      8*s*(1500*(1-Real.log (1-‖z‖)) + 25*k*(1-‖z‖)) := by
  have t := sub_pos.mpr w
  have e := period_pos G
  let B := (32/(1-‖z‖))^7
  have y₀ : 1 ≤ B := one_le_pow₀ ((one_le_div t).mpr (by linarith only [l]))
  have j : period G - 1 + k*period G + 1 ≤ n := by rw [Nat.succ_mul] at a; omega
  have d : Schottky.clear (Dirichlet.g G z) R (period G - 1 + k*period G + 1) :=
    fun z ht i r ↦ h z ht i (r.trans_le j)
  obtain ⟨x,o⟩ := Horizon.anchor G w (by linarith only [l]) k
  rw [mul_comm (period G) k]
  apply (harnack (safe_pos p) u v (fun z _ ↦ dyn_analytic z (k*period G))
    (fun _ r ↦ dyn_before_return (fun i m ↦ d _ (safe_sub p r) i (by omega)))
    (fun _ r ↦ (Horizon.uniform o (Nat.mul_pos b e) y₀ p d r).trans_lt (Horizon.cap y₀)) q).trans
  exact mul_le_mul_of_nonneg_left (price t (sub_le_self 1 (norm_nonneg _))
    (Flow.reverse G w l k)) (by positivity)

end Depth

end
end MandelbrotArea.Periods.Surgery
