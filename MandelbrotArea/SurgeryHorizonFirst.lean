module

public import MandelbrotArea.SurgeryHorizonBudget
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
# The first center in a disk meeting an attracting component
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Horizon

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}


open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}
open Crowd
variable {H : ↑components} {D : ℝ}

public lemma bound (G : ↑components) (w : ‖z‖ < 1) (l : 1/32 ≤ ‖z‖)
    (p : 0 < R) (s : Schottky.clear (Dirichlet.g G z) R n)
    (u : c ∉ attracting) (q : dist c (Dirichlet.g G z) ≤ R/200000000) :
    (n+1:ℝ)*(1-‖z‖) ≤ 6002*(1+Real.log (n+1))*period G := by
  have h : (n+1:ℝ) ≤ period G * (times n G+1) := by
    unfold times
    exact_mod_cast Nat.lt_mul_div_succ n (period_pos G)
  have j := Real.log_nonneg (show (1:ℝ) ≤ n+1 by simp)
  have t : (times n G+1)*(1-‖z‖) ≤ 6002*(1+Real.log (n+1)) := by
    linarith only [budget G w l p s u q,j,l]
  rw [mul_comm _ (period G:ℝ)]
  apply (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr w.le)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _)

public lemma clear_before (h : dist (Dirichlet.g G z) c ≤ R)
    (k : ∀ V : ↑components, dist c (central V).val ≤ 200000001*R → n < period V) :
    Schottky.clear (Dirichlet.g G z) (200000000*R) n := by
  intro t ht i l e
  obtain ⟨V,rfl,a⟩ := LocalSize.hit e
  apply (k V _).not_ge ((Nat.le_of_dvd (Nat.succ_pos _) a).trans l)
  have j := mem_ball.mp ht
  linarith only [j,h,dist_triangle_right c (central V).val (Dirichlet.g G z),
    dist_comm c (Dirichlet.g G z)]

public theorem some_center (u : c ∉ attracting) (w : ‖z‖ < 1)
    (p : 0 < R) (h : dist (Dirichlet.g G z) c ≤ R) :
    ∃ n : ℕ, ∃ H : ↑components, period H = n ∧ dist c (central H).val ≤ 200000001*R := by
  by_contra! a
  have y (V : ↑components) := a (period V) V rfl
  have l := center_half u G h (by linarith only [p,y G])
  have t := sub_pos.mpr w
  have b : (0:ℝ) < period G := by exact_mod_cast period_pos G
  obtain ⟨n,e⟩ := (Barrier.log_limit (show 0 < 6002*(period G:ℝ)/(1-‖z‖) by positivity)
    one_pos (Real.exp 1)).exists
  have r := bound G w l (show (0:ℝ) < 200000000*R by positivity)
    (clear_before (n:=n) h (fun V v ↦ ((y V).not_ge v).elim)) u
    (by rw [dist_comm]; linarith only [h])
  rw [Real.log_exp,one_mul,div_mul_eq_mul_div,div_lt_iff₀ t] at e
  linarith only [r,e]

end Horizon

end
end MandelbrotArea.Periods.Surgery
