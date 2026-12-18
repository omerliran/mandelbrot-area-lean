module

public import MandelbrotArea.LogPivot
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible

/-!
Rotate the first marked point around its pivot as the parameter moves.
A full turn cannot be discarded when fixing the endpoints.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a c x t : ℂ} {r d : ℝ} {n i m : ℕ} {g : ℂ → ℂ}
variable {f H Y : ℂ → ℂ} {j : ℕ}

open Complex (exp)

@[expose] public def spiral (g Y H : ℂ → ℂ) (t w : ℂ) :=
  Y t + (g t - Y t) * exp (w * H t)

namespace Pivot
variable (p : Pivot a r n g Y H)
include p

public lemma trace (ht : t ∈ ball a r) : (g t - Y t) * exp (H t) = t - Y t := by
  rw [p.equation _ ht,mul_div_cancel₀ _ (p.left ht)]

public lemma log_pair : ∃ f, AnalyticOnNhd ℂ f (ball a r) ∧
    (∀ z ∈ ball a r, exp (f z) = g z - Y z) ∧
    (∀ z ∈ ball a r, exp (f z + H z) = z - Y z) := by
  obtain ⟨f,h,_,u⟩ := (p.pull.ana.fun_sub p.analytic).exists_log (fun _ ↦ p.left)
  refine ⟨f,h,fun z hz ↦ (u _ hz).symm,fun z hz ↦ ?_⟩
  rw [Complex.exp_add,← u z hz,p.trace hz]

public lemma first_bound (ht : t ∈ ball a r) : ‖g t - Y t‖ ≤ 6 :=
  (norm_sub_le _ _).trans (by
    have k : ‖g t‖ ≤ 3 := p.control (Nat.zero_le _) ht
    linarith [p.size ht])

public lemma second_bound (ht : t ∈ ball a r) : ‖t - Y t‖ ≤ 6 :=
  (norm_sub_le _ _).trans (by linarith [p.size ht,p.param ht])

public lemma spiral_bound {w : ℂ} (ht : t ∈ ball a (safe r)) (e : ‖w‖ < 2) :
    ‖spiral g Y H t w‖ ≤ 8 := by
  obtain ⟨f,h,u,v⟩ := p.log_pair
  have k := exp_bound h p.pos p.ana p.zero (fun z hz ↦ by rw [u _ hz]; exact p.first_bound hz)
    (fun z hz ↦ by rw [v _ hz]; exact p.second_bound hz)
    (by rw [u a (mem_ball_self p.pos)]; linarith [p.dist_base]) ht e
  have b := safe_sub p.pos ht
  rw [Complex.exp_add,u t b] at k
  exact (norm_add_le _ _).trans (by linarith [p.size b])

public lemma spiral_apart {w : ℂ} (ht : t ∈ ball a (safe r)) (e : ‖w‖ < 2)
    (l : 0 < i) (d : i ≤ n) : spiral g Y H t w ≠ point g i t := by
  have b := safe_sub p.pos ht
  have x := mem_ball_self (x := a) p.pos
  rcases p.dichotomy d with k|k
  · rw [← k b, spiral]
    exact fun z ↦ (mul_ne_zero (p.left b) (Complex.exp_ne_zero _)) (add_eq_left.mp z)
  let G := fun z ↦ (g z - Y z)/(point g i z - Y z)
  have A : AnalyticOnNhd ℂ G (ball a r) := fun z hz ↦
    ((p.pull.ana _ hz).sub (p.analytic _ hz)).div
      (((marks p.pull d).ana _ hz).sub (p.analytic _ hz)) (k _ hz)
  obtain ⟨f,h,_,u⟩ := A.exists_log (fun _ hz ↦ div_ne_zero (p.left hz) (k _ hz))
  have v (z) (hz : z ∈ ball a r) (j : ℂ) :
      exp (f z+j) = (g z-Y z)*exp j / (point g i z-Y z) := by
    rw [Complex.exp_add,← u z hz,div_mul_eq_mul_div]
  have m := avoid_exp h p.pos p.ana p.zero (fun z hz t ↦ by
    rw [← u _ hz] at t
    exact marks_apart p.free p.pull l d _ hz (sub_left_inj.mp
      ((div_eq_one_iff_eq (k _ hz)).mp t))) (fun z hz t ↦ by
    rw [v _ hz,p.trace hz] at t
    exact other p.free p.pull l d _ hz (sub_left_inj.mp
      ((div_eq_one_iff_eq (k _ hz)).mp t)).symm) (by
    rw [Complex.exp_neg,← u a x]
    unfold G
    rw [inv_div,div_sub_one (p.left x),sub_sub_sub_cancel_right,norm_div,
      le_div_iff₀ (norm_pos_iff.mpr (p.left x)),one_mul,p.base,norm_sub_rev (point g i a)]
    exact p.closest _ l d) ht e
  rw [v _ b,Ne,div_eq_one_iff_eq (k _ b)] at m
  intro z
  exact m (eq_sub_of_add_eq' z)

end Pivot

end
end MandelbrotArea.Rigidity
