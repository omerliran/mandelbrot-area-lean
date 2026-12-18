module

public import MandelbrotArea.SurgeryShieldCompare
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
# An iterated logarithm bound on the center-free cutoff
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Shield

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture


public theorem arm (G : ↑components) (w : ‖z‖ < 1) (l : 1/2 ≤ ‖z‖)
    (p : 0 < R) (u : 0 ≤ s) (v : s ≤ 1/1000)
    (h : Schottky.clear (Dirichlet.g G z) R n) (a : (6*k+1)*period G ≤ n)
    (t : c ∉ attracting) (q : dist c (Dirichlet.g G z) ≤ s*safe R) :
    k*(1-‖z‖) ≤ 35+50*s*Real.log (1-Real.log (1-‖z‖)) := by
  rcases le_total 16 (k*(1-‖z‖)) with b|b
  · obtain ⟨y,y₀,m,e,d⟩ := Depth.move G t w
    have f₀ := d.trans q
    have y₁ : s*safe R < R := by
      unfold safe
      linarith only [p,mul_le_mul_of_nonneg_right v p.le]
    obtain ⟨j,f,E,H,D,Y⟩ := data G w l p h a (by linarith only [b])
    have r := read G w l (k:=k) (by linarith only [b]) (E.ends _ (mem_ball_self p))
    have i := read G m y₀ (k:=k) (by rw [e]; linarith only [b])
      (E.ends _ (mem_ball.mpr (f₀.trans_lt y₁)))
    have j := mul_le_mul_of_nonneg_left (Depth.gap m
      (by linarith only [l] : 0 < ‖z‖) e) (Nat.cast_nonneg (α:=ℝ) k)
    have V := Depth.harnack (safe_pos p) u (by linarith only [v] : s ≤ 1/4)
      (H.mono (safe_sub p)) (fun z k ↦ D z (safe_sub p k)) Y f₀
    exact compare l w r u v (by linarith only [(abs_le.mp r).2,(abs_le.mp i).1,j]) V
  have J := Real.log_nonneg (show 1 ≤ 1-Real.log (1-‖z‖) by
    linarith only [Real.log_nonpos (sub_nonneg.mpr w.le) (sub_le_self 1 (norm_nonneg z))])
  linarith only [b,mul_nonneg u J]

public lemma split (p : 0 < q) (a : q ≤ n) :
    ∃ k : ℕ, (6*k+1)*q ≤ n ∧ n+1 ≤ (6*k+7)*q := by
  let k := (n/q-1)/6
  have b : 0 < n/q := Nat.div_pos a p
  have y : 6*k ≤ n/q-1 := Nat.mul_div_le _ _
  have v : n/q-1 < 6*(k+1) := Nat.lt_mul_div_succ _ (by decide)
  refine ⟨k,(Nat.le_div_iff_mul_le p).mp (by omega),?_⟩
  exact (Nat.div_lt_iff_lt_mul p).mp (by omega)

public theorem weight (G : ↑components) (w : ‖z‖ < 1) (l : 1/2 ≤ ‖z‖)
    (p : 0 < R) (u : 0 ≤ s) (v : s ≤ 1/1000)
    (h : Schottky.clear (Dirichlet.g G z) R n)
    (t : c ∉ attracting) (q : dist c (Dirichlet.g G z) ≤ s*safe R) :
    (n+1:ℝ)*(1-‖z‖) ≤ (217+300*s*Real.log (1-Real.log (1-‖z‖)))*period G := by
  have J := Real.log_nonneg (show 1 ≤ 1-Real.log (1-‖z‖) by
    linarith only [Real.log_nonpos (sub_nonneg.mpr w.le) (sub_le_self 1 (norm_nonneg z))])
  rcases lt_or_ge n (period G) with a|a
  · apply (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ n+1)
      (sub_le_self 1 (norm_nonneg z))).trans
    exact (show n+1 ≤ (period G:ℝ) by exact_mod_cast a).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [mul_nonneg u J]))
  obtain ⟨k,b,r⟩ := split (period_pos G) a
  have x : n+1 ≤ (6*(k:ℝ)+7)*period G := by exact_mod_cast r
  have e := arm G w l p u v h b t q
  apply (mul_le_mul_of_nonneg_right x (sub_nonneg.mpr w.le)).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [l,e]) (Nat.cast_nonneg _)

end Shield

end
end MandelbrotArea.Periods.Surgery
