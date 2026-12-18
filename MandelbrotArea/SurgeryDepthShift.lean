module

public import MandelbrotArea.SurgeryDepthCompare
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
# A forced multiplier change under a nearby nonattracting parameter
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


public lemma move (G : ↑components) (u : c ∉ attracting) (w : ‖z‖ < 1) :
    ∃ y : ℂ, 1/2 ≤ ‖y‖ ∧ ‖y‖ < 1 ∧ 1-‖y‖ = (1-‖z‖)/2 ∧
      dist (Dirichlet.g G y) (Dirichlet.g G z) ≤ dist c (Dirichlet.g G z) := by
  obtain ⟨y,m,h⟩ := Flow.boundary (Approach.univalent G).ana (Approach.univalent G).inj
    (Approach.omission u G) (show ‖z‖ ≤ 1-(1-‖z‖)/2 by linarith only [w])
    (by linarith only [w])
  exact ⟨y,by linarith only [m,norm_nonneg z],by linarith only [m,w],
    by linarith only [m],h⟩

public lemma shift (G : ↑components) (w : ‖z‖ < 1) (l : 1/2 ≤ ‖z‖)
    (v : ‖y‖ < 1) (e : 1-‖y‖ = (1-‖z‖)/2) (b : 16 ≤ k*(1-‖z‖))
    (h : dyn (Dirichlet.g G z) (period G*(4*k)) ≠ 0)
    (p : dyn (Dirichlet.g G y) (period G*(4*k)) ≠ 0) :
    k*(1-‖z‖)/2 ≤ 14 + read G k (Dirichlet.g G y) - read G k (Dirichlet.g G z) := by
  have g := mul_le_mul_of_nonneg_left (gap v (by linarith only [l] : 0 < ‖z‖) e)
    (Nat.cast_nonneg (α:=ℝ) k)
  have j := recover G w (by linarith only [l]) (by linarith only [b]) h
  have t := recover G v (by linarith only [l,e]) (by rw [e]; linarith only [b]) p
  linarith only [g,(abs_le.mp j).2,(abs_le.mp t).1]

public theorem arm (G : ↑components) (w : ‖z‖ < 1) (l : 1/2 ≤ ‖z‖)
    (p : 0 < R) (u : 0 ≤ s) (v : s ≤ 1/10000)
    (h : Schottky.clear (Dirichlet.g G z) R n) (a : (5*k+1)*period G ≤ n)
    (t : c ∉ attracting) (q : dist c (Dirichlet.g G z) ≤ s*safe R) :
    k*(1-‖z‖) ≤ 64 + 100000*s*(1-Real.log (1-‖z‖)) := by
  have l₀ := Real.log_nonpos (sub_nonneg.mpr w.le) (sub_le_self 1 (norm_nonneg z))
  have j : 0 ≤ 100000*s*(1-Real.log (1-‖z‖)) :=
    mul_nonneg (by positivity) (by linarith only [l₀])
  rcases le_total 16 (k*(1-‖z‖)) with b|b
  · have y₀ : 0 < k := by
      by_contra! r
      rw [Nat.eq_zero_of_le_zero r,Nat.cast_zero,zero_mul] at b
      norm_num at b
    obtain ⟨y,_,m,e,d⟩ := move G t w
    have f := d.trans q
    have y₁ : s*safe R < R := by
      unfold safe
      linarith only [p,mul_le_mul_of_nonneg_right v p.le]
    have i : (4*k+1)*period G ≤ n :=
      (Nat.mul_le_mul_right _ (show 4*k+1 ≤ 5*k+1 by omega)).trans a
    have k₀ : period G*(4*k) ≤ n := by
      rw [Nat.succ_mul] at i
      rw [mul_comm]
      omega
    have e₀ := shift G w l m e b
      (dyn_before_return (fun j r ↦ h _ (mem_ball_self p) j (r.trans_le k₀)))
      (dyn_before_return (fun j r ↦ h _ (mem_ball.mpr (f.trans_lt y₁)) j (r.trans_le k₀)))
    have r : s ≤ 1/4 := by linarith only [v]
    have y₂ := (abs_le.mp (compare G w l p u r (by positivity) h i f)).1
    have y₃ := (abs_le.mp (compare G w l p u r (by positivity) h a f)).2
    push_cast at y₂ y₃
    unfold read at e₀
    linarith only [e₀,y₂,y₃,mul_le_mul_of_nonneg_right v
      (show 0 ≤ (k:ℝ)*(1-‖z‖) by linarith only [b]),j]
  linarith only [b,j]

end Depth

end
end MandelbrotArea.Periods.Surgery
