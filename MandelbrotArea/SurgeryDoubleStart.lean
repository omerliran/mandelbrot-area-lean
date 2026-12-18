module

public import MandelbrotArea.SurgeryDoubleScale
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
# Initial clearance and separation at one turn
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Double

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture

open Shield

variable {T α : ℝ}


public theorem initial (d : ReturnJet.Phase c p n) (h : 1/2 ≤ ‖mulAt c p (n+1)‖) :
    ∃ y w, Grid c p (n+1) (scale (1-‖mulAt c p (n+1)‖)) y w := by
  let t := 1-‖mulAt c p (n+1)‖
  let B := Shield.factor t
  have p₀ : 0 < t := sub_pos.mpr d.multiplier_lt
  have u : t ≤ 1 := sub_le_self _ (norm_nonneg _)
  obtain ⟨g,U,b⟩ := large d
  obtain ⟨y,i,l,o,m,N⟩ := Shield.nearest c p (n+1)
  obtain ⟨w,j,v,e,A,H⟩ := Shield.pair d h m
  have r : 0 < dist y p := by linarith only [avoidance b h o,b.pos]
  have k : 1 ≤ B := factor_large p₀ u
  have G : 3*B^2 ≤ Real.exp (scale t) := start_exp p₀ u
  have q := zero_le_one.trans k
  have a := le_self_pow₀ k (by decide : (2:ℕ) ≠ 0)
  refine ⟨y,w,⟨i,l,o⟩,⟨j,v,e⟩,?_,r,?_,?_,?_⟩
  · rintro z ⟨i,t,j⟩
    exact N z i t j
  · intro z i l
    have L : B ≤ scale t := by linarith only [q,factor_bound p₀ u]
    exact m.trans ((puncture b h l).trans (mul_le_mul_of_nonneg_right
      (a.trans (pow_le_pow_left₀ q L 2)) dist_nonneg))
  · exact m.trans (A.trans (mul_le_mul_of_nonneg_right
      (by linarith only [G,a,q] : 2*B ≤ Real.exp (scale t)) dist_nonneg))
  have J := mul_le_mul_of_nonneg_left (puncture b h o) (by positivity : 0 ≤ 3*B)
  exact H.trans (J.trans (by
    linarith only [mul_le_mul_of_nonneg_right G r.le]))

public theorem dyadic (d : ReturnJet.Phase c p n) (h : 1/2 ≤ ‖mulAt c p (n+1)‖)
    (j : ℕ) (t : 2^j*(1-‖mulAt c p (n+1)‖) ≤ 1) :
    ∃ y w, Grid c p ((n+1)*2^j) (scale (2^j*(1-‖mulAt c p (n+1)‖))) y w := by
  induction j with
  | zero => simpa only [pow_zero,one_mul,mul_one] using initial d h
  | succ j ih =>
    let α := 2^j*(1-‖mulAt c p (n+1)‖)
    rw [pow_succ',mul_assoc] at t
    have p₀ : 0 < α := mul_pos (by positivity) (sub_pos.mpr d.multiplier_lt)
    have l : α ≤ 1/2 := by linarith only [t]
    obtain ⟨y,w,g⟩ := ih (by linarith only [l])
    have J : 0 < (n+1)*2^j := by positivity
    have V : 1-α ≤ ‖mulAt c p ((n+1)*2^j)‖ ∧
        ‖mulAt c p ((n+1)*2^j)‖ ≤ 1-α/2 := by
      rw [Capture.weight d,norm_pow]
      have b := bounds (by linarith only [h] : 0 < ‖mulAt c p (n+1)‖)
        d.multiplier_lt.le (k:=2^j) (by push_cast; exact l)
      push_cast at b
      exact b
    have H := advance (step p₀ l) g J (fixed d _) V.1 V.2
    rw [pow_succ',pow_succ',mul_assoc (2:ℝ),← mul_assoc (n+1),mul_comm (n+1) 2,mul_assoc]
    exact H

end Double

end
end MandelbrotArea.Periods.Surgery
