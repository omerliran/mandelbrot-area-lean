module

public import MandelbrotArea.SurgeryMarginTrack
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
# Linear depth transfer over a truncated parabolic profile
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Margin

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α β T u h₀ : ℝ}


namespace Track
variable (P₀ : Track H a z h₀ t)
include P₀

public lemma short (h : h₀ ≤ s) (l : s ≤ t) (k₀ : s ≤ 8*h₀) :
    Tangent.depth H (ray a z h₀) ≤ 20*Tangent.depth H (ray a z s) := by
  have p := P₀.pos.trans_le h
  have e := Margin.distance a P₀.unit h
  rw [dist_comm] at e
  have m : ball (ray a z s) (127*s/128) ⊆ H.val :=
    (ball_subset_ball (P₀.bound h l)).trans ball_infDist_compl_subset
  have r : dist (ray a z h₀) (ray a z s) < 127*s/128 := by linarith only [p,e,k₀]
  have w := (Tangent.disk m r).2
  have y := Tangent.depth_pos (inside (P₀.positive h l))
  have j := Tangent.depth_pos (inside (P₀.positive le_rfl P₀.order))
  have b : dist (ray a z h₀) (ray a z s) ≤ 7*s/8 := by linarith only [e,k₀]
  apply le_of_mul_le_mul_left _ p
  linarith only [w,mul_le_mul_of_nonneg_right b y.le,mul_le_mul_of_nonneg_right b j.le,
    mul_nonneg p.le y.le]

public lemma initial (p : 0 < u) (b : u ≤ 1) (l : h₀ ≤ t*u^3) (k₀ : t*u^3 ≤ 8*h₀) :
    h₀*Tangent.depth H (ray a z h₀) ≤ 20*value H a z t u := by
  have r := P₀.end_pos
  have q := mul_le_of_le_one_right r.le (pow_le_one₀ p.le b (n:=3))
  have h := P₀.short l q k₀
  have y := Tangent.depth_pos (inside (P₀.positive l q))
  have e : h₀ ≤ t*u^3*(1+4*u)^2 := l.trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith only [p])))
  rw [value,level]
  linarith only [mul_le_mul_of_nonneg_right e y.le,mul_le_mul_of_nonneg_left h P₀.pos.le]

public lemma chains (p : 0 < u) (b : u ≤ 1) (l : h₀ ≤ t*u^3)
    (k₀ : t*u^3 ≤ n*h₀) :
    h₀*Tangent.depth H (ray a z h₀) ≤ 20*value H a z t u := by
  have r := P₀.pos
  induction n generalizing u with
  | zero =>
    rw [Nat.cast_zero] at k₀
    linarith only [r,l,k₀]
  | succ n ih =>
    rw [Nat.cast_succ] at k₀
    rcases le_or_gt (t*u^3) (8*h₀) with k|k
    · exact P₀.initial p b l k
    have j : h₀ ≤ t*(u/2)^3 := by linarith only [k]
    have w := ih (half_pos p) (by linarith only [b]) j
      (by linarith only [k,k₀,r])
    exact w.trans (mul_le_mul_of_nonneg_left (P₀.half p b j) (by norm_num))

public theorem transfer :
    h₀*Tangent.depth H (ray a z h₀) ≤ 500*t*Tangent.depth H (ray a z t) := by
  obtain ⟨n,w⟩ := exists_nat_gt (t/h₀)
  have y := P₀.chains one_pos le_rfl (by simpa using P₀.order)
    (n:=n) (by simpa using ((div_lt_iff₀ P₀.pos).mp w).le)
  rw [value,level,one_pow,mul_one] at y
  linarith only [y]

end Track

end Margin

end
end MandelbrotArea.Periods.Surgery
