module

public import MandelbrotArea.SurgeryMarginShift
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
# Variation of the multiplier along the protected subsegment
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


@[expose] public def level (H : ↑components) (a z : ℂ) (t u : ℝ) :=
  Tangent.depth H (ray a z (t*u^3))

@[expose] public def value (H : ↑components) (a z : ℂ) (t u : ℝ) :=
  t*u^3*(1+4*u)^2 * level H a z t u

namespace Track
variable (P₀ : Track H a z h₀ t)
include P₀

public lemma end_pos : 0 < t := P₀.pos.trans_le P₀.order

public lemma bound (h : h₀ ≤ s) (l : s ≤ t) :
    127*s/128 ≤ radius H (ray a z s) := by
  have p := P₀.end_pos
  refine le_trans ?_ (P₀.open_disk s ⟨h,l⟩)
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right l (P₀.pos.le.trans h)]

public lemma positive (h : h₀ ≤ s) (l : s ≤ t) :
    0 < radius H (ray a z s) :=
  lt_of_lt_of_le (by linarith only [h,P₀.pos]) (P₀.bound h l)

public lemma retained (p : 0 < u) (b : u ≤ 1) (k₀ : h₀ ≤ t*u^3) :
    ball (ray a z (t*u^2)) ((t*u^2)*(1-u^2/128)) ⊆ H.val := by
  have r := P₀.end_pos
  have h := k₀.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one p.le b (show 2 ≤ (3:ℕ) by norm_num)) r.le)
  have j := mul_le_of_le_one_right r.le (pow_le_one₀ p.le b (n:=2))
  have l := P₀.open_disk _ ⟨h,j⟩
  rw [show t*u^2*(1-u^2/128) = t*u^2 - (t*u^2)^2/(128*t) by field_simp]
  exact (ball_subset_ball l).trans ball_infDist_compl_subset

public lemma shift (p : 0 < u) (b : u ≤ 1) (k₀ : h₀ ≤ t*u^3) :
    (2-u-u^2/128)*(1/8-u/128) * level H a z t (u/2) ≤
      (2-u/8-u^2/128)*(1-u/128) * level H a z t u := by
  let w := t*u^2
  have r := P₀.end_pos
  have l : 0 < w := by unfold w; positivity
  have k := pow_le_of_le_one p.le b (by norm_num : 2 ≠ (0:ℕ))
  have a₀ : 0 < w*(1-u^2/128) := mul_pos l (by linarith only [k,b])
  have f : 0 ≤ w*(1-u) := mul_nonneg l.le (sub_nonneg.mpr b)
  have y : w*(1-u) ≤ w*(1-u/8) := mul_le_mul_of_nonneg_left (by linarith only [p]) l.le
  have e : w*(1-u/8) < w*(1-u^2/128) :=
    mul_lt_mul_of_pos_left (by linarith only [k,p]) l
  have q := weighted P₀.unit (P₀.retained p b k₀) a₀ f y e
  change (_ + _)*(_ - _)*Tangent.depth H (ray a z (w-w*(1-u/8))) ≤
    (_ - _)*(_ + _)*Tangent.depth H (ray a z (w-w*(1-u))) at q
  rw [show w-w*(1-u/8) = t*(u/2)^3 by unfold w; ring,
    show w-w*(1-u) = t*u^3 by unfold w; ring] at q
  unfold level
  apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos l) p)
  unfold w at *
  linarith only [q]


public lemma half (p : 0 < u) (b : u ≤ 1) (k₀ : h₀ ≤ t*(u/2)^3) :
    value H a z t (u/2) ≤ value H a z t u := by
  have r := P₀.end_pos
  have l : t*(u/2)^3 ≤ t*u^3 := by linarith only [show 0 < t*u^3 by positivity]
  have q := mul_le_of_le_one_right r.le (pow_le_one₀ p.le b (n:=3))
  have h := Tangent.depth_pos (inside (P₀.positive k₀ (l.trans q)))
  have k := Parabola.telescope p.le b h.le (P₀.shift p b (k₀.trans l))
  unfold value level
  unfold level at k
  linarith only [mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ t*u^3)]

end Track

end Margin

end
end MandelbrotArea.Periods.Surgery
