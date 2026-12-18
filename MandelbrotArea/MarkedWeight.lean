module

public import MandelbrotArea.MarkedApproach
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A packing weight from a finite approach to the pole
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


@[expose] public def Paid (f : ℂ → ℂ) (a : ℝ) :=
  ∃ t : ℝ, 1 ≤ t ∧ 40 ≤ ‖f (clock t)‖ ∧ 2*a*t^2 ≤ ‖f (clock t)‖

public lemma Mark.paid (d : Mark f c v ρ) (p : 0 < s) (q : s ≤ 1/2)
    (large : 320*s*(1-‖v‖)*‖deriv f v‖ ≤ ρ)
    (u : 0 ≤ a) (k : 64*a*‖deriv f v‖ ≤ ρ*(s*(1-‖v‖))) :
    Paid (turn f c v ρ) a := by
  let t := 1-s*(1-‖v‖)
  have e : 1-t = s*(1-‖v‖) := by unfold t; ring
  have y : 0 ≤ t := by unfold t; nlinarith [norm_nonneg v]
  have b : t < 1 := by linarith [mul_pos p (sub_pos.mpr d.lt)]
  obtain ⟨m,w⟩ := clock_inv y b
  have h := d.sheet.approach d.lt p.le q y b e
  rw [d.at_mark,dist_eq_norm] at h
  have r := norm_pos_iff.mpr (d.sep (show ‖(t:ℂ)‖ < 1 by
    rw [Complex.norm_real,Real.norm_of_nonneg y]; exact b))
  refine ⟨_,m,?_⟩
  rw [w,turn,norm_div,Complex.norm_real,Real.norm_of_nonneg d.pos.le,le_div_iff₀ r,
    le_div_iff₀ r]
  refine ⟨by linarith,?_⟩
  have z := sub_pos.mpr b
  rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rw [← e] at k
  have v₀ := mul_le_mul_of_nonneg_left (show (1+t)^2 ≤ 4 by nlinarith)
    (show 0 ≤ 2*a*‖f (v*t)-c‖ by positivity)
  rw [show 8*s*(1-‖v‖) = 8*(1-t) by rw [e]; ring] at h
  linarith only [v₀,mul_le_mul_of_nonneg_left h u,mul_le_mul_of_nonneg_right k z.le]

public lemma Paid.at_origin (b : Paid f a) (h : Sheet f) (l : ‖f 0‖ ≤ 2) :
    a ≤ ‖deriv f 0‖ := by
  obtain ⟨t,m,w,k⟩ := b
  have y := clock_bounds m
  have r : ‖(clock t:ℂ)‖ = clock t := by rw [Complex.norm_real,Real.norm_of_nonneg y.1]
  have q := growth h.ana h.inj (show ‖(clock t:ℂ)‖ < 1 by rw [r]; exact y.2)
  rw [r] at q
  have z : ‖f (clock t)-f 0‖ ≤ ‖deriv f 0‖ * t^2 := by
    rw [← clock_stretch m,stretch,div_pow,← mul_div_assoc]
    apply q.trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by nlinarith [y.1]) (norm_nonneg _)) (sq_nonneg _)
  have t₀ : 0 < t := by linarith
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos t₀)
  linarith [norm_sub_norm_le (f (clock t)) (f 0)]

end
end MandelbrotArea.Univalent
