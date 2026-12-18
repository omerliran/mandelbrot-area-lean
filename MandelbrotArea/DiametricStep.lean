module

public import MandelbrotArea.DiametricRound
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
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
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The reciprocal difference in one inverse step
-/
open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section

namespace Diametric

open Real Doubling RealBounds Expansion
variable {x y t b a c d u v s r R L U A B : ℝ} {z w D : ℂ} {n q i j m : ℕ} {f g : ℂ → ℂ}

/-- The change of an inverse distance under a quadratic map. -/
public lemma endpoint (h : x ≠ 0) (l : a-x ≠ 0) (u : a+x ≠ 0) :
    ((a-x)⁻¹ + -(a+x)⁻¹)/(2*x) =
      (realMap c a-realMap c x)⁻¹ := by
  rw [show realMap c a-realMap c x = (a-x)*(a+x) by unfold realMap;ring]
  field_simp
  ring

public lemma band (j : Lifts c L U A B) (p : L < x) (l : x < U)
    (m : z ∈ round L U) (k : w ∈ round (L-x)⁻¹ (U-x)⁻¹) :
    (w + -(z+(x:ℂ))⁻¹)/↑(2*x) ∈
      round (A-realMap c x)⁻¹ (B-realMap c x)⁻¹ := by
  have r := shift m x
  have d := (sub_neg.mpr p).ne
  have b := (sub_pos.mpr l).ne'
  rcases j with ⟨a,rfl,rfl⟩|⟨a,rfl,rfl⟩
  · have g := a.trans_lt p
    have i := add_pos_of_nonneg_of_pos a g
    have y := add_pos (g.trans l) g
    have q := scale (add k (inversion r (mul_pos i y))) (show 0 < 2*x by positivity)
    rwa [endpoint (c:=c) g.ne' d i.ne',endpoint (c:=c) g.ne' b y.ne'] at q
  · have g := l.trans_le a
    have i := add_neg (p.trans g) g
    have y : U+x < 0 := by linarith
    have q := negative (add k (inversion r (mul_pos_of_neg_of_neg i y))) (show 2*x < 0 by linarith)
    rwa [endpoint (c:=c) g.ne d i.ne,endpoint (c:=c) g.ne b y.ne] at q

public lemma step (j : Lifts c L U A B) (p : L < x) (l : x < U)
    (m : z ∈ round L U) (q : quad (c:ℂ) z ≠ ↑(realMap c x))
    (k : (z-x)⁻¹ - D⁻¹ ∈ round (L-x)⁻¹ (U-x)⁻¹) :
    (quad (c:ℂ) z-(realMap c x:ℂ))⁻¹ - (2*(x:ℂ)*D)⁻¹ ∈
      round (A-realMap c x)⁻¹ (B-realMap c x)⁻¹ := by
  have s := band j p l m k
  have a : quad (c:ℂ) z-↑(realMap c x) = (z-x)*(z+x) := by
    rw [quad,realMap]
    push_cast
    ring
  have b := sub_ne_zero.mpr q
  rw [a] at b
  have u := left_ne_zero_of_mul b
  have v := right_ne_zero_of_mul b
  have h : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by rcases j with t|t <;> linarith [t.1])
  rw [a,show ((z-x)*(z+x))⁻¹-(2*↑x*D)⁻¹ =
    ((z-↑x)⁻¹-D⁻¹ + -(z+↑x)⁻¹)/↑(2*x) by
      push_cast
      simp only [mul_inv]
      generalize D⁻¹ = e
      field_simp
      ring]
  exact s

end Diametric

end
end MandelbrotArea.Periods.Renorm.Visits
