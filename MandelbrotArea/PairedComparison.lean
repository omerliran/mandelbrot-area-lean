module

public import MandelbrotArea.PairedMagnitudes
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Comparing signed pairs through one lifting step
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Distances
variable {x y X Y r s R S m p u M P U A B : ℝ} {j n : ℕ}

variable {b d : ℝ}

public lemma both (h : 0 < u) (g : 0 < U)
    (a : 0 < x*X) (b : 0 < y*Y) (k : 0 ≤ K)
    (f : inc (4*|x*y| * u) x y ≤ K * inc (4*|X*Y| * U) X Y)
    (w : gap u (x^2+c) (y^2+c) ≤ K * gap U (X^2+t) (Y^2+t)) :
    gap (4*|x*y| * u) x y ≤ K * gap (4*|X*Y| * U) X Y ∧
    gap (4*|x*y| * u) x (-y) ≤ K * gap (4*|X*Y| * U) X (-Y) := by
  have j : 0 < x*y*(X*Y) := by simpa only [mul_mul_mul_comm x X y Y] using mul_pos a b
  have o := abs_pos.mpr (left_ne_zero_of_mul j.ne')
  have r := scaled (by unfold lo;positivity) (by unfold lo;positivity)
    (by unfold inc;positivity) k (pair_identity c x y u) (pair_identity t X Y U) f w
  rcases mul_pos_iff.mp j with m|m
  · rw [(low m.1.le).1,(low m.1.le).2,(low m.2.le).1,(low m.2.le).2]
    exact r
  rw [(high m.1.le).1,(high m.1.le).2,(high m.2.le).1,(high m.2.le).2]
  exact And.symm r

/-- Product of the absolute derivatives in two pullbacks. -/
@[expose] public def weight (q i j : ℕ) (c : ℝ) := |D q i c| * |D q j c|

@[expose] public def sep (q i j : ℕ) (c : ℝ) :=
  gap (weight q i j c) (mark q i c) (mark q j c)

@[expose] public def opp (q i j : ℕ) (c : ℝ) :=
  gap (weight q i j c) (mark q i c) (-mark q j c)

@[expose] public def radial (q i : ℕ) (c : ℝ) :=
  |D q i c| * mark q i c^2

@[expose] public def factor (q i : ℕ) (c : ℝ) :=
  |D q i c| * |mark q i c|

public lemma weight_step (q i j : ℕ) (t : ℝ) :
    weight q (i+1) (j+1) t =
      4 * |mark q (i+1) t * mark q (j+1) t| * weight q i j t := by
  simp only [weight,D,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

public lemma inc_eq (q i j : ℕ) (t : ℝ) :
    inc (weight q i j t) (mark q i t) (mark q j t) =
      4 * factor q i t * factor q j t := by
  unfold weight inc factor
  rw [abs_mul]; ring

public lemma sep_zero (q i : ℕ) (t : ℝ) :
    sep q i 0 t = radial q i t ∧ sep q 0 i t = radial q i t := by
  simp [sep,gap,weight,radial,D,mark]

public lemma opp_zero (q i : ℕ) (t : ℝ) :
    opp q i 0 t = radial q i t ∧ opp q 0 i t = radial q i t := by
  simp [opp,gap,weight,radial,D,mark]

public lemma deriv_cube (q i : ℕ) (t : ℝ) :
    |D q (i+1) t|^3 = 4 * radial q (i+1) t * |D q i t|^2 := by
  unfold radial
  rw [pow_succ (|D q (i+1) t|) 2,sq_abs,D]
  simp only [sq_abs]
  ring

public lemma factor_sq (q i : ℕ) (t : ℝ) :
    factor q i t^2 = radial q i t * |D q i t| := by
  unfold radial factor
  rw [mul_pow,sq_abs (mark _ _ _)]
  ring

end Distances

end
end MandelbrotArea.Rigidity.Segment
