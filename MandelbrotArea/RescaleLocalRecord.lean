module

public import MandelbrotArea.RescaleRecordBase
public import MandelbrotArea.RimReturnGapControl
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax

/-!
# A derivative record restricted to a neighborhood of the return
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Contraction.Carve
variable {η ι σ α β γ D H M : ℝ}

open Ramified.Landing.FullPull
open Gap
open MandelbrotArea.Univalent

/-- Only earlier returns in the indicated disk enter the comparison.
The index zero is included and supplies an absolute bound. -/
@[expose] public def NearbyLow (c : ℂ) (A : ℝ) (n : ℕ) :=
  ∀ i ≤ n, dist (critical i c) c ≤ 100*dist (critical n c) c →
    ‖dyn c n‖ ≤ A * ‖dyn c i‖

public lemma NearbyLow.bounded (h : NearbyLow c A n) : ‖dyn c n‖ ≤ A := by
  simpa [critical_eq,dyn,orbit] using h 0 (Nat.zero_le _) (by
    rw [critical_eq,iterate_zero_apply,dist_self]; positivity)

/-- The displacement in a prefix is at most twice the width on
the concentric half disk, also at the trivial prefix. -/
public lemma half_width (h : Pullback c y n R g) (o : g 0 = c)
    (l : i ≤ n) (b : 8*dist (critical j c) c < ‖deriv g 0‖) :
    dist (critical (i+j) c) (critical i c) ≤ 2 * (‖dyn c i‖ * ‖deriv g 0‖) := by
  obtain ⟨v,_,p,e⟩ := inner_cover h (x:=critical j c) (by rwa [o])
  have f := prefix_sheet h l
  have k := Univalent.growth f.ana f.inj (show ‖v‖ < 1 by linarith only [p])
  rw [origin_slope h o,← dist_eq_norm,comp_apply,comp_apply,e,o,
    critical_eq,← iterate_add_apply,← critical_eq,← critical_eq] at k
  apply k.trans
  have q : 1/2 ≤ 1 - ‖v‖ := by linarith only [p]
  rw [div_le_iff₀ (pow_pos (by linarith only [q]) 2)]
  have t := mul_nonneg (norm_nonneg (dyn c i)) (norm_nonneg (deriv g 0))
  linarith only [mul_le_mul_of_nonneg_left p t,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) q 2) t]

public lemma critical_width (h : Pullback c (critical n c) n R g) (o : g 0 = c)
    (l : 0 < n) : R ≤ 4*dist (critical n c) c := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  rw [square_distance,← chart_size h o]
  exact prefix_width h o (Nat.lt_succ_self n)

public lemma copy_location (h : Pullback c (critical n c) n R g) (o : g 0 = c)
    (l : i < n) (q : dist (critical i c) (critical n c) = R)
    (t : ‖dyn c i‖ ≤ 8 * ‖dyn c n‖)
    (b : 8*dist (critical j c) c < ‖deriv g 0‖) :
    dist (critical (i+j) c) c ≤ 100*dist (critical n c) c := by
  have u := critical_width h o (Nat.zero_lt_of_lt l)
  have x := half_width h o l.le b
  linarith only [x,u,q,chart_size h o,mul_le_mul_of_nonneg_right t (norm_nonneg (deriv g 0)),
    dist_triangle (critical (i+j) c) (critical i c) c,
    dist_triangle (critical i c) (critical n c) c,
    dist_nonneg (x:=critical n c) (y:=c)]

public lemma local_clear (h : Pullback c (critical n c) n R g) (o : g 0 = c)
    (p : 1 ≤ A) (v : NearbyLow c A n) (l : i+(j+1) ≤ n)
    (q : dist (critical i c) (critical n c) = R)
    (t : ‖dyn c i‖ ≤ 8*‖dyn c n‖) :
    ‖deriv g 0‖ ≤ 8192*A*‖critical j c‖^2 := by
  by_cases b : 8*dist (critical (j+1) c) c < ‖deriv g 0‖
  · have X := v _ l (copy_location h o (by omega) q t b)
    have e := Gap.copy h o (i:=i) (by omega) b
    have T := pos_of_mul_pos_left (h.pos.trans_eq (chart_size h o).symm) (norm_nonneg _)
    have a := zero_le_one.trans p
    have J : 1 ≤ 2048*A*‖dyn c (j+1)‖ := by
      apply le_of_mul_le_mul_right _ T
      linarith only [X,mul_le_mul_of_nonneg_left e a,
        mul_le_mul_of_nonneg_right t (mul_nonneg a (norm_nonneg (dyn c (j+1))))]
    have K := prefix_width h o (i:=j) (by omega)
    linarith only [mul_le_mul_of_nonneg_right J (norm_nonneg (deriv g 0)),
      mul_le_mul_of_nonneg_left K a]
  rw [square_distance] at b
  linarith only [le_of_not_gt b,mul_le_mul_of_nonneg_right p (sq_nonneg ‖critical j c‖),
    sq_nonneg ‖critical j c‖]

public lemma NearbyLow.block (v : NearbyLow c A n)
    (h : Pullback c (critical n c) n R g) (o : g 0 = c)
    (l : i < n) (q : dist (critical i c) (critical n c) = R) :
    ‖dyn c n‖ ≤ A * ‖dyn c i‖ := by
  apply v _ l.le
  linarith only [q,critical_width h o (Nat.zero_lt_of_lt l),
    dist_triangle (critical i c) (critical n c) c,
    dist_nonneg (x:=critical n c) (y:=c)]

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
