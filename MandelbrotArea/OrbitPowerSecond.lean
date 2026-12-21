module

public import MandelbrotArea.OrbitPowerNeighbor
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The shorter prefix and the complementary radius
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Visits.OrbitPower
noncomputable section

variable {c : ℂ} {i j k n m h : ℕ} {a b t x y r R X Y A B : ℝ}

open LocalCubic LocalCubic.Rate Ramified.Landing.FullPull
variable {θ D E : ℝ}

namespace Miss
variable (L : Miss c m n R θ)
include L

public lemma short_bound (v : Visits.Near c n n k) (w : i < n-k)
    (e : 16*dist (critical i c) (critical n c) ≤ LocalCubic.share m (n-k)^exponent*R) :
    LocalCubic.share m (n-k)^exponent ≤ 256*speed c θ i := by
  by_contra! f
  have l := L.length v
  have a := L.start.trans_le l
  have g := share_pos L.start a
  have b := share_one L.start l
  have d := Real.rpow_le_one g.le b exponent_pos.le
  have p := zero (k:=i) (c:=c) (θ:=θ) (by linarith only [f,d])
  have F : dist (critical i c) c ≤ 3*R := by
    linarith only [L.twice,e,dist_triangle (critical i c) (critical n c) c,
      mul_le_mul_of_nonneg_right d L.pos.le,L.pos]
  have T := L.avoid.time p (by linarith only [F,L.pos]) (by linarith only [f,d])
  have z := share_anti m p w.le
  have S : LocalCubic.share m n ≤ LocalCubic.share m (n-k)/2 := by
    have y := mul_le_mul_of_nonneg_left (L.half v) g.le
    rw [share_mul _ _ a] at y
    linarith only [y]
  have J : LocalCubic.share m (n-k)^exponent ≤ LocalCubic.share m (n-k) :=
    (power_share L.start l).trans (by nlinarith only [g,b])
  have Q : Close c m i R θ := by
    unfold Close
    linarith only [L.distance,e,dist_triangle (critical i c) (critical n c) c,
      mul_le_mul_of_nonneg_right S L.pos.le,mul_le_mul_of_nonneg_right J L.pos.le,
      mul_le_mul_of_nonneg_right z L.pos.le,mul_le_mul_of_nonneg_right f.le L.pos.le,
      mul_le_mul_of_nonneg_left F ((L.safe.weaken (by omega : i ≤ n)).speed_pos.le),
      mul_pos g L.pos]
  exact f.not_ge ((Real.rpow_le_rpow g.le z exponent_pos.le).trans (L.before i (by omega) T Q))

/-- Use the complementary time share for the second inverse.
A distant second neighbor satisfies the inequality directly. -/
public lemma second (v : Visits.Near c n n k) (w : i < n-k) :
    let r := dist (critical k c) (critical n c)
    let d := dist (critical i c) (critical n c)
    let b := LocalCubic.share (n-k) n
    (1-b)*r < (1+(1-b))^2*(d+(1-b)*r)*b^exponent := by
  intro r d b
  have p : 0 < r := L.distinct v
  have o : i < n := by omega
  have a := L.start.trans_le (L.length v)
  have u : 0 < b := share_pos a L.time
  have y : b ≤ 1/2 := L.half v
  have t : 0 < 1-b := by linarith only [y]
  have c₀ : 0 < d := p.trans_le (v.2 i o)
  have q := Real.rpow_pos_of_pos u exponent
  rcases le_or_gt (16*d) (LocalCubic.share m (n-k)^exponent*R) with e|e
  · have j := Rate.segment_bound L.safe o p (fun x h ↦ v.2 x (by omega)) t
      (by linarith only [u])
    have Y := power_compare a L.time (L.short_bound v w e) L.bad
    have D : 0 < speed c θ i := (L.safe.weaken o.le).speed_pos
    apply lt_of_mul_lt_mul_right _ D.le
    have V : 0 < (1+(1-b))^2*(d+(1-b)*r) := by positivity
    exact (j.trans_lt (mul_lt_mul_of_pos_left Y V)).trans_eq (by ring)
  have Z := mul_lt_mul_of_pos_right e q
  unfold b at Z
  rw [mul_right_comm _ R,← Real.mul_rpow (share_pos L.start a).le
    (share_pos a L.time).le,share_mul _ _ a] at Z
  have f : r ≤ 16*speed c θ n*R := L.tiny v
  have v₀ : r < d*b^exponent := by
    linarith only [f,Z,mul_lt_mul_of_pos_right L.bad L.pos]
  have g : d ≤ (1+(1-b))^2*(d+(1-b)*r) := by
    refine (le_add_of_nonneg_right (mul_pos t p).le).trans ?_
    exact le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right t.le))
  exact lt_of_le_of_lt (mul_le_of_le_one_left p.le (by linarith only [u]))
    (v₀.trans_le (mul_le_mul_of_nonneg_right g q.le))

end Miss

end
end MandelbrotArea.Periods.Renorm.Visits.OrbitPower
