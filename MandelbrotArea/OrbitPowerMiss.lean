module

public import MandelbrotArea.OrbitPowerShare
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An earlier neighbor under failure of the local estimate
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Visits.OrbitPower
noncomputable section

variable {c : ℂ} {i j k n m h : ℕ} {a b t x y r R X Y A B : ℝ}

open LocalCubic LocalCubic.Rate Ramified.Landing.FullPull
variable {θ D E : ℝ}


/-- The decrease in the derivative offsets the increase in distance
when the earlier neighbor lies just outside the current radius. -/
@[expose] public def Close (c : ℂ) (m n : ℕ) (R : ℝ) (θ : ℝ := 1) : Prop :=
  (1+17*speed c θ n)*dist (critical n c) c ≤ (1+LocalCubic.share m n)*R

public structure Miss (c : ℂ) (m n : ℕ) (R : ℝ) (θ : ℝ := 1) : Prop where
  safe : Safe c n θ
  avoid : LocalCubic.Prefix c m R
  pos : 0 < R
  start : 0 < m
  late : m ≤ n
  fits : Close c m n R θ
  bad : 256*speed c θ n < LocalCubic.share m n^exponent
  before : ∀ i < n, m ≤ i → Close c m i R θ → LocalCubic.share m i^exponent ≤ 256*speed c θ i

namespace Miss
variable (L : Miss c m n R θ)
include L

public lemma time : 0 < n := L.start.trans_le L.late

public lemma small : 256*speed c θ n < 1 :=
  L.bad.trans_le (Real.rpow_le_one (share_pos L.start L.time).le (share_one L.start L.late) exponent_pos.le)

public lemma distance : dist (critical n c) c ≤ (1+LocalCubic.share m n)*R :=
  (le_mul_of_one_le_left dist_nonneg (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) L.safe.speed_pos.le : 0 ≤ 17*speed c θ n))).trans L.fits

public lemma twice : dist (critical n c) c ≤ 2*R := by
  linarith only [L.distance,mul_le_mul_of_nonneg_right (share_one L.start L.late) L.pos.le]

omit L in
public lemma zero (e : 256*speed c θ k < 8) : 0 < k := by
  rcases k.eq_zero_or_pos with rfl|v
  · norm_num [speed_zero] at e
  exact v

public lemma first_time (v : Visits.Near c n n k) : m ≤ k := by
  obtain ⟨a,b,_⟩ := Rate.neighbors L.safe v
  have w : 0 < k := zero (c:=c) (θ:=θ) (by linarith only [L.small,a])
  exact L.avoid.time w (by linarith only [L.pos,b,L.twice])

public lemma strict (v : Visits.Near c n n k) : speed c θ n < 2*speed c θ k := by
  obtain ⟨_,_,a⟩ := Rate.neighbors L.safe v
  by_contra! f
  have U := nearby_distance (speed_nonneg L.safe.pos) (speed_nonneg L.safe.pos) L.small.le f a
  have w := L.first_time v
  have t := share_anti m (L.start.trans_le w) v.1.le
  have H : Close c m k R θ := U.trans (L.fits.trans
    (mul_le_mul_of_nonneg_right (add_le_add_right t 1) L.pos.le))
  linarith only [L.before k v.1 w H,f,L.bad,(L.safe.weaken v.1.le).speed_pos.le,
    Real.rpow_le_rpow (share_pos L.start L.time).le t exponent_pos.le]

public lemma length (v : Visits.Near c n n k) : m ≤ n-k := by
  obtain ⟨j,l,t,p⟩ := Rate.gap L.safe v.1 (Rate.neighbors L.safe v).2.1 (L.strict v).le
  exact (L.avoid.time l (by linarith only [p,L.twice,L.pos])).trans t

end Miss

end
end MandelbrotArea.Periods.Renorm.Visits.OrbitPower
