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

/-- Two facts about an initial part of the orbit suffice. Short returns
of small derivative are excluded. The same time is required for an
excursion between two nearby radii with a bounded derivative ratio. -/
public structure Delay (c : ℂ) (m : ℕ) (R θ : ℝ) : Prop where
  time : ∀ {i}, 0 < i → dist (critical i c) c ≤ 4*R → speed c θ i ≤ 1 → m ≤ i
  excursion : ∀ {k n : ℕ} {K : ℝ}, Safe c n θ → k < n →
    1 ≤ K → K ≤ 2 → dist (critical n c) c ≤ 2*R →
    dist (critical k c) c ≤ K * dist (critical n c) c →
    (∀ j, k < j → j < n → K * dist (critical n c) c ≤ dist (critical j c) c) →
    speed c θ n ≤ 2*speed c θ k → m ≤ n-k

public lemma delay_of_prefix (v : LocalCubic.Prefix c m R) (p : 0 < R) :
    Delay c m R θ := by
  constructor
  · intro i u a _
    exact v.time u (by linarith only [p,a])
  intro k n K s l _ a b e _ d
  have g : dist (critical k c) c ≤ 2 * dist (critical n c) c :=
    e.trans (mul_le_mul_of_nonneg_right a dist_nonneg)
  obtain ⟨j,y,w,h⟩ := Rate.gap s l g d
  exact (v.time y (by linarith only [h,b,p])).trans w

public structure Miss (c : ℂ) (m n : ℕ) (R : ℝ) (θ : ℝ := 1) : Prop where
  safe : Safe c n θ
  avoid : Delay c m R θ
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
  exact L.avoid.time w (by linarith only [b,L.twice]) (by linarith only [a,L.small])

public lemma strict_radius (u : m ≤ k) (l : k < n)
    (e : dist (critical k c) c ≤ (1+8*speed c θ n)*dist (critical n c) c) :
    speed c θ n < 2*speed c θ k := by
  by_contra! f
  have t := share_anti m (L.start.trans_le u) l.le
  have a := speed_nonneg (c:=c) (n:=k) L.safe.pos
  have b := L.safe.speed_pos.le
  have U : (1+17*speed c θ k)*dist (critical k c) c ≤
      (1+17*speed c θ n)*dist (critical n c) c := by
    refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 1+17*speed c θ k)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    linarith only [mul_le_mul_of_nonneg_left f (show 0 ≤ 1+8*speed c θ n by positivity),
      mul_le_mul_of_nonneg_right L.small.le b,b]
  have H : Close c m k R θ := U.trans (L.fits.trans
    (mul_le_mul_of_nonneg_right (add_le_add_right t 1) L.pos.le))
  linarith only [L.before k l u H,f,L.bad,a,
    Real.rpow_le_rpow (share_pos L.start L.time).le t exponent_pos.le]

public lemma radius (v : Visits.Near c n n k) :
    dist (critical k c) c ≤ (1+8*speed c θ n)*dist (critical n c) c := by
  linarith only [(Rate.neighbors L.safe v).2.2,dist_triangle (critical k c) (critical n c) c]

public lemma strict (v : Visits.Near c n n k) : speed c θ n < 2*speed c θ k :=
  L.strict_radius (L.first_time v) v.1 (L.radius v)

public lemma length (v : Visits.Near c n n k) : m ≤ n-k := by
  let K := 1+8*speed c θ n
  let I := (Finset.range n).filter (fun l ↦ dist (critical l c) c ≤ K*dist (critical n c) c)
  have a : k ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr v.1,L.radius v⟩
  let l := I.max' ⟨k,a⟩
  have w : k ≤ l := I.le_max' k a
  obtain ⟨b,h⟩ := Finset.mem_filter.mp (show l ∈ I from I.max'_mem ⟨k,a⟩)
  have t := Finset.mem_range.mp b
  have d := L.strict_radius ((L.first_time v).trans w) t h
  have A : 1 ≤ K := by unfold K; linarith only [L.safe.speed_pos]
  have B : K ≤ 2 := by unfold K; linarith only [L.small]
  refine (L.avoid.excursion L.safe t A B L.twice h ?_ d.le).trans (Nat.sub_le_sub_left w n)
  intro j J y
  by_contra! u
  exact J.not_ge (I.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr y,u.le⟩))

end Miss

end
end MandelbrotArea.Periods.Renorm.Visits.OrbitPower
