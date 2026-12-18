module

public import MandelbrotArea.Renormalizations
public import MandelbrotArea.ClosestDoublings
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Coverage for real period doubling specified by complex restrictions

First, for arbitrary real parameters with unbounded renormalization
periods, visits at multiples of any one period are strictly closer
than every nonmultiple visit. The periods are ordered by divisibility.
If all dyadic periods occur, the strict records identify the unique
parameter. No position or size of the restriction disks is assumed.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

open Renorm

variable {c : ℝ} {q r : ℕ}

public lemma real_orbit (c : ℝ) (n : ℕ) :
    ∃ x : ℝ, (quad (c:ℂ))^[n] 0 = (x:ℂ) := by
  induction n with
  | zero => exact ⟨0,Complex.ofReal_zero.symm⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨x^2 + c,by rw [iterate_succ_apply',hx,quad]; push_cast; rfl⟩

public theorem strict_visits (h : UnboundedLevels (c:ℂ)) (d : HasLevel (c:ℂ) q)
    {m i : ℕ} (a : q ∣ m) (b : ¬ q ∣ i) :
    distance (c:ℂ) m < distance (c:ℂ) i := by
  obtain ⟨U,V,e⟩ := d
  let K := filled ((quad (c:ℂ))^[q]) U
  obtain ⟨x,hx⟩ := real_orbit c m
  obtain ⟨y,hy⟩ := real_orbit c i
  have w : (x:ℂ) ∈ K := by
    obtain ⟨n,hq⟩ := a
    rw [← hx,hq,mul_comm]
    exact e.multiple n
  have n : (-(x:ℂ)) ∈ K := e.restriction.neg_filled e.pos w
  have t : ((-|x|:ℝ):ℂ) ∈ K ∧ ((|x|:ℝ):ℂ) ∈ K := by
    rcases le_total 0 x with u|u
    · rw [abs_of_nonneg u,Complex.ofReal_neg]; exact ⟨n,w⟩
    · rw [abs_of_nonpos u,neg_neg,Complex.ofReal_neg]; exact ⟨w,n⟩
  rw [distance,distance,hx,hy,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
  by_contra! l
  apply h.avoids e b
  rw [hy]
  have g : 0 < i % q := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero b)
  exact translate_between e.pos e.restriction.open_source e.restriction.relatively_compact
    e.restriction.compact e.connected t.1 t.2 (e.thin _ g (Nat.mod_lt _ e.pos))
    (abs_le.mp l) (hy ▸ e.visit i)

public theorem periods_comparable (h : UnboundedLevels (c:ℂ))
    (a : HasLevel (c:ℂ) q) (b : HasLevel (c:ℂ) r) : q ∣ r ∨ r ∣ q := by
  by_contra! w
  exact (strict_visits h a dvd_rfl w.1).not_ge (strict_visits h b dvd_rfl w.2).le

public theorem periods_dvd (h : UnboundedLevels (c:ℂ))
    (a : HasLevel (c:ℂ) q) (b : HasLevel (c:ℂ) r) (l : q ≤ r) : q ∣ r := by
  rcases periods_comparable h a b with u|u
  · exact u
  obtain ⟨_,_,d⟩ := a
  rw [l.antisymm (Nat.le_of_dvd d.pos u)]

/-- At each power of two beyond one, there is a quadratic-like
restriction with the central intersection condition. -/
@[expose] public def DyadicLevels (a : ℂ) :=
  ∀ j : ℕ, HasLevel a (2^(j+1))

public theorem DyadicLevels.unbounded {a : ℂ} (h : DyadicLevels a) : UnboundedLevels a := by
  apply frequently_atTop.mpr
  intro k
  have s : StrictMono (fun j : ℕ ↦ (2:ℕ)^(j+1)) :=
    fun _ _ u ↦ pow_right_strictMono₀ (by decide : (1:ℕ) < 2) (Nat.succ_lt_succ u)
  obtain ⟨j,l⟩ := (s.tendsto_atTop.eventually (eventually_ge_atTop k)).exists
  exact ⟨_,l,h j⟩

public theorem DyadicLevels.records (h : DyadicLevels (c:ℂ)) : Records (c:ℂ) := by
  intro j i p l b
  cases j with
  | zero => norm_num at l b; omega
  | succ j =>
    apply strict_visits h.unbounded (h j) dvd_rfl
    rintro ⟨n,rfl⟩
    rw [pow_succ 2 (j+1)] at l
    have u := (Nat.mul_lt_mul_left (Nat.two_pow_pos (j+1))).mp l
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl|rfl <;> simp_all

public theorem Itinerary.levels {t : ℝ} (d : Itinerary t) : DyadicLevels (-(t:ℂ)) := by
  intro j
  rw [pow_succ']
  exact ⟨_,_,(d.satellite j).level⟩

public theorem dyadic_iff_records : DyadicLevels (c:ℂ) ↔ Records (c:ℂ) := by
  refine ⟨DyadicLevels.records,fun h ↦ ?_⟩
  have d := (records_iff (-c)).mp (by simpa using h)
  simpa using d.levels

public theorem dyadic_iff_closer : DyadicLevels (c:ℂ) ↔ Closer (c:ℂ) :=
  ⟨fun h ↦ h.records.closer,fun h ↦ dyadic_iff_records.mpr (closer_coverage h).1⟩

public theorem unique_dyadic : ∃! c : ℝ, DyadicLevels (c:ℂ) := by
  simp_rw [dyadic_iff_closer]
  exact unique_closer

/-- The coverage statement assumes only realness of c and the existence
of the restrictions. The full satellite intersection pattern follows. -/
public theorem DyadicLevels.coverage (h : DyadicLevels (c:ℂ)) :
    SatelliteDoublings (c:ℂ) ∧ (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) :=
  (closer_coverage h.records.closer).2

public theorem dyadic_coverage {z : ℂ} (r : z.im = 0) (h : DyadicLevels z) :
    z ∈ exceptional ∧ Ample z := by
  have u : (z.re:ℂ) = z := by rw [Complex.ext_iff]; exact ⟨rfl,by simp [r]⟩
  have d : DyadicLevels (z.re:ℂ) := by rwa [u]
  simpa only [u] using d.coverage.2

end
end MandelbrotArea.Periods.Doubling
