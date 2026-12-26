module

public import MandelbrotArea.SimpleRotation
public import MandelbrotArea.SimpleProjection
public import MandelbrotArea.SimpleOrbit
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Projection by the period of the contacted tile
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
namespace Fan

variable {g χ M H : ℂ → ℂ} {S C U V : Set ℂ} {a z w l L : ℂ} {r k n N : ℕ}

/-- Passing once around the quotient corresponds to a whole period
of the tile. -/
@[expose] public def pitch (r : ℕ) (L : ℂ) := 2 * (π:ℂ) * Complex.I / (r * L)

public lemma pitch_ne (rp : 0 < r) (ln : L ≠ 0) : pitch r L ≠ 0 :=
  div_ne_zero Complex.two_pi_I_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr rp.ne') ln)

public lemma full_turn (rp : 0 < r) (ln : L ≠ 0) (z : ℂ) (n : ℕ) :
    Complex.exp (pitch r L * (z + (r * n : ℕ) * L)) = Complex.exp (pitch r L * z) := by
  have rn : (r:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr rp.ne'
  rw [mul_add,Complex.exp_add]
  have e : pitch r L * ((r * n : ℕ) * L) = (n:ℂ) * (2 * (π:ℂ) * Complex.I) := by
    unfold pitch
    rw [Nat.cast_mul]
    field_simp
  rw [e,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow,mul_one]

private lemma coincidence (rp : 0 < r) (ln : L ≠ 0) (q : ¬ r ∣ k)
    (e : Complex.exp (pitch r L * w) =
      Complex.exp (2 * (π:ℂ) * Complex.I * k / r) * Complex.exp (pitch r L * z)) :
    ∃ j : ℤ, ¬ (r:ℤ) ∣ j ∧ w = (j:ℂ) * L + z := by
  rw [← Complex.exp_add] at e
  obtain ⟨m,t⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
  refine ⟨(k:ℤ) + m * r,fun h ↦ q (Int.natCast_dvd_natCast.mp
    ((dvd_add_left (dvd_mul_left (r:ℤ) m)).mp h)),?_⟩
  apply mul_left_cancel₀ (pitch_ne rp ln)
  rw [t]
  push_cast
  have rn : (r:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr rp.ne'
  unfold pitch
  field_simp
  ring

/-- Distinct rotations of the projection cannot meet, since a coincidence
would produce a genuine iterate in the wrong tile. -/
public theorem projection_log (hr : 1 < r) (ln : L ≠ 0) (el : Complex.exp L = l)
    (k : IsCompact ((fun z ↦ Complex.exp (pitch r L * M z)) '' S))
    (e : ∀ z ∈ S, Complex.exp (M z) = -χ z)
    (link : ∀ z ∈ S, ∀ w ∈ S, ∀ n : ℕ, χ w = l ^ n * χ z → g^[n] z = w)
    (away : ∀ n : ℕ, ¬ r ∣ n → ∀ z ∈ S, g^[n] z ∉ S) :
    ∃ H : ℂ → ℂ, ContinuousOn H ((fun z ↦ Complex.exp (pitch r L * M z)) '' S) ∧
      ∀ w ∈ (fun z ↦ Complex.exp (pitch r L * M z)) '' S, Complex.exp (H w) = w := by
  have pos (z) (a : z ∈ S) (w) (b : w ∈ S) (j : ℤ)
      (pj : 0 ≤ j) (nj : ¬ (r:ℤ) ∣ j) (t : M w = (j:ℂ) * L + M z) : False := by
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le pj
    have v := congrArg Complex.exp t
    rw [Int.cast_natCast,Complex.exp_add,Complex.exp_nat_mul,el,e _ b,e _ a,mul_neg,
      neg_inj] at v
    apply away n (mt Int.natCast_dvd_natCast.mpr nj) z a
    rwa [link z a w b n v]
  apply rotation_log hr k
  · rintro _ ⟨z,_,rfl⟩
    exact Complex.exp_ne_zero _
  rintro i hi _ ⟨z,a,rfl⟩ ⟨w,b,t⟩
  obtain ⟨j,nj,v⟩ := coincidence (by omega) ln hi t
  rcases le_total 0 j with m|m
  · exact pos z a w b j m nj v
  apply pos w b z a (-j) (neg_nonneg.mpr m) (mt dvd_neg.mp nj)
  rw [v,Int.cast_neg]
  ring

end Fan

end
end MandelbrotArea.Periods.Renorm.Coverage
