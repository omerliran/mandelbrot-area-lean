module

public import MandelbrotArea.Spectrum
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier moments of the actual scaled radial limits

The moment of order zero is the sum in question. All strictly positive
integer moments receive contributions from only finitely many periods.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

/-- The scaled complex limit itself, with no minus sign or factor of 1/2. -/
@[expose] public def scaledRadial (w : ℂ) :=
  limUnder (𝓝[<] (1:ℝ)) (fun r ↦ ((1-r:ℝ):ℂ) * B (r*w))

public lemma scaledRadial_eq {w : ℂ} (hw : ‖w‖ = 1) :
    scaledRadial w = -2 * (atom w : ℂ) := (radial_limit hw).limUnder_eq

@[expose] public def moment (n : ℕ) : ℂ :=
  ∑' w : {z : ℂ | ‖z‖ = 1}, w.val^n * scaledRadial w

@[expose] public def mode (n q : ℕ) (w : ℂ) : ℂ := w^n * (share q w : ℂ)

public lemma mode_summable (n : ℕ) : Summable (Function.uncurry (mode n)) := by
  apply Summable.of_norm_bounded share_summable
  rintro ⟨q,w⟩
  simp only [Function.uncurry, mode,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (share_nonneg q w)]
  by_cases e : w^q = -1
  · have t := congrArg norm e
    rw [norm_pow,norm_neg,norm_one] at t
    have one := (pow_left_inj₀ (norm_nonneg w) zero_le_one (order_pos e).ne').mp
      (t.trans (one_pow _).symm)
    simp [one]
  · simp [share,e]

private lemma mode_sum (n : ℕ) (w : ℂ) :
    (∑' q, mode n q w) = w^n * (atom w : ℂ) := by
  simp only [mode,atom,Complex.ofReal_tsum,tsum_mul_left]

public theorem moment_summable (n : ℕ) :
    Summable (fun w : {z : ℂ | ‖z‖ = 1} ↦ w.val^n * scaledRadial w) := by
  have h : Summable (fun w : ℂ ↦ ∑' q, mode n q w) := (mode_summable n).prod_symm.prod
  apply ((h.subtype (fun z ↦ ‖z‖ = 1)).mul_left (-2)).congr
  intro w
  simp only [Function.comp_apply,mode_sum,scaledRadial_eq w.property]
  ring

private lemma rearrange (n : ℕ) : moment n = -2 * ∑' q, ∑' w, mode n q w := by
  have sup : Function.support (fun w ↦ ∑' q, mode n q w) ⊆ {z | ‖z‖ = 1} := by
    intro w hw
    apply atom_support
    intro e
    exact hw (by simp [mode_sum, show atom w = 0 from e])
  rw [← (mode_summable n).tsum_comm, ← tsum_subtype_eq_of_support_subset sup, ← tsum_mul_left]
  apply tsum_congr
  intro w
  rw [mode_sum, scaledRadial_eq w.property]
  ring

/-- Rotation by a primitive q-th root fixes the row measure. -/
private theorem off_row {n q : ℕ} (nd : ¬ q ∣ n) : (∑' w, mode n q w) = 0 := by
  by_cases e : q = 0
  · simp [e,mode,share,area,layer_zero]
  let z := Complex.exp (2 * Real.pi * Complex.I / q)
  have h : IsPrimitiveRoot z q := Complex.isPrimitiveRoot_exp q e
  have t : z^n ≠ 1 := mt (h.pow_eq_one_iff_dvd n).mp nd
  have eq : z^n * (∑' w, mode n q w) = ∑' w, mode n q w := by
    rw [← tsum_mul_left]
    refine Eq.trans ?_ ((Equiv.mulLeft₀ z (h.ne_zero e)).tsum_eq (mode n q))
    apply tsum_congr
    intro w
    change z^n * mode n q w = mode n q (z*w)
    simp only [mode,share,mul_pow,h.pow_eq_one,one_mul,mul_assoc]
  exact (mul_eq_zero.mp (show (z^n-1) * (∑' w, mode n q w) = 0 by
    rw [sub_mul, one_mul,eq,sub_self])).resolve_left (sub_ne_zero.mpr t)

private theorem on_row (q k : ℕ) :
    (∑' w, mode (q*k) q w) = (-1:ℂ)^k * (area q : ℂ) := by
  rw [← share_total,Complex.ofReal_tsum,← tsum_mul_left]
  apply tsum_congr
  intro w
  by_cases h : w^q = -1
  · rw [mode,pow_mul,h]
  · simp [mode,share,h]

/-- The sign is positive at even multiples and negative at odd multiples. -/
@[expose] public def signedArea (n q : ℕ) : ℝ :=
  if q ∣ n then (if 2*q ∣ n then area q else -area q) else 0

public lemma single_row (n q : ℕ) : (∑' w, mode n q w) = (signedArea n q : ℂ) := by
  by_cases d : q ∣ n
  · obtain ⟨k,rfl⟩ := d
    rw [on_row, signedArea, ite_eq_left (dvd_mul_right q k)]
    rcases q.eq_zero_or_pos with rfl | p
    · simp [area,layer_zero]
    simp only [mul_comm 2 q,Nat.mul_dvd_mul_iff_left p]
    rcases Nat.even_or_odd k with h|h
    · rw [h.neg_one_pow,ite_eq_left (even_iff_two_dvd.mp h),one_mul]
    · rw [h.neg_one_pow,ite_eq_right h.not_two_dvd_nat,Complex.ofReal_neg,neg_one_mul]
  · simp [off_row d,signedArea,d]

public theorem moment_formula (n : ℕ) :
    moment n = -2 * ((∑' q, signedArea n q : ℝ) : ℂ) := by
  rw [rearrange,Complex.ofReal_tsum]
  simp only [single_row]

public theorem moment_zero : moment 0 = -2 * (volume.real attracting : ℂ) := by
  rw [moment_formula,attracting,← Grid.sum_area]
  simp [signedArea,area]

end
end MandelbrotArea.Periods
