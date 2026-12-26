module

public import MandelbrotArea.StationaryZoomLimit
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

/-!
# A bound for returning partial iterates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section
namespace Focus

variable {ι : Type} {A : ι → Focus} {l : Filter ι}

public lemma chain (S : Focus) {k : ℕ} (hk : k ≤ S.p) (x : ℂ) :
    deriv S.Hret x = deriv (S.G (S.p-k)) (S.G k x) * deriv (S.G k) x := by
  have t := S.G_mul (S.p-k) k
  rw [Nat.sub_add_cancel hk] at t
  rw [Hret,t,deriv_comp x (S.G_entire _ _) (S.G_entire _ _)]

private lemma half (S : Focus) {j : ℕ} (hj : j ≤ S.p) {x : ℂ}
    (d : ‖deriv (S.G j) x / S.d j - 1‖ ≤ 1/2) :
    ‖S.d j‖/2 ≤ ‖deriv (S.G j) x‖ := by
  have p := norm_pos_iff.mpr (S.d_ne hj)
  have q := norm_sub_norm_le (1:ℂ) (deriv (S.G j) x / S.d j)
  rw [norm_one,norm_div,norm_sub_rev] at q
  have b : 1/2 ≤ ‖deriv (S.G j) x‖ / ‖S.d j‖ := by linarith only [d,q]
  exact (show ‖S.d j‖/2 = 1/2*‖S.d j‖ by ring).trans_le ((le_div_iff₀ p).mp b)

public lemma linear (S : Focus) {k : ℕ} (hk : k ≤ S.p) (x : ℂ) :
    S.G k x = S.G k 0 + S.d k * S.W k x := by
  rw [W,mul_div_cancel₀ _ (S.d_ne hk),add_sub_cancel]

/-- A partial return taking a bounded point to a bounded point has
bounded scale and bounded translation. The complementary iterate is
evaluated at the image, where its slope is again bounded from below. -/
public theorem contact (mu : Tendsto (fun i ↦ ‖(A i).μ‖) l (𝓝 1)) (R : ℝ) :
    ∀ᶠ i in l, ∀ k ≤ (A i).p, ∀ x : ℂ, ‖x‖ ≤ R → ‖(A i).G k x‖ ≤ R →
      ‖(A i).d k‖ ≤ 16 ∧ ‖(A i).G k 0‖ ≤ R + 16*(R+1) := by
  filter_upwards [zoom_close (A := A) mu R (by norm_num : (0:ℝ) < 1/2),
    return_close (A := A) mu R zero_lt_one] with i a b k hk x hx hy
  let S := A i
  have mx : x ∈ closedBall (0:ℂ) R := mem_closedBall_zero_iff.mpr hx
  have my : S.G k x ∈ closedBall (0:ℂ) R := mem_closedBall_zero_iff.mpr hy
  obtain ⟨w,d⟩ := a _ hk _ mx
  have low := S.half hk d
  have hk' := Nat.sub_le S.p k
  have low' := S.half hk' (a _ hk' _ my).2
  have m : 1/2 ≤ ‖deriv (S.G (S.p-k)) (S.G k x)‖ :=
    (div_le_div_of_nonneg_right (S.d_lower hk') (by norm_num : (0:ℝ) ≤ 2)).trans low'
  have hi : ‖deriv S.Hret x‖ ≤ 2 := by
    have t := norm_sub_norm_le (deriv S.Hret x) 1
    rw [norm_one] at t
    linarith only [t,(b x mx).2]
  rw [S.chain hk,norm_mul] at hi
  have small : ‖S.d k‖ ≤ 16 := by
    linarith only [low,hi,mul_le_mul_of_nonneg_right m (norm_nonneg (deriv (S.G k) x))]
  refine ⟨small,?_⟩
  have p : ‖S.W k x‖ ≤ R + 1 := by
    linarith only [w,hx,norm_sub_norm_le (S.W k x) x]
  have t := norm_sub_norm_le (S.G k 0) (S.G k x)
  rw [norm_sub_rev] at t
  have eq : S.G k x - S.G k 0 = S.d k * S.W k x := sub_eq_iff_eq_add'.mpr (S.linear hk x)
  rw [eq,norm_mul] at t
  linarith only [t,hy,mul_le_mul small p (norm_nonneg _) (by norm_num)]

end Focus

end
end MandelbrotArea.Periods.Stationary
