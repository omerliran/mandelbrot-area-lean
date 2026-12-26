module

public import MandelbrotArea.StationarySample
public import MandelbrotArea.StationaryBudget
public import MandelbrotArea.StationarySaturation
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
# Vanishing transport error on moving patches
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z a x y w : ℂ} {M R S r d t ε δ : ℝ} {n p q m k i j : ℕ}
  {K T A B : Set ℂ} {b : ℕ → ℂ} {Q : ℂ → ℂ}
variable {f g G F : ℂ → ℂ} {V W : Set ℂ} {N : ℕ} {ρ σ L C : ℝ} {r₀ : ℕ → ℝ} {h l : ℕ} {η : ℝ}

namespace Sample

variable {ι : Type} {A : ι → Sample} {U : Ultrafilter ι}

private lemma nonnegative (a b : ℂ) : 0 ≤ ‖b‖ + ‖a - b‖ - ‖a‖ := by
  rw [norm_sub_rev]
  exact sub_nonneg.mpr (norm_le_norm_add_norm_sub b a)

/-- On the punctured inner chart the normalized pullback error tends
uniformly to zero on compact sets, with no restriction on the periods. -/
public theorem small_error
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (hk : IsCompact K) (sub : K ⊆ ball (0:ℂ) (1/256)) (off : 0 ∉ K) (ep : 0 < ε) :
    ∀ᶠ i in (U : Filter ι), ∀ w ∈ K,
      ‖pull (A i).Q (A i).f w - pull (A i).Q (A i).g w‖ ≤ ε * (A i).M := by
  have pr (S : Sample) := principal_weight S.e S.lo.le S.hi S.s S.fr S.hh S.u S.base
  have slope : Tendsto (fun i ↦ ‖deriv (A i).T 0‖) (U : Filter ι) (𝓝 1) := by
    have t : Tendsto (fun i ↦ 1 / ‖(A i).μ‖^2) (U : Filter ι) (𝓝 1) := by
      simpa only [one_div,one_pow,inv_one] using (mu.pow 2).inv₀ (by norm_num)
    exact t.congr (fun i ↦ (pr (A i)).2.2.2.2.2.symm)
  have v (K : Set ℂ) (k : IsCompact K) (l : K ⊆ ball (0:ℂ) (1/256)) (n : 0 ∉ K) :
      Tendsto (fun i ↦ ∫ w in K, (‖weighted (A i).H (A i).T w‖ +
        ‖(A i).H w - weighted (A i).H (A i).T w‖ - ‖(A i).H w‖) / ‖w‖^2)
        (U : Filter ι) (𝓝 0) := by
    have lim : Tendsto (fun i ↦ 2 * ∫ x, loss (A i).Q x) (U : Filter ι) (𝓝 0) := by
      simpa using (loss_zero (A := A) mu).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun _ ↦ integral_nonneg fun _ ↦ div_nonneg (nonnegative _ _) (sq_nonneg _)) ?_
    intro i
    let S := A i
    exact budget S.e S.lo.le S.hi S.s S.fr S.hh S.u S.base S.inv S.prof K k l n
  have err := saturate (H := fun i ↦ (A i).H) (T := fun i ↦ (A i).T) U
    (fun i ↦ (pr (A i)).1) (fun i ↦ (pr (A i)).2.1) (fun i ↦ (pr (A i)).2.2.1)
    (fun i ↦ (pr (A i)).2.2.2.1) (fun i ↦ (pr (A i)).2.2.2.2.1)
    (fun i ↦ (A i).prof.an) (fun i ↦ (A i).prof.bound) slope v K hk sub off ε ep
  filter_upwards [err] with i t w hw
  let S := A i
  exact (div_le_iff₀ S.mp).mp ((weighted_error S.e S.lo.le S.hi S.s S.fr S.hh S.u
    S.base S.prof (sub hw) (fun d ↦ off (d ▸ hw))).symm.trans_le (t w hw))

/-- A single index threshold works for all smaller integration patches. -/
public theorem patch_error
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (hk : IsCompact K) (sub : K ⊆ ball (0:ℂ) (1/256)) (off : 0 ∉ K) (ep : 0 < ε) :
    ∀ᶠ i in (U : Filter ι), ∀ W ⊆ K, error (A i).Q (A i).f (A i).g W ≤ ε * (A i).M := by
  let d := volume.real K + 1
  have dp : 0 < d := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  filter_upwards [small_error (A := A) (U := U) mu hk sub off (div_pos ep dp)] with i H W le
  have p := (A i).mp
  have w : volume.real W ≤ d :=
    (measureReal_mono le hk.measure_lt_top.ne).trans (le_add_of_nonneg_right zero_le_one)
  have f : volume W < ⊤ := (measure_mono le).trans_lt hk.measure_lt_top
  refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const
    (C := ε / d * (A i).M) f (fun x l ↦ ?_)).trans ?_)
  · simpa only [Real.norm_eq_abs,abs_norm] using H x (le l)
  · refine (mul_le_mul_of_nonneg_left w (by positivity)).trans_eq ?_
    field_simp

end Sample

end
end MandelbrotArea.Periods.Stationary
