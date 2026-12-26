module

public import MandelbrotArea.StationaryBase
public import MandelbrotArea.StationarySpread
public import MandelbrotArea.StationaryAbsorb
public import MandelbrotArea.StationaryDerivativeControl
public import MandelbrotArea.StationaryRelative
public import MandelbrotArea.StationaryRegularSet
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

/-!
# Control of the displacement from a single regular point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section
namespace Focus

variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι} {q : ℂ → ℂ} {a : ℂ}
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ)
    (dt : TendstoLocallyUniformlyOn (fun i ↦ deriv (A i).q) (deriv q) (U : Filter ι) (E A U)ᶜ)
    (peak : ∃ x ∈ (E A U)ᶜ, 1 ≤ ‖q x‖)
    (ha : a ∈ {z : ℂ | z ∉ E A U ∧ q z ≠ 0})

include mu an t dt

/-- On a regular neighborhood the value at any nearby center controls
both the displacement and the relative change on a uniform disk. -/
public theorem local_step (a : ℂ) (x : ℂ) (hx : x ∈ {z : ℂ | z ∉ E A U ∧ q z ≠ 0}) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ i in (U : Filter ι),
      ∀ y ∈ ball x r, ∀ z ∈ ball y r,
        (A i).size z ≤ C*((A i).scale a + (A i).size y) := by
  obtain ⟨R,p,incl⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((regular_open an).mem_nhds hx)
  let K := closedBall x R
  have hk : IsCompact K := isCompact_closedBall _ _
  obtain ⟨c,L,cp,lp,data⟩ := relative_data mu an t K hk incl
  obtain ⟨B,bp,der⟩ := derivative_control mu an t dt K hk incl
  let r := min (R/3) ((1/2)/B)
  have rp : 0 < r := lt_min (by positivity) (by positivity)
  have tiny : r*B ≤ 1/2 := (le_div_iff₀ bp).mp (min_le_right _ _)
  let T := 2/(c*(π*r^2))
  have tp : 0 < T := by unfold T; positivity
  refine ⟨r,2*(T*L)+10,rp,by positivity,?_⟩
  filter_upwards [data,der] with i d b y hy z hz
  let S := A i
  obtain ⟨af,it,cost,n⟩ := d
  have sub : closedBall y (2*r) ⊆ K := closedBall_subset_closedBall' (by
    have rle : r ≤ R/3 := min_le_left _ _
    linarith only [rle,mem_ball.mp hy])
  have inner := (closedBall_subset_closedBall (show r ≤ 2*r by linarith)).trans sub
  have sum := (setIntegral_mono_set it
    (Eventually.of_forall (difference_nn _ _)) (Eventually.of_forall sub)).trans cost
  let H := T*(L*‖S.τ‖) + 4*‖S.φ y‖
  have sm (w) (hw : w ∈ closedBall y r) : ‖S.φ w‖ ≤ H := by
    apply (relative_bound cp rp (fun _ m ↦ (n _ (sub m)).1)
      (fun _ m ↦ (n _ (sub m)).2) (af.mono sub) (it.mono_set sub) hw).trans
    exact add_le_add_left (mul_le_mul_of_nonneg_left sum tp.le) _
  have d := absorb (u := S.displ) (φ := S.φ) bp rp tiny S.u_diff
    (fun w m ↦ b w (inner m)) sm z (ball_subset_closedBall hz)
  have comb : S.size z ≤ 2 * ‖S.displ y‖ + H + H :=
    add_le_add d (sm z (ball_subset_closedBall hz))
  have pl := mul_pos tp lp
  apply comb.trans
  change _ ≤ _ * (S.scale a + S.size y)
  unfold H
  linarith only [mul_le_mul_of_nonneg_left (S.tau_le a) pl.le,
    S.norm_u y,S.norm_phi y,mul_nonneg pl.le (S.size_nn y),(S.scale_pos a).le]

include peak ha in
/-- Relative bounds from a single point cover every compact subset of
the connected regular locus. -/
public theorem control (K : Set ℂ) (k : IsCompact K)
    (sub : K ⊆ {z : ℂ | z ∉ E A U ∧ q z ≠ 0}) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in (U : Filter ι), ∀ z ∈ K,
      (A i).size z ≤ C*(A i).scale a :=
  spread (f := fun i ↦ (A i).size) (d := fun i ↦ (A i).scale a)
    (regular_open an) (regular_connected an peak) (fun i ↦ (A i).scale_pos a) ha
    (Eventually.of_forall fun i ↦ (A i).size_le a) (local_step mu an t dt a) K k sub

end Focus

end
end MandelbrotArea.Periods.Stationary
