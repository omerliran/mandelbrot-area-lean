module

public import MandelbrotArea.StationaryLabels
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
# Affine limits of returning labels
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section
namespace Focus
variable {ι : Type} {A : ι → Focus} {l : Filter ι} {U : Ultrafilter ι}
  {k : ι → ℕ} {x : ι → ℂ} {z a b : ℂ}

public lemma take_limit {K : Set ℂ} (c : IsCompact K) (m : ∀ᶠ i in (U : Filter ι), x i ∈ K) :
    ∃ z ∈ K, Tendsto x (U : Filter ι) (𝓝 z) := by
  obtain ⟨z,h,t⟩ := c.ultrafilter_le_nhds (U.map x) (by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact m)
  rw [Ultrafilter.coe_map] at t
  exact ⟨z,h,t⟩

public lemma bound_lim (t : Tendsto x l (𝓝 z)) :
    ∀ᶠ i in l, ‖x i‖ ≤ ‖z‖+1 :=
  (t.norm.eventually (gt_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono
    (fun _ h ↦ le_of_lt h)

/-- A label with a convergent center and a convergent initial derivative. -/
public structure Track (A : ι → Focus) (l : Filter ι) (k : ι → ℕ) (a b : ℂ) : Prop where
  lt : ∀ᶠ i in l, k i < (A i).p
  start : Tendsto (fun i ↦ (A i).G (k i) 0) l (𝓝 a)
  slope : Tendsto (fun i ↦ (A i).d (k i)) l (𝓝 b)

variable (mu : Tendsto (fun i ↦ ‖(A i).μ‖) l (𝓝 1))
include mu

public lemma approach (hk : ∀ᶠ i in l, k i ≤ (A i).p) (t : Tendsto x l (𝓝 z)) :
    Tendsto (fun i ↦ (A i).W (k i) (x i)) l (𝓝 z) ∧
      Tendsto (fun i ↦ deriv ((A i).G (k i)) (x i) / (A i).d (k i)) l (𝓝 1) := by
  have near (ε : ℝ) (ep : 0 < ε) := (zoom_close mu (‖z‖+1) ep).and (hk.and (bound_lim t))
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [near (ε/3) (by positivity),Metric.tendsto_nhds.mp t (ε/3) (by positivity)]
      with i q tx
    have h := (q.1 _ q.2.1 _ (mem_closedBall_zero_iff.mpr q.2.2)).1
    exact (dist_triangle _ (x i) _).trans_lt (by
      rw [dist_eq_norm]; linarith only [tx,h,ep])
  · apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [near (ε/2) (half_pos ep)] with i q
    rw [dist_eq_norm]
    exact (q.1 _ q.2.1 _ (mem_closedBall_zero_iff.mpr q.2.2)).2.trans_lt (half_lt_self ep)

public lemma home (t : Tendsto x l (𝓝 z)) :
    Tendsto (fun i ↦ (A i).Hret (x i)) l (𝓝 z) ∧
    Tendsto (fun i ↦ deriv ((A i).Hret) (x i)) l (𝓝 1) := by
  have d : Tendsto (fun i ↦ (A i).d (A i).p) l (𝓝 1) :=
    (Sample.complex_limit (A := fun i ↦ (A i).toSample) mu).congr fun i ↦ (A i).d_last.symm
  have q := approach mu (k := fun i ↦ (A i).p) (Eventually.of_forall fun _ ↦ le_rfl) t
  constructor
  · have w := d.mul q.1
    rw [one_mul] at w
    refine w.congr fun i ↦ ?_
    exact (zero_add _).symm.trans (by
      conv_lhs => lhs; rw [← (A i).G_last]
      exact ((A i).linear le_rfl _).symm)
  · have w := q.2.mul d
    rw [one_mul] at w
    exact w.congr (fun i ↦ div_mul_cancel₀ _ ((A i).d_ne le_rfl))

public lemma Track.travel (u : Track A l k a b) (t : Tendsto x l (𝓝 z)) :
    Tendsto (fun i ↦ (A i).G (k i) (x i)) l (𝓝 (a+b*z)) ∧
      Tendsto (fun i ↦ deriv ((A i).G (k i)) (x i)) l (𝓝 b) := by
  have q := approach mu (k := k) (u.lt.mono fun _ t ↦ t.le) t
  refine ⟨(u.start.add (u.slope.mul q.1)).congr' ?_,?_⟩
  · filter_upwards [u.lt] with i h
    exact ((A i).linear h.le _).symm
  have w := q.2.mul u.slope
  rw [one_mul] at w
  refine w.congr' ?_
  filter_upwards [u.lt] with i h
  exact div_mul_cancel₀ _ ((A i).d_ne h.le)

end Focus

end
end MandelbrotArea.Periods.Stationary
