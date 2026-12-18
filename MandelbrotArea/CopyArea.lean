module

public import MandelbrotArea.ReturnDisk
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing a region and its central attracting component

The estimate is valid for any measurable finite region containing the
component. It requires no lower bound on the inradius of the region.
The scale is the radius of an equal-area round disk.
-/

open Filter Metric Set MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

public lemma ReturnBound.in_component {a : ℂ} {n : ℕ} {D r K : ℝ} (h : ReturnBound a n D r K)
    {U : ↑components} (ha : a ∈ U.val) : closedBall a (D/(64*K^2)) ⊆ U.val := by
  have hd := h.2.1
  have hh : 0 < K := zero_lt_one.trans_le h.2.2.2.1
  have s : closedBall a (D/(64*K^2)) ⊆ attracting := h.disk.trans (subset_iUnion test _)
  have e : U.val = connectedComponentIn attracting a := by
    obtain ⟨x,_,hx⟩ := U.property
    rw [← hx] at ha ⊢
    exact connectedComponentIn_eq ha
  rw [e]
  exact (convex_closedBall _ _).isPreconnected.subset_connectedComponentIn
    (mem_closedBall_self (by positivity)) s

public lemma ReturnBound.area {a : ℂ} {n : ℕ} {D r K : ℝ} (h : ReturnBound a n D r K)
    {U : ↑components} (ha : a ∈ U.val) : D^2 * π ≤ 4096*K^4 * volume.real U.val := by
  have hd := h.2.1
  have hh : 0 < K := zero_lt_one.trans_le h.2.2.2.1
  have m := measureReal_mono (μ := volume) (h.in_component ha)
    (measure_ne_top_of_subset (component_sub U) Interior.finite_M)
  rw [measureReal_def,Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal,NNReal.coe_real_pi] at m
  calc
    D^2 * π = 4096*K^4 * ((D/(64*K^2))^2*π) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left m (by positivity)

/-- A finite bound exists for every pair of scales, even for parameters
with many nested returns. Its growth with the period is the issue. -/
public theorem bound_exists {a : ℂ} {n : ℕ} {D r : ℝ}
    (h : critical n a = 0) (hd : 0 < D) (hr : 0 < r) : ∃ K, ReturnBound a n D r K := by
  let F (z : ℂ × ℂ) := ‖(orbit z.1 z.2 (n+1)).1‖
  have cont : Continuous F := (continuous_orbit (n+1)).fst.norm
  have cp := (isCompact_closedBall a D).prod (isCompact_closedBall (0:ℂ) r)
  obtain ⟨b,hb⟩ := cp.bddAbove_image cont.continuousOn
  refine ⟨max 1 (b/r),h,hd,hr,le_max_left _ _,?_⟩
  intro w hw z hz
  rw [← (state w z (n+1)).1]
  have t : F (w,z) ≤ b :=
    hb ⟨(w,z),⟨ball_subset_closedBall hw,ball_subset_closedBall hz⟩,rfl⟩
  exact t.trans ((div_le_iff₀ hr).mp (le_max_right _ _))

namespace Neighborhoods

variable (W : Neighborhoods)

/-- Radius of the round disk having the area of the prescribed region. -/
@[expose] public def scaleRadius (U : ↑components) : ℝ := √(volume.real (W.region U) / π)

public lemma radius_pos (U : ↑components) : 0 < W.scaleRadius U :=
  Real.sqrt_pos.mpr (div_pos (ENNReal.toReal_pos (W.pos U) (W.finite U)) Real.pi_pos)

public lemma radius_area (U : ↑components) :
    W.scaleRadius U ^ 2 * π = volume.real (W.region U) := by
  rw [scaleRadius,Real.sq_sqrt (div_nonneg measureReal_nonneg Real.pi_pos.le),
    div_mul_cancel₀ _ Real.pi_pos.ne']

/-- A return controlled at the scale of the region. -/
@[expose] public def Level (U : ↑components) (K : ℝ) : Prop :=
  ∃ (a : ℂ) (r : ℝ), a ∈ U.val ∧ ReturnBound a (period U - 1) (W.scaleRadius U) r K

public theorem level_exists {U : ↑components} {a : ℂ} (ha : a ∈ U.val)
    (hc : critical (period U - 1) a = 0) : ∃ K, W.Level U K := by
  obtain ⟨K,h⟩ := bound_exists hc (W.radius_pos U) zero_lt_one
  exact ⟨K,a,1,ha,h⟩

public lemma Level.one_le {W : Neighborhoods} {U : ↑components} {K : ℝ} (h : W.Level U K) :
    1 ≤ K := by
  obtain ⟨_,_,_,t⟩ := h
  exact t.2.2.2.1

public theorem Level.area {W : Neighborhoods} {U : ↑components} {K : ℝ} (h : W.Level U K) :
    volume.real (W.region U) ≤ 4096*K^4 * volume.real U.val := by
  obtain ⟨a,r,ha,t⟩ := h
  exact (W.radius_area U) ▸ t.area ha

end Neighborhoods
end
end MandelbrotArea.Periods
