module

public import MandelbrotArea.OrbitCover
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Actual coverage regions specified by center data

The regions here do not require knowing the shape or area of any
little copy. One fixes a nonnegative size budget for each component.
The same regions work simultaneously for all parameters.
-/

open Metric Set Filter MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

public lemma jac_pos (U : ↑components) : 0 < jac U := by
  have e := index_spec (central U)
  have nz := centerDerivative_ne e.1 e.2
  rw [index,central_spec] at nz
  exact norm_pos_iff.mpr nz

/-- The squared center distance in units of the conformal radius. -/
@[expose] public def score (c : ℂ) (U : ↑components) :=
  (dist c (central U).val * jac U)^2

@[expose] public def disksAt (b : ↑components → ℝ) : Neighborhoods where
  region U := U.val ∪ closedBall (central U).val (√(b U)/jac U)
  measurable U := (component_open U.property).measurableSet.union measurableSet_closedBall
  contains _ := subset_union_left
  finite U := measure_union_ne_top (measure_ne_top_of_subset (component_sub U) Interior.finite_M)
    measure_closedBall_lt_top.ne

public theorem disksAt_hit {c : ℂ} {b : ↑components → ℝ} {U : ↑components}
    (s : score c U ≤ b U) : c ∈ (disksAt b).region U :=
  Or.inr (mem_closedBall.mpr ((le_div_iff₀ (jac_pos U)).mpr (Real.le_sqrt_of_sq_le s)))

public theorem disksAt_area {b : ↑components → ℝ} (U : ↑components) (hb : 0 ≤ b U) :
    volume.real ((disksAt b).region U) ≤ (1+b U)*volume.real U.val := by
  have p := jac_pos U
  refine (measureReal_union_le (μ := volume) _ _).trans ?_
  rw [add_mul,one_mul]
  apply add_le_add_right
  rw [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal,NNReal.coe_real_pi,
    div_pow,Real.sq_sqrt hb,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (center_estimate U).2 hb).trans_eq (by ring)

/-- A pointwise coverage theorem involving only orbit derivatives,
distances, and an assigned budget. No area occurs in the hypotheses. -/
public theorem disksAt_linear {c : ℂ} {b : ↑components → ℝ} (U : ℕ → ↑components)
    (inj : Function.Injective U) (small : ∀ j, score c (U j) ≤ b (U j))
    {B : ℝ} (p : 0 < B) (growth : ∀ᶠ j in atTop, b (U j) ≤ B*((j:ℝ)+1)) :
    (disksAt b).LinearCover c := by
  refine ⟨U,1+B,inj,by positivity,fun j ↦ disksAt_hit (small j),?_⟩
  filter_upwards [growth] with j hj
  have l : 0 ≤ b (U j) := (sq_nonneg _).trans (small j)
  apply (disksAt_area (U j) l).trans
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  nlinarith [show 0 ≤ (j:ℝ) by positivity]

/-- Fix the depth of every component in advance. Each parameter may
have its own constant. This proves coverage for every sequence meeting
the center-distance condition at its assigned depths. -/
@[expose] public def AtDepth (d : ↑components → ℕ) (c : ℂ) : Prop :=
  ∃ (U : ℕ → ↑components) (K : ℝ), (∀ j, d (U j) = j) ∧ 0 < K ∧
    ∀ j, score c (U j) ≤ K*((j:ℝ)+1)

public theorem depth_coverage {d : ↑components → ℕ} {c : ℂ} (h : AtDepth d c) :
    ∃ k : ℕ, (disksAt (fun V ↦ (k:ℝ)*((d V:ℝ)+1))).LinearCover c := by
  obtain ⟨U,K,dep,hK,sm⟩ := h
  obtain ⟨k,hk⟩ := exists_nat_gt K
  refine ⟨k,disksAt_linear U ?_ ?_ (hK.trans hk) ?_⟩
  · intro i j e
    exact (dep i).symm.trans ((congrArg d e).trans (dep j))
  · intro j
    rw [dep j]
    exact (sm j).trans (mul_le_mul_of_nonneg_right hk.le (by positivity))
  · exact Eventually.of_forall fun j ↦ by simp [dep]

public theorem depth_null (d : ↑components → ℕ) : volume {c | AtDepth d c} = 0 := by
  have h : ∀ᵐ c : ℂ ∂volume, ∀ k : ℕ,
      ¬ (disksAt (fun V ↦ (k:ℝ)*((d V:ℝ)+1))).LinearCover c :=
    ae_all_iff.mpr fun k ↦ (disksAt (fun V ↦ (k:ℝ)*((d V:ℝ)+1))).thin_ae.mono
      fun _ h ↦ Neighborhoods.no_linear_cover _ h
  have g : ∀ᵐ c : ℂ ∂volume, ¬ AtDepth d c := by
    filter_upwards [h] with c hc t
    obtain ⟨k,hk⟩ := depth_coverage t
    exact hc k hk
  simpa only [ae_iff,not_not] using g

end
end MandelbrotArea.Periods
