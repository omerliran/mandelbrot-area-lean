module

public import MandelbrotArea.PhaseArea
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An area estimate for all the marked inverse disks

The first Taylor coefficient yields an area lower bound in each
chart. Both signs of each precritical image count.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

open MeasureTheory
variable {φ ψ : ℂ → ℂ} {i j : ℕ}

namespace Cover
variable (a : Cover c p n U V φ ψ)
include a

public lemma finite (l : i ≤ n) : volume (piece c n U ψ i) ≠ ⊤ :=
  measure_ne_top_of_subset (a.inside l) measure_closedBall_lt_top.ne

public lemma budget :
    ∑ i ∈ Finset.range (n+1), volume.real (piece c n U ψ i) ≤ volume.real (trappedSet c) := by
  let w := piece c n U ψ
  have d : (↑(Finset.range (n+1)) : Set ℕ).PairwiseDisjoint w := by
    intro i hi j hj e
    rcases lt_or_gt_of_ne e with v|v
    · exact a.separate v (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    · exact (a.separate v (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).symm
  have t : (⋃ i ∈ Finset.range (n+1), w i) ⊆ trappedSet c :=
    iUnion₂_subset fun _ k ↦ a.trapped (Nat.le_of_lt_succ (Finset.mem_range.mp k))
  have l := measureReal_mono (μ := volume) t (trapped_compact c).measure_lt_top.ne
  rw [measureReal_biUnion_finset d
    (fun _ k ↦ a.measurable_piece (Nat.le_of_lt_succ (Finset.mem_range.mp k)))
    (fun _ k ↦ a.finite (Nat.le_of_lt_succ (Finset.mem_range.mp k)))] at l
  exact l

omit a in
public lemma first (b : AnalyticOnNhd ℂ f disk) (i : InjOn f disk) (l : volume (f '' disk) ≠ ⊤) :
    π*‖deriv f 0‖^2 ≤ volume.real (f '' disk) := by
  have h := hasSum_volume_image_ball_one b i l
  have t := h.summable.le_tsum 1 (fun _ _ ↦ by positivity)
  rw [h.tsum_eq] at t
  simpa [disk,iteratedDeriv_one] using t

public lemma middle (l : i < n) :
    2*π*‖deriv φ 0‖^4*‖dyn c i‖^2 ≤ volume.real (piece c n U ψ i) := by
  have t := a.finite l.le
  simp only [piece,l.ne,↓reduceIte] at t ⊢
  have u := measure_ne_top_of_subset subset_union_left t
  have v := measure_ne_top_of_subset subset_union_right t
  obtain ⟨m,j⟩ := a.mirror l.le
  rw [measureReal_union (a.mirror_empty l) (measurable m j) u v]
  have k := add_le_add
    (first (a.toCharts.track_analytic _) (a.toCharts.track_inj l.le) u) (first m j v)
  rw [deriv.neg,norm_neg,a.toCharts.track_deriv,
    mul_left_cancel₀ a.toCharts.nonzero (a.toCharts.tail_deriv.trans a.toCharts.derivative),
    norm_mul,norm_pow] at k
  linarith

public lemma last : π*‖deriv φ 0‖^2 ≤ volume.real (piece c n U ψ n) := by
  have t := a.finite le_rfl
  simp only [piece,↓reduceIte,← a.source.bij.image_eq] at t ⊢
  exact first a.source.analytic a.source.bij.injOn t

public theorem packing :
    2*‖deriv φ 0‖^4*(∑ i ∈ Finset.range n, ‖dyn c i‖^2) + ‖deriv φ 0‖^2 ≤ volume.real (trappedSet c)/π := by
  have t := a.budget
  rw [Finset.sum_range_succ] at t
  have u := Finset.sum_le_sum (s := Finset.range n) (fun i hi ↦ a.middle (Finset.mem_range.mp hi))
  rw [← Finset.mul_sum] at u
  rw [le_div_iff₀ Real.pi_pos]
  linarith [a.last]

end Cover

end
end MandelbrotArea.Periods.ReturnJet
