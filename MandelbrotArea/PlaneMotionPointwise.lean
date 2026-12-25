module

public import MandelbrotArea.PlaneMotionTriple
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Choose

/-!
# From disk area to Lipschitz control centered at almost every point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Motion

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}
public lemma local_quadratic [IsLocallyFiniteMeasure μ] :
    ∀ᵐ x ∂volume, ∃ K > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), μ.real (closedBall x r) ≤ K * r^2 := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ volume,μ.rnDeriv_lt_top volume]
    with x h e
  let A := (μ.rnDeriv volume x).toReal
  have p : 0 ≤ A := ENNReal.toReal_nonneg
  have t := (ENNReal.tendsto_toReal e.ne).comp h
  refine ⟨(A+1)*π,by positivity,?_⟩
  filter_upwards [t.eventually_lt_const (show A < A+1 by linarith),
    self_mem_nhdsWithin] with r b i
  have j : 0 < r := i
  change (μ (closedBall x r) / volume (closedBall x r)).toReal < A+1 at b
  rw [ENNReal.toReal_div,Complex.volume_closedBall,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal j.le,ENNReal.coe_toReal,NNReal.coe_real_pi,
    div_lt_iff₀ (by positivity)] at b
  unfold Measure.real
  exact b.le.trans_eq (by ring)

/-- The bound is centered on a point of the set, but the second
point need not belong to the set. -/
@[expose] public def Piece (f : ℂ → ℂ) (n : ℕ) : Set ℂ :=
  {x | ‖f x‖ ≤ n ∧ ∀ y, min 1 (dist (f x) (f y)) ≤ n * dist x y}

public lemma piece_closed (h : Continuous f) (n : ℕ) : IsClosed (Piece f n) := by
  have j : Piece f n = {x | ‖f x‖ ≤ n} ∩
      ⋂ y, {x | min 1 (dist (f x) (f y)) ≤ n * dist x y} := by
    ext x
    simp [Piece]
  rw [j]
  exact (isClosed_le h.norm continuous_const).inter (isClosed_iInter (fun _ ↦
    isClosed_le (continuous_const.min (h.dist continuous_const))
      (continuous_const.mul (continuous_id.dist continuous_const))))

public lemma Piece.small (h : x ∈ Piece f n) (s : n * dist x y < 1) :
    dist (f x) (f y) ≤ n * dist x y :=
  (min_le_iff.mp (h.2 y)).resolve_left (not_le.mpr s)

public lemma piece_lipschitz (f : ℂ → ℂ) (n : ℕ) :
    LipschitzOnWith ⟨n + 2*(n:ℝ)^2,by positivity⟩ f (Piece f n) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x h y j
  change dist (f x) (f y) ≤ ((n:ℝ)+2*(n:ℝ)^2) * dist x y
  by_cases k : (n:ℝ) * dist x y < 1
  · exact (Piece.small h k).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) dist_nonneg)
  have l := (dist_le_norm_add_norm (f x) (f y)).trans (add_le_add h.1 j.1)
  calc
    _ ≤ (n:ℝ) + n := l
    _ ≤ (n+n:ℝ)*(n*dist x y) := le_mul_of_one_le_right (by positivity) (le_of_not_gt k)
    _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (dist_nonneg (x:=x) (y:=y))]

public lemma SquareBound.pieces [IsLocallyFiniteMeasure μ] (h : SquareBound f μ C) :
    ∀ᵐ x ∂volume, ∃ n, x ∈ Piece f n := by
  filter_upwards [local_quadratic (μ:=μ)] with x g
  obtain ⟨K,p,v⟩ := g
  obtain ⟨δ,q,t⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp v)
  obtain ⟨n,m⟩ := exists_nat_gt (max ‖f x‖ (max (Real.sqrt (C*K)) (1/δ)))
  have r := max_lt_iff.mp m
  obtain ⟨a,b⟩ := max_lt_iff.mp r.2
  refine ⟨n,r.1.le,fun y ↦ ?_⟩
  rcases eq_or_ne x y with l|l
  · subst y
    simp
  by_cases w : dist x y < δ
  · have j : dist x y ∈ ball (0:ℝ) δ := by
      rwa [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
    have e := (h.2 x y).trans (mul_le_mul_of_nonneg_left (t j (dist_pos.mpr l)) h.1.le)
    refine (min_le_right _ _).trans ?_
    have o : C*K ≤ (n:ℝ)^2 := by
      exact (Real.sqrt_le_iff.mp a.le).2
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact e.trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right o (sq_nonneg _)))
  exact (min_le_left _ _).trans (((div_lt_iff₀ q).mp b).le.trans
    (mul_le_mul_of_nonneg_left (not_lt.mp w) (by positivity)))

end Motion
end
end MandelbrotArea.Periods.Parapuzzle
