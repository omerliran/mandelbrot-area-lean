module

public import MandelbrotArea.PeriodicPacking
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Summability outside the closed critical orbit

A local test near each boundary point uses a common escaping band
for all sufficiently large periods.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm Renorm.Julia Renorm.Expansion Renorm.Envelope
variable {x y u : ℂ} {R r δ a₀ b t B : ℝ} {S T U V : Set ℂ}

open scoped Classical

public theorem nearby_mass (s : c ∈ M) (e : y ∉ orbitSet c) (h : y ∉ interior (body c)) :
    ∃ r : ℝ, 0 < r ∧ Summable (localMass c (ball y r)) := by
  obtain ⟨R,p,j⟩ := Metric.isOpen_iff.mp (show IsOpen (orbitSet c)ᶜ from
    (isClosed_closure (s:=range (point c 0))).isOpen_compl) y e
  have d : misses c y R := by
    intro i t
    exact j t (subset_closure ⟨i+1,zero_start c i⟩)
  let r := R/512
  have k : 0 < r := by unfold r; positivity
  obtain ⟨u,z,v⟩ : ∃ u ∈ ball y r, u ∉ body c := by
    by_contra! b
    exact h (mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds y k) b))
  have l := mem_ball.mp z
  have a : Large c y := (transport p d (show dist u y < R/4 by unfold r at l; linarith)).mpr
    ((Recurrence.region s).large s v)
  obtain ⟨a₀,b,H,t⟩ := band_at s v
  obtain ⟨δ,o,w⟩ := Metric.mem_nhds_iff.mp t
  let ε := min (1/128) (δ/(R/2))
  have g : 0 < ε := by unfold ε; positivity
  have q : (R/2)*ε ≤ δ :=
    (mul_comm _ _).trans_le ((le_div_iff₀ (half_pos p)).mp (min_le_right _ _))
  have u₁ (z) (b : z ∈ ball y r) : misses c z (R/2) ∧ dist u z ≤ (R/2)/128 := by
    have h₁ := mem_ball.mp b
    unfold r at h₁ l
    constructor
    · intro i m
      exact d i (mem_ball.mpr ((dist_triangle _ _ _).trans_lt (by linarith [mem_ball.mp m])))
    · rw [dist_comm z y] at h₁
      linarith [dist_triangle u y z]
  let A := ((ε*(R/2)/64)^2 * π)
  have x : 0 < A := by unfold A; positivity
  refine ⟨r,k,Summable.of_norm_bounded_eventually_nat (H.area_series.div_const A) ?_⟩
  filter_upwards [eventually_gt_atTop 0,carry p d a (by norm_num : (0:ℝ) < 4)] with m i M
  rw [Real.norm_of_nonneg (local_nn _ _ _),le_div_iff₀ x]
  refine band_bound H (half_pos p) g (min_le_left _ _) (fun _ b ↦ w (ball_subset_ball q b)) u₁ i ?_
  intro z f b
  apply M
  rw [(fixed_iff i).mp f]
  exact (mem_ball.mp b).trans (by unfold r; linarith)

public lemma fixed_boundary (s : c ∈ M) (h : Repelling c) (p : 0 < m) (v : z ∈ fixed c m) :
    z ∈ frontier (body c) := by
  have d : point c z m = z := (fixed_iff p).mp v
  have t := value_iter c z m
  rw [d] at t
  refine ⟨subset_closure ((body_iff s).mpr ?_),Separation.boundary d (repels h p v)⟩
  have a := value_pos c z
  have b : 2 ≤ 2^m := le_self_pow₀ (by decide) p.ne'
  have u := pow_le_pow_of_le_one a.le (value_le c z) b
  nlinarith [value_le c z]

end
end MandelbrotArea.Periods.Susceptibility
