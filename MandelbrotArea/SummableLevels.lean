module

public import MandelbrotArea.DerivativeSeries
public import MandelbrotArea.TargetDepth
public import MandelbrotArea.RealCoverage
import Ray.Koebe.DiskArea
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# What summability forces at genuine renormalizations

For any strictly increasing sequence of restriction periods,
the eighth powers of the available target depths must be
summable. On the real slice summability itself is impossible.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.SummableOrbit
noncomputable section

variable {c p z w : ℂ} {x b : ℕ → ℂ} {X : Set ℂ} {j n : ℕ} {d r : ℝ}

open Renorm Renorm.RealBounds

@[expose] public def Depth (c : ℂ) (n : ℕ) (d : ℝ) :=
  ∃ U V φ ψ, QuadraticLike ((quad c)^[n+1]) U V ∧
    0 ∈ filled ((quad c)^[n+1]) U ∧ Charts c n U V φ ψ ∧
    0 ≤ d ∧ d ≤ 1-‖inclusion φ ψ 0‖

public theorem Depth.cost (a : Depth c n d) (l : dyn c (n+1) ≠ 0) :
    d^8 ≤ 8192 * ‖(dyn c (n+1))⁻¹‖ := by
  obtain ⟨U,V,φ,ψ,u,f,k,p,t⟩ := a
  rw [norm_inv,← div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr l),mul_comm]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p t 8) (norm_nonneg _)).trans
    (k.target_bound (subset_closure.trans u.inside) f u.compact)

public theorem depth_sum (s : Regular c) {q : ℕ → ℕ} (m : StrictMono q)
    {d : ℕ → ℝ} (a : ∀ i, Depth c (q i) (d i)) :
    Summable (fun i ↦ d i^8) := by
  have t : Injective (fun i ↦ q i+1) :=
    fun _ _ v ↦ m.injective (Nat.succ.inj v)
  exact .of_nonneg_of_le (fun _ ↦ by positivity)
    (fun i ↦ (a i).cost (s.no_zero _)) ((s.converges.comp_injective t).mul_left _)

public theorem degenerates (s : Regular c) (p : 0 < d) :
    ∀ᶠ n in atTop, ∀ y, Depth c n y → y < d := by
  have j := s.converges.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
  have t := j.const_mul 8192
  rw [mul_zero] at t
  filter_upwards [t.eventually_lt_const (show 0 < d^8 by positivity)] with i u y r
  exact lt_of_not_ge fun l ↦ u.not_ge
    ((pow_le_pow_left₀ p.le l 8).trans (r.cost (s.no_zero _)))

public theorem real_divergence {t : ℝ} (h : UnboundedLevels (t:ℂ)) :
    ¬Summable (fun i ↦ ‖(dyn (t:ℂ) i)⁻¹‖) ∧ ¬Summable (response (t:ℂ)) := by
  suffices ¬Summable (fun i ↦ ‖(dyn (t:ℂ) i)⁻¹‖) from
    ⟨this,fun s ↦ this (inverse_of_response s)⟩
  intro s
  have w : ∃ᶠ q : ℕ in atTop, HasLevel (t:ℂ) q := h
  obtain ⟨q,l,k⟩ := (w.and_eventually (s.tendsto_atTop_zero.eventually_lt_const
    (show 0 < (1:ℝ)/60 by norm_num))).exists
  have u : Row t q := ⟨h,Or.inr l⟩
  rw [norm_inv,inv_eq_one_div,div_lt_div_iff₀ (norm_pos_iff.mpr (h.infinite.nonzero q))
    (by norm_num : (0:ℝ) < 60)] at k
  linarith [u.multiplier.2]

end
end MandelbrotArea.Periods.SummableOrbit
