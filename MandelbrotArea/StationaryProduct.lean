module

public import MandelbrotArea.StationaryNoRotation
public import MandelbrotArea.StationaryPeriodicEnd
public import MandelbrotArea.StationaryEquivariant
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
# Exclusion under the product and growth estimates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section
namespace Focus

/-- Once transport and the product identity are known, the rotation and
translation cases both give a contradiction. Growth is needed only
when the limiting marks are the integers. -/
public theorem product_impossible {ι : Type} {A : ι → Focus} {U : Ultrafilter ι}
    {v q : ℂ → ℂ} (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (conv : TendstoLocallyUniformlyOn (fun i ↦ (A i).v) v (U : Filter ι) univ)
    (an : Differentiable ℂ v) (aq : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (tr : ∀ k : ι → ℕ, (∀ᶠ i in (U : Filter ι), k i < (A i).p) →
      TendstoLocallyUniformlyOn (fun i ↦ pull (A i).Q ((A i).Y (k i))) q
        (U : Filter ι) (E A U)ᶜ)
    (prod : ∀ x ∈ (E A U)ᶜ, (v x)^2 * q x = 1)
    (growth : E A U = range (fun m : ℤ ↦ (m:ℂ)) →
      ∃ C : ℝ, ∀ z : ℂ, 1 ≤ |z.im| → ‖q z‖ ≤ C * (1 + ‖z‖)^3) : False := by
  have equiv {k : ι → ℕ} {a b : ℂ} (t : Track A (U : Filter ι) k a b) :=
    equivariant mu conv an t
  have only : Translations A U := product_translations mu equiv prod
  obtain ⟨marks,per⟩ := only.classify mu an (v_marks conv an (zero_mem_E A U)).2 equiv
  have em (m : ℤ) : (m:ℂ) ∈ E A U := marks.symm ▸ (mem_range_self (f := fun n : ℤ ↦ (n:ℂ)) m)
  refine periodic_end mu conv an marks per ?_
    (fun m ↦ (v_marks conv an (em m)).2) ?_ aq prod tr
  · intro z
    constructor
    · intro h
      by_contra n
      have m : z ∉ E A U := by
        rw [marks]
        exact fun ⟨j,s⟩ ↦ n ⟨j,s.symm⟩
      have t := prod z m
      rw [h,zero_pow (by decide : 2 ≠ 0),zero_mul] at t
      exact zero_ne_one t
    · rintro ⟨j,rfl⟩
      exact (v_marks conv an (em j)).1
  obtain ⟨C,b⟩ := growth marks
  refine ⟨C,fun z h ↦ ?_⟩
  have m : z ∉ E A U := by
    rw [marks]
    rintro ⟨j,rfl⟩
    simp at h
    exact (by norm_num : ¬(1:ℝ) ≤ 0) h
  have t := congrArg norm (prod z m)
  rw [norm_one,norm_mul,norm_pow] at t
  rw [norm_div,norm_one,div_pow,one_pow]
  have p : 0 < ‖v z‖^2 := lt_of_le_of_ne (sq_nonneg _) (fun d ↦ by rw [← d,zero_mul] at t; exact zero_ne_one t)
  exact ((div_eq_iff p.ne').mpr (by rw [mul_comm,t]) : 1/‖v z‖^2 = ‖q z‖).trans_le (b z h)

end Focus

end
end MandelbrotArea.Periods.Stationary
