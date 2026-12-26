module

public import MandelbrotArea.ClosedChartBasic

/-!
# A closed chart for the full preimage under squaring
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {f : ℂ → ℂ} {K : Set ℂ}

/-- Taking the square root of the divided difference on the enlarged
disk gives an odd chart that covers both sheets up to the boundary. -/
public theorem ClosedChart.square (d : ClosedChart f K) (c : f 0 = 0) :
    ∃ g, ClosedChart g (squarePre K) ∧ g 0 = 0 ∧
      ∀ z ∈ closedBall (0:ℂ) 1, (g z)^2 = f (z^2) := by
  obtain ⟨r, hr, a, i⟩ := d.extend
  have center : (0:ℂ) ∈ ball 0 r := mem_ball_self (zero_lt_one.trans hr)
  have reg : AnalyticOnNhd ℂ (dslope f 0) (ball 0 r) := fun z h => (a z h).dslope
  have factor (z : ℂ) : z * dslope f 0 z = f z := by
    simpa [c, smul_eq_mul] using sub_smul_dslope f 0 z
  have nz (z : ℂ) (h : z ∈ ball 0 r) : dslope f 0 z ≠ 0 := by
    by_cases e : z = 0
    · rw [e, dslope_same]
      exact i.deriv_ne_zero isOpen_ball center (a _ center)
    intro zero
    have eq := factor z
    rw [zero, mul_zero] at eq
    exact e (i h center (eq.symm.trans c.symm))
  obtain ⟨b, an, _, root⟩ := reg.exists_root nz (by decide : 2 ≠ 0)
  let g := fun z : ℂ => z * b (z^2)
  have large : 1 < Real.sqrt r := (Real.lt_sqrt zero_le_one).mpr (by simpa using hr)
  have inside {z : ℂ} (h : z ∈ ball 0 (Real.sqrt r)) : z^2 ∈ ball (0:ℂ) r := by
    rw [mem_ball_zero_iff, norm_pow]
    exact (Real.lt_sqrt (norm_nonneg _)).mp (mem_ball_zero_iff.mp h)
  have eq (z : ℂ) (h : z ∈ ball 0 (Real.sqrt r)) : (g z)^2 = f (z^2) := by
    rw [show g z = _ from rfl, mul_pow, ← root _ (inside h), factor]
  have closed (z : ℂ) (h : z ∈ closedBall (0:ℂ) 1) : (g z)^2 = f (z^2) :=
    eq z (closedBall_subset_ball large h)
  refine ⟨g, ⟨⟨Real.sqrt r, large, ?_, ?_⟩, ?_⟩, by simp [g], closed⟩
  · exact fun z h => analyticAt_id.mul
      ((an _ (inside h)).comp_of_eq (analyticAt_id.fun_pow 2) rfl)
  · intro x hx y hy e
    have same : x^2 = y^2 := i (inside hx) (inside hy)
      ((eq _ hx).symm.trans (by rw [e, eq _ hy]))
    have nonzero : b (y^2) ≠ 0 := by
      intro zero
      apply nz _ (inside hy)
      rw [root _ (inside hy), zero, zero_pow (by decide : 2 ≠ 0)]
    unfold g at e
    rw [same] at e
    exact mul_right_cancel₀ nonzero e
  · rw [← d.image]
    apply Subset.antisymm
    · rintro _ ⟨z, h, rfl⟩
      refine ⟨z^2, ?_, (closed z h).symm⟩
      rw [mem_closedBall_zero_iff, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp h)
    rintro w ⟨y, h, e⟩
    obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (by decide : 0 < 2)
    have hx : x ∈ closedBall (0:ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_pow] at h
      exact mem_closedBall_zero_iff.mpr
        ((sq_le_sq₀ (norm_nonneg x) zero_le_one).mp (by simpa using h))
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((closed x hx).trans e) with k | k
    · exact ⟨x, hx, k⟩
    have odd : g (-x) = -g x := by simp [g]
    exact ⟨-x, by simpa using hx, by rw [odd, k, neg_neg]⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
