module

public import KB.RateLiftCost
public import KB.RateLanding

/-!
# The scaled critical values and the two target disks

In central units the return value and its reflection are both
uniformly separated from every earlier critical mark. The same
finite disk-chain bound works for every level.
-/

@[expose] public section
noncomputable section
open Set Metric Function Filter MeasureTheory
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c)

def rad (n : ℕ) := diam (P.X n 0)

theorem rad_pos (n : ℕ) : 0 < P.rad n := P.size n 0

theorem rad_ne (n : ℕ) : (P.rad n : ℂ) ≠ 0 := by
  exact_mod_cast (P.rad_pos n).ne'

def endpoint (n : ℕ) := x c (P.p n) / (P.rad n : ℂ)

def earlier (n : ℕ) := (fun w : ℂ => w / (P.rad n : ℂ)) '' marks c (P.p n)

def clearance := min (min P.δ (P.δ / P.A)) (P.reflectionFactor * (P.δ / P.A))

theorem clearance_pos : 0 < P.clearance :=
  lt_min (lt_min P.pos (div_pos P.pos (zero_lt_one.trans_le P.one))) (mul_pos P.reflectionFactor_pos (div_pos P.pos (zero_lt_one.trans_le P.one)))

theorem endpoint_size (n : ℕ) :
    P.δ / P.A ≤ ‖P.endpoint n‖ ∧ ‖P.endpoint n‖ ≤ 1 := by
  rw [endpoint, norm_div, Complex.norm_real, Real.norm_of_nonneg (P.rad_pos n).le,
    le_div_iff₀ (P.rad_pos n), div_le_iff₀ (P.rad_pos n), one_mul]
  exact P.x_period_bounds n

theorem earlier_zero (n : ℕ) : 0 ∈ P.earlier n :=
  ⟨0, ⟨⟨0, P.positive_period n⟩, x_zero c⟩, zero_div _⟩

theorem earlier_ne (n : ℕ) : (P.earlier n).Nonempty := ⟨_, P.earlier_zero n⟩

theorem earlier_closed (n : ℕ) : IsClosed (P.earlier n) :=
  ((finite_range _).image _).isClosed

theorem earlier_chains : UniformDustChains P.earlier := by
  refine P.scaled_uniformDustChains (E := fun n => marks c (P.p n)) P.rad_pos ?_
  rintro n _ ⟨i, rfl⟩
  exact subset_closure (mem_range_self i.val)

theorem earlier_left (n : ℕ) :
    P.clearance ≤ infDist (P.endpoint n) (P.earlier n) := by
  apply (le_infDist (P.earlier_ne n)).mpr
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  simp only [endpoint, rad, P.scaled_dist, le_div_iff₀ (P.size n 0), dist_eq_norm]
  have hx := P.mem n (P.p n)
  rw [P.inv_phase_central (dvd_refl _)] at hx
  by_cases he : i.val = 0
  · rw [he, x_zero, sub_zero]
    exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _))
      diam_nonneg).trans (P.x_period_bounds n).1
  have hs := P.sep n 0 i.val (by rw [Nat.zero_mod, Nat.mod_eq_of_lt i.isLt]; exact Ne.symm he)
    _ hx _ (P.mem n i.val)
  exact (mul_le_mul ((min_le_left _ _).trans (min_le_left _ _)) (le_max_left _ _) diam_nonneg P.pos.le).trans hs

theorem earlier_right (n : ℕ) :
    P.clearance ≤ infDist (-P.endpoint n) (P.earlier n) := by
  apply (le_infDist (P.earlier_ne n)).mpr
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  simp only [endpoint, rad, ← neg_div, P.scaled_dist, le_div_iff₀ (P.size n 0), dist_eq_norm]
  have h := P.reflected_clearance (subset_closure (mem_range_self (P.p n)))
    (subset_closure (mem_range_self i.val))
  refine le_trans ?_ h
  calc
    _ ≤ P.reflectionFactor * (P.δ / P.A) * diam (P.X n 0) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) diam_nonneg
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                  (P.x_period_bounds n).1 P.reflectionFactor_pos.le

theorem endpoint_chains :
    ∃ N : ℕ, ∀ n : ℕ, ∃ C : DiskChain,
      C.Fits (P.earlier n) (P.endpoint n) (-P.endpoint n) ∧
      C.n ≤ N ∧ 1 ≤ (N : ℝ) * C.r := by
  refine exists_uniform_diskChain (B := 1) P.clearance_pos P.earlier_ne P.earlier_closed
    P.earlier_chains (fun n => ?_) (fun n => (P.endpoint_size n).2)
    (fun n => ?_) P.earlier_left P.earlier_right
  · exact (infDist_le_dist_of_mem (P.earlier_zero n)).trans (by simp)
  · simpa using (P.endpoint_size n).2

end MandelbrotArea.Kurik.Rate.Phases
