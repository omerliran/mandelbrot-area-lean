module

public import MandelbrotArea.Attracting
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-!
# Uniqueness of an attracting cycle

The critical orbit enters every sufficiently small neighborhood of the
entire cycle permanently. This prevents counting a parameter twice in an
area calculation made with different periodic points.
-/

open Metric Set Filter Function
open scoped Topology

namespace MandelbrotArea

/-- The indicated iterate fixes p with multiplier of norm less than one.
The period q is allowed to be a multiple of the least period. -/
public structure Attracts (c p : ℂ) (q : ℕ) : Prop where
  pos : 0 < q
  fix : (quad c)^[q] p = p
  derivative : ∃ μ : ℂ, HasDerivAt ((quad c)^[q]) μ p ∧ ‖μ‖ < 1

namespace Attracts

variable {c p y : ℂ} {q m : ℕ}

public lemma mem (h : Attracts c p q) : c ∈ M := by
  obtain ⟨μ, hd, hμ⟩ := h.derivative
  exact mem_of_attracting h.pos h.fix hd hμ

private lemma cont (c : ℂ) (n : ℕ) : Continuous ((quad c)^[n]) :=
  (show Continuous (quad c) from continuous_iff_continuousAt.mpr
    fun z ↦ (quad_deriv c z).continuousAt).iterate n

/-- Returns arbitrarily late, even when the critical point is preperiodic. -/
private lemma late (h : Attracts c p q) {s : Set ℂ} (hs : s ∈ 𝓝 p) (N : ℕ) :
    ∃ n ≥ N, (quad c)^[n] c ∈ s := by
  have he : (quad c)^[q*N] p = p := by rw [iterate_mul, iterate_fixed h.fix]
  have hn : (quad c)^[q*N] ⁻¹' s ∈ 𝓝 p :=
    (cont c (q*N)).continuousAt.preimage_mem_nhds (by rwa [he])
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨μ, hd, hμ⟩ := h.derivative
  obtain ⟨n, en⟩ := critical_approach h.fix hd hμ hr
  refine ⟨q*N+n, (Nat.le_mul_of_pos_left N h.pos).trans (Nat.le_add_right _ _), ?_⟩
  rw [iterate_add_apply]
  exact sub en

private lemma traps (h : Attracts c p q) :
    ∀ᶠ z in 𝓝 p, dist ((quad c)^[q] z) p ≤ dist z p := by
  obtain ⟨μ, hd, hμ⟩ := h.derivative
  have e := hd.tendsto_slope.norm.eventually (gt_mem_nhds hμ)
  filter_upwards [eventually_nhdsWithin_iff.mp e] with z hz
  by_cases eq : z = p
  · simp [eq, h.fix]
  · specialize hz eq
    rw [slope_def_field, norm_div, div_lt_one (norm_sub_pos_iff.mpr eq), h.fix] at hz
    simpa [dist_eq_norm] using hz.le

public lemma captured (h : Attracts c p q) {s : Set ℂ} (hs : IsOpen s)
    (inside : ∀ i < q, (quad c)^[i] p ∈ s) :
    ∀ᶠ n : ℕ in atTop, (quad c)^[n] c ∈ s := by
  have steps : ∀ᶠ z in 𝓝 p, ∀ i ∈ Iio q, (quad c)^[i] z ∈ s := by
    rw [eventually_all_finite (finite_Iio q)]
    exact fun i hi ↦ (cont c i).continuousAt.eventually (hs.eventually_mem (inside i hi))
  obtain ⟨r, hr, good⟩ := Metric.eventually_nhds_iff.mp (h.traps.and steps)
  obtain ⟨N, _, hit⟩ := h.late (ball_mem_nhds p hr) 0
  have bound (k : ℕ) : dist (((quad c)^[q])^[k] ((quad c)^[N] c)) p < r := by
    induction k with
    | zero => exact hit
    | succ k ih =>
      rw [iterate_succ_apply']
      exact lt_of_le_of_lt (good ih).1 ih
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [iterate_add_apply]
  have e : (quad c)^[j] = (quad c)^[j%q] ∘ ((quad c)^[q])^[j/q] := by
    rw [← iterate_mul, ← iterate_add, Nat.mod_add_div]
  rw [e, comp_apply]
  exact (good (bound (j/q))).2 _ (Nat.mod_lt j h.pos)

/-- Any two attracting periodic points for a fixed parameter lie on the same orbit. -/
public theorem same_orbit (h : Attracts c p q) (hy : Attracts c y m) :
    ∃ i < q, (quad c)^[i] p = y := by
  by_contra! hn
  let S := (fun i ↦ (quad c)^[i] p) '' Iio q
  have out : y ∈ Sᶜ := by
    rintro ⟨i, hi, e⟩
    exact hn i hi e
  have closed : IsClosed S := ((finite_Iio q).image _).isClosed
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds out)
  have far (i : ℕ) (hi : i < q) : (quad c)^[i] p ∈ (closedBall y (r/2))ᶜ := by
    intro hmem
    exact sub (closedBall_subset_ball (half_lt_self hr) hmem) ⟨i, hi, rfl⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.captured isClosed_closedBall.isOpen_compl far)
  obtain ⟨n, hn, hit⟩ := hy.late (closedBall_mem_nhds y (half_pos hr)) N
  exact hN n hn hit

/-- Each period of the first point is a period of the second. -/
public theorem fixes (h : Attracts c p q) (hy : Attracts c y m) :
    (quad c)^[q] y = y := by
  obtain ⟨i, _, rfl⟩ := h.same_orbit hy
  rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, h.fix]

end Attracts
end MandelbrotArea
