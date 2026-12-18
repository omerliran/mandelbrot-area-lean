module

public import MandelbrotArea.Stability
import Ray.Multibrot.Basic
import Ray.Mandelbrot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical returns and trapping disks

An explicit estimate on the divided differences of the last n iterates
implies capture whenever the return is small. In particular any parameter
without a periodic critical point has an eventual exponential lower bound
on the moduli of its critical iterates.
-/

open Filter Set Metric Function
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

@[expose] public def centers := {c : ℂ | ∃ n : ℕ, critical n c = 0}

public lemma zero_start (c : ℂ) (n : ℕ) : (quad c)^[n+1] 0 = critical n c := by
  rw [iterate_succ_apply, critical_eq]
  simp [quad]

public lemma centers_subset : centers ⊆ ⋃ q, test q := by
  rintro c ⟨n,h⟩
  refine mem_iUnion.mpr ⟨n+1,0,(state c 0 _).1.trans ((zero_start c n).trans h),?_⟩
  have e : (orbit c 0 (n+1)).2 = 0 := by
    clear h
    induction n with
    | zero => simp [orbit]
    | succ n ih => rw [orbit]; simp [ih]
  simp [e]

/-- A bound for the divided difference after the first critical step. -/
@[expose] public def FlatReturn (w : ℂ) (n : ℕ) (r : ℝ) :=
  ∀ x : ℂ, ‖x‖ ≤ r → ∀ y : ℂ, ‖y‖ ≤ r →
    4*r * ‖secant w (quad w x) (quad w y) n‖ ≤ 1

public lemma secant_shift (w x y : ℂ) (n : ℕ) :
    secant w x y (n+1) = (x+y)*secant w (quad w x) (quad w y) n := by
  induction n with
  | zero => simp [secant, orbit]
  | succ n ih =>
    rw [secant, ih, secant]
    simp only [(state _ _ _).1, iterate_succ_apply]
    ring

public theorem capture_return {w : ℂ} {n : ℕ} {r : ℝ} (hr : 0 < r)
    (flat : FlatReturn w n r) (small : ‖critical n w‖ ≤ r/2) : w ∈ test (n+1) := by
  have lip (x : ℂ) (hx : x ∈ closedBall 0 r) (y : ℂ) (hy : y ∈ closedBall 0 r) :
      ‖secant w x y (n+1)‖ ≤ 1/2 := by
    rw [mem_closedBall, dist_zero_right] at hx hy
    rw [secant_shift, norm_mul]
    have h := mul_le_mul_of_nonneg_right ((norm_add_le x y).trans (add_le_add hx hy))
      (norm_nonneg (secant w (quad w x) (quad w y) n))
    linarith [flat x hx y hy]
  apply contraction_window le_rfl (by norm_num : (0:ℝ)<1/2) (by norm_num) hr _ lip
  intro x hx
  rw [mem_closedBall]
  apply (dist_triangle _ ((quad w)^[n+1] 0) _).trans
  rw [distance_eq, zero_start, dist_zero_right (critical n w)]
  linarith [mul_le_mul (lip x hx 0 (mem_closedBall_self hr.le)) (mem_closedBall.mp hx)
    dist_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]

private lemma shadow {w : ℂ} (hw : w ∈ M) {x : ℂ} {n : ℕ} (hx : 4*6^n * ‖x‖ ≤ 1)
    {i : ℕ} (hi : i ≤ n) :
    ‖(orbit w (quad w x) i).1 - critical i w‖ ≤ 6^i * ‖x‖ := by
  have b {j : ℕ} (hj : j ≤ n) : (6:ℝ)^j * ‖x‖ ≤ 1 := by
    have l := mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by norm_num : (1:ℝ) ≤ 6) hj) (norm_nonneg x)
    nlinarith
  induction i with
  | zero =>
    have u := b (Nat.zero_le n)
    simp only [pow_zero, one_mul] at u
    simp [orbit, critical, quad, norm_pow]
    nlinarith [norm_nonneg x]
  | succ i ih =>
    have le := Nat.le_of_succ_le hi
    have h := ih le
    have u := h.trans (b le)
    let z := (orbit w (quad w x) i).1
    have zz : ‖z‖ ≤ 3 := by
      linarith [norm_sub_norm_le z (critical i w), critical_bound hw i]
    change ‖quad w z - (critical i w ^ 2+w)‖ ≤ _
    rw [show quad w z - (critical i w ^ 2+w) =
      (z+critical i w)*(z-critical i w) by unfold quad; ring, norm_mul,
      pow_succ', mul_assoc]
    exact mul_le_mul ((norm_add_le _ _).trans (by linarith [critical_bound hw i]))
      h (norm_nonneg _) (by norm_num)

public lemma flat_small {w : ℂ} (hw : w ∈ M) (n : ℕ) :
    FlatReturn w n (1 / (4*6^n)) := by
  intro x hx y hy
  have b {z : ℂ} (hz : ‖z‖ ≤ 1/(4*6^n)) {i : ℕ} (hi : i ≤ n) :
      ‖(orbit w (quad w z) i).1‖ ≤ 3 := by
    rw [le_div_iff₀ (by positivity),mul_comm] at hz
    have h := shadow hw hz hi
    have le := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6) hi) (norm_nonneg z)
    linarith [norm_sub_norm_le (orbit w (quad w z) i).1 (critical i w), critical_bound hw i]
  have h (i : ℕ) (hi : i ≤ n) : ‖secant w (quad w x) (quad w y) i‖ ≤ 6^i := by
    induction i with
    | zero => simp [secant]
    | succ i ih =>
      have l := Nat.le_of_succ_le hi
      rw [secant, norm_mul, pow_succ']
      exact mul_le_mul ((norm_add_le _ _).trans (by linarith [b hx l,b hy l])) (ih l)
        (norm_nonneg _) (by norm_num)
  apply (mul_le_mul_of_nonneg_left (h n le_rfl) (by positivity : (0:ℝ) ≤ 4*(1/(4*6^n)))).trans
  field_simp
  exact le_rfl

public theorem return_lower {w : ℂ} (hw : w ∈ exceptional) (n : ℕ) :
    1 / (4*6^n) / 2 < ‖critical n w‖ := by
  by_contra! h
  exact hw.2 (mem_iUnion.mpr ⟨_, capture_return (by positivity) (flat_small hw.1 n) h⟩)

public lemma escape_large {w : ℂ} (hw : w ∉ M) :
    Tendsto (fun n ↦ ‖critical n w‖) atTop atTop := by
  rw [M_eq_multibrot, ← mandelbrot_eq_multibrot] at hw
  simp only [critical_eq]
  exact not_not.mp hw

private lemma separated {c : ℂ} (hc : c ∈ ⋃ q, test q) (ne : c ∉ centers) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, r < ‖critical n c‖ := by
  obtain ⟨q,hq⟩ := mem_iUnion.mp hc
  obtain ⟨p,hp⟩ := mem_test.mp hq
  let S := (fun i ↦ (quad c)^[i] p) '' Iio q
  have away : (0:ℂ) ∈ Sᶜ := by
    rintro ⟨i,_,hi⟩
    have h : (quad c)^[q] 0 = 0 := by
      rw [← hi, ← iterate_add_apply, Nat.add_comm, iterate_add_apply, hp.fix]
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero hp.pos.ne'
    rw [e, zero_start] at h
    exact ne ⟨n,h⟩
  have closed : IsClosed S := ((finite_Iio q).image _).isClosed
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (closed.isOpen_compl.mem_nhds away)
  have inside (i : ℕ) (hi : i < q) : (quad c)^[i] p ∈ (closedBall 0 r)ᶜ :=
    fun h ↦ hsub h ⟨i,hi,rfl⟩
  refine ⟨r,hr,?_⟩
  simpa [critical_eq] using hp.captured isClosed_closedBall.isOpen_compl inside

public theorem eventual_lower {c : ℂ} (ne : c ∉ centers) :
    ∀ᶠ n : ℕ in atTop, (1/8:ℝ)^(n+1) ≤ ‖critical n c‖ := by
  have dec := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8)
    (by norm_num)
  by_cases hc : c ∈ M
  · by_cases ht : c ∈ ⋃ q, test q
    · obtain ⟨r,hr,h⟩ := separated ht ne
      filter_upwards [h, (dec.comp (tendsto_add_atTop_nat 1)).eventually_lt_const hr]
        with n hn hp using (lt_trans hp hn).le
    · filter_upwards with n
      apply le_trans _ (return_lower ⟨hc,ht⟩ n).le
      rw [div_pow, one_pow, pow_succ]
      have le := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6) (by norm_num : (6:ℝ) ≤ 8) n
      field_simp
      linarith
  · filter_upwards [(escape_large hc).eventually (eventually_ge_atTop 1)] with n hn
    exact (pow_le_one₀ (by norm_num) (by norm_num)).trans hn

end
end MandelbrotArea.Periods
