module

public import MandelbrotArea.Density
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Persistence and uniform capture near an attracting parameter

The divided difference of an iterate is a polynomial even on the
diagonal. Controlling it near an attracting periodic point gives a
single contracting disk that works for all nearby parameters.
-/

open Metric Filter Set Function MeasureTheory
open scoped Topology NNReal

namespace MandelbrotArea.Periods
noncomputable section

@[expose] public def secant (c x y : ℂ) : ℕ → ℂ
  | 0 => 1
  | q+1 => ((orbit c x q).1 + (orbit c y q).1) * secant c x y q

public lemma secant_diag (c x : ℂ) (q : ℕ) : secant c x x q = (orbit c x q).2 := by
  induction q with
  | zero => rfl
  | succ n ih => simp only [secant, orbit, ih, two_mul]

public lemma distance_eq (c x y : ℂ) (q : ℕ) :
    dist ((quad c)^[q] x) ((quad c)^[q] y) = ‖secant c x y q‖ * dist x y := by
  have e : (quad c)^[q] x - (quad c)^[q] y = secant c x y q * (x-y) := by
    induction q with
    | zero => simp [secant]
    | succ n ih =>
      rw [secant, iterate_succ_apply', iterate_succ_apply', (state _ _ _).1,
        (state _ _ _).1, mul_assoc, ← ih]
      unfold quad
      ring
  rw [dist_eq_norm, e, norm_mul, dist_eq_norm]

public lemma continuous_secant (q : ℕ) :
    Continuous (fun w : ℂ × ℂ × ℂ ↦ secant w.1 w.2.1 w.2.2 q) := by
  induction q with
  | zero => exact continuous_const
  | succ n ih =>
    have h := (continuous_orbit n).fst
    exact ((h.comp (continuous_fst.prodMk continuous_snd.fst)).add
      (h.comp (continuous_fst.prodMk continuous_snd.snd))).mul ih

/-- A disk about p traps the q-th iterate for a whole parameter
neighborhood. The same k bounds every divided difference on the disk. -/
public lemma trapping_disk {a p : ℂ} {q : ℕ} {b : ℝ} (hb : b ≤ 1)
    (hp : (orbit a p q).1 = p) (hm : ‖(orbit a p q).2‖ < b) :
    ∃ k : ℝ, 0 < k ∧ k < b ∧ ∃ r : ℝ, 0 < r ∧ ∀ᶠ c in 𝓝 a,
      MapsTo ((quad c)^[q]) (closedBall p r) (closedBall p r) ∧
      ∀ x ∈ closedBall p r, ∀ y ∈ closedBall p r, ‖secant c x y q‖ ≤ k := by
  obtain ⟨k, hmk, hkb⟩ := exists_between hm
  have hk := (norm_nonneg _).trans_lt hmk
  have nb : ∀ᶠ w : ℂ × ℂ × ℂ in 𝓝 (a,p,p), ‖secant w.1 w.2.1 w.2.2 q‖ < k :=
    (continuous_secant q).norm.continuousAt.eventually
      (gt_mem_nhds (by simpa only [secant_diag] using hmk))
  obtain ⟨r, hr, near⟩ := nhds_basis_closedBall.eventually_iff.mp nb
  refine ⟨k, hk, hkb, r, hr, ?_⟩
  have cont : Continuous (fun c : ℂ ↦ (orbit c p q).1) :=
    (continuous_orbit q).fst.comp (continuous_id.prodMk continuous_const)
  have shift : ∀ᶠ c in 𝓝 a, (orbit c p q).1 ∈ ball p ((1-k)*r) :=
    cont.continuousAt.eventually (by
      simp only [hp]
      exact ball_mem_nhds _ (mul_pos (sub_pos.mpr (hkb.trans_le hb)) hr))
  filter_upwards [closedBall_mem_nhds a hr, shift] with c hc hcp
  have bound (x) (hx : x ∈ closedBall p r) (y) (hy : y ∈ closedBall p r) :
      ‖secant c x y q‖ ≤ k :=
    (near (x := (c,x,y)) (by
      simp only [mem_closedBall, Prod.dist_eq, max_le_iff]
      exact ⟨mem_closedBall.mp hc, mem_closedBall.mp hx, mem_closedBall.mp hy⟩)).le
  refine ⟨?_, bound⟩
  intro x hx
  rw [mem_closedBall]
  apply (dist_triangle _ ((quad c)^[q] p) _).trans
  rw [distance_eq]
  rw [mem_ball, (state _ _ _).1] at hcp
  have h := mul_le_mul (bound x hx p (mem_closedBall_self hr.le))
    (mem_closedBall.mp hx) dist_nonneg hk.le
  linarith

/-- A strict multiplier cutoff for a fixed iterate. -/
@[expose] public def window (q : ℕ) (b : ℝ) :=
  {c | ∃ p, (orbit c p q).1 = p ∧ ‖(orbit c p q).2‖ < b}

public lemma contraction_in_disk {q : ℕ} {b k r : ℝ} {c p : ℂ} (hb : b ≤ 1)
    (hk : 0 < k) (hkb : k < b) (hr : 0 < r)
    (maps : MapsTo ((quad c)^[q]) (closedBall p r) (closedBall p r))
    (bound : ∀ x ∈ closedBall p r, ∀ y ∈ closedBall p r, ‖secant c x y q‖ ≤ k) :
    ∃ x ∈ closedBall p r, (orbit c x q).1 = x ∧ ‖(orbit c x q).2‖ < b := by
  let K : ℝ≥0 := ⟨k, hk.le⟩
  have ctr : ContractingWith K (maps.restrict _ _ _) := by
    refine ⟨show k < (1 : ℝ) from hkb.trans_le hb, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist ((quad c)^[q] x) ((quad c)^[q] y) ≤ k * dist (x:ℂ) (y:ℂ)
    rw [distance_eq]
    exact mul_le_mul_of_nonneg_right (bound _ x.2 _ y.2) dist_nonneg
  obtain ⟨x,hx,e,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    maps ctr (mem_closedBall_self hr.le) (edist_ne_top _ _)
  exact ⟨x,hx, (state _ _ _).1.trans e, by
    rw [← secant_diag]
    exact (bound x hx x hx).trans_lt hkb⟩

public lemma contraction_window {q : ℕ} {b k r : ℝ} {c p : ℂ} (hb : b ≤ 1)
    (hk : 0 < k) (hkb : k < b) (hr : 0 < r)
    (maps : MapsTo ((quad c)^[q]) (closedBall p r) (closedBall p r))
    (bound : ∀ x ∈ closedBall p r, ∀ y ∈ closedBall p r, ‖secant c x y q‖ ≤ k) :
    c ∈ window q b := by
  obtain ⟨x,_,h⟩ := contraction_in_disk hb hk hkb hr maps bound
  exact ⟨x,h⟩

public theorem isOpen_window (q : ℕ) {b : ℝ} (hb : b ≤ 1) : IsOpen (window q b) := by
  rw [isOpen_iff_mem_nhds]
  rintro a ⟨p, hp, hm⟩
  obtain ⟨k, hk, hkb, r, hr, good⟩ := trapping_disk hb hp hm
  apply mem_of_superset (eventually_iff.mp good)
  rintro c ⟨maps, bound⟩
  exact contraction_window hb hk hkb hr maps bound

public theorem isOpen_test (q : ℕ) : IsOpen (test q) := isOpen_window q le_rfl

public theorem frontier_subset : frontier M ⊆ exceptional := by
  have closed : IsClosed M := M_eq_multibrot ▸ isCompact_multibrot.isClosed
  refine fun c hc ↦ ⟨closed.closure_eq ▸ hc.1, fun h ↦ hc.2 ?_⟩
  exact interior_maximal all_subset (isOpen_iUnion isOpen_test) h

/-- One step of the q-fold iterate, after an initial m steps. -/
@[expose] public def jump (m q n : ℕ) : ℂ → ℂ :=
  fun w ↦ critical (q*(n+1)+m) w - critical (q*n+m) w

public lemma advance (q m n : ℕ) (w : ℂ) :
    critical (q*(n+1)+m) w = (quad w)^[q] (critical (q*n+m) w) := by
  rw [critical_eq, critical_eq, Nat.mul_succ, Nat.add_comm _ q, Nat.add_assoc,
    iterate_add_apply]

/-- Uniform geometric decay of the returns near any attracting parameter. -/
public theorem decay_near {a : ℂ} {q : ℕ} (ha : a ∈ test q) :
    ∃ (m : ℕ) (r B k : ℝ), 0 < r ∧ 0 < B ∧ 0 < k ∧ k < 1 ∧
      ∀ n : ℕ, ∀ c ∈ closedBall a r, ‖jump m q n c‖ ≤ B * k^n := by
  obtain ⟨p, hp, hm⟩ := ha
  obtain ⟨k, hk, hk1, ρ, hρ, good⟩ := trapping_disk le_rfl hp hm
  obtain ⟨m, hit⟩ := critical_approach ((state a p q).1.symm.trans hp) (state a p q).2 hm hρ
  rw [← critical_eq] at hit
  have near := (critical_entire m a).continuousAt.eventually (isOpen_ball.eventually_mem hit)
  obtain ⟨r, hr, all⟩ := nhds_basis_closedBall.eventually_iff.mp (good.and near)
  refine ⟨m, r, ρ+ρ, k, hr, by positivity, hk, hk1, ?_⟩
  intro n c hc
  obtain ⟨⟨maps, lip⟩, start⟩ := all hc
  have inside (i : ℕ) : critical (q*i+m) c ∈ closedBall p ρ := by
    induction i with
    | zero => simpa using ball_subset_closedBall start
    | succ i ih => rw [advance]; exact maps ih
  unfold jump
  simp only [← dist_eq_norm]
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    refine (dist_triangle _ p _).trans (add_le_add (mem_closedBall.mp (inside 1)) ?_)
    rw [dist_comm]
    exact mem_closedBall.mp (inside 0)
  | succ n ih =>
    rw [advance q m n c, advance q m (n+1) c, distance_eq, pow_succ', ← mul_assoc, mul_comm (ρ+ρ) k,
      mul_assoc]
    exact mul_le_mul (lip _ (inside (n+1)) _ (inside n)) ih dist_nonneg hk.le

end
end MandelbrotArea.Periods
