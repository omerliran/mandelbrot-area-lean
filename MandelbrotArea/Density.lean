module

public import MandelbrotArea.AllPeriods
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Ray.Multibrot.Basic

/-!
# Parameter derivatives at density points

Start the critical orbit at its critical value. At almost every bounded
parameter c, for each a in (0,1) a single positive δ works for all n:
the n-th iterate is bounded by 3 on the entire disk of radius δ a^n
about c. This implies subexponential growth of each fixed-order
parameter derivative. No assumption on expansion in the dynamical
plane is made.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace MandelbrotArea.Periods

noncomputable section

/-- Every sufficiently small ball at bounded relative distance meets S. -/
@[expose] public def ThickAt (S : Set ℂ) (c : ℂ) : Prop :=
  ∀ K : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
    ∀ w : ℂ, dist c w ≤ K * r → ∃ y ∈ S, dist y w ≤ r

public lemma thick_ae (S : Set ℂ) : ∀ᵐ c ∂volume.restrict S, ThickAt S c := by
  unfold ThickAt
  rw [ae_all_iff]
  intro K
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
    (volume : Measure ℂ) S K] with c density
  by_contra! h
  choose r hr hu w near hole using fun n : ℕ ↦ h (1 / ((n : ℝ)+1)) (by positivity)
  have tend : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun n ↦ (hr n).le) hu
      tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hr⟩
  have full := density w r tend (Eventually.of_forall fun n ↦ mem_closedBall.mpr (near n))
  have empty (n : ℕ) : S ∩ closedBall (w n) (r n) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun z hz ↦ ?_
    exact (hole n z hz.1).not_ge (mem_closedBall.mp hz.2)
  simp only [empty, measure_empty, ENNReal.zero_div] at full
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds full)

/-- The function of the parameter obtained after n iterates of the
critical value. It has degree 2^n. -/
@[expose] public def critical : ℕ → ℂ → ℂ
  | 0 => id
  | n+1 => fun c ↦ critical n c ^ 2 + c

public lemma critical_eq (n : ℕ) (c : ℂ) : critical n c = (quad c)^[n] c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [critical, ih, Function.iterate_succ_apply', quad]

public lemma critical_entire (n : ℕ) : Differentiable ℂ (critical n) := by
  induction n with
  | zero => exact differentiable_id
  | succ n ih => exact (ih.pow 2).add differentiable_id

public lemma critical_bound {c : ℂ} (hc : c ∈ M) (n : ℕ) : ‖critical n c‖ ≤ 2 := by
  rw [critical_eq]
  rw [M_eq_multibrot] at hc
  exact le_of_not_gt fun h ↦ not_multibrot_of_two_lt h hc

private lemma norm_three {c w : ℂ} (hc : c ∈ M) (hw : dist w c ≤ 1) : ‖w‖ ≤ 3 := by
  rw [dist_eq_norm] at hw
  have h : ‖c‖ ≤ 2 := critical_bound hc 0
  linarith [norm_sub_norm_le w c]

/-- For a point strictly inside the next disk, Schwarz's lemma transports
the bound 2 from a nearby point of S to a bound 3 at that point. -/
private lemma extend_bound {S : Set ℂ} (hS : S ⊆ M) {c : ℂ} (hc : c ∈ M)
    {n : ℕ} {R a : ℝ} (hR : 0 < R) (h1 : R ≤ 1) (ha : a < 1)
    (prev : ∀ z ∈ closedBall c R, ‖critical n z‖ ≤ 3)
    {w y : ℂ} (hw : dist w c ≤ a*R) (hy : y ∈ S)
    (hwy : dist y w ≤ (1-a)*R / 24) : ‖critical (n+1) w‖ ≤ 3 := by
  let r := (1-a)*R
  have pos : 0 < r := mul_pos (sub_pos.mpr ha) hR
  have large (z : ℂ) (hz : z ∈ ball w r) : ‖critical (n+1) z‖ ≤ 12 := by
    have hzc : dist z c ≤ R := by
      have := mem_ball.mp hz
      unfold r at this
      linarith [dist_triangle z w c]
    rw [critical]
    apply (norm_add_le _ _).trans
    rw [norm_pow]
    nlinarith [prev z (mem_closedBall.mpr hzc), norm_nonneg (critical n z),
      norm_three hc (hzc.trans h1)]
  have maps : MapsTo (critical (n+1)) (ball w r) (closedBall (critical (n+1) w) 24) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [large z hz, large w (mem_ball_self pos)])
  have hnear : dist y w ≤ r/24 := hwy
  have hyb : y ∈ ball w r := mem_ball.mpr (by linarith)
  have step := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (critical_entire (n+1)).differentiableOn maps hyb
  have he : 24/r * dist y w ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ pos]
    linarith
  rw [dist_comm, dist_eq_norm] at step
  linarith [norm_sub_norm_le (critical (n+1) w) (critical (n+1) y),
    critical_bound (hS hy) (n+1)]

/-- Uniform control of the critical orbit on a nested sequence of disks. -/
public theorem disk_bound {S : Set ℂ} (hS : S ⊆ M) {c : ℂ} (hc : c ∈ S)
    (th : ThickAt S c) {a : ℝ} (ha : 0 < a) (h1 : a < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∀ w ∈ closedBall c (δ*a^n), ‖critical n w‖ ≤ 3 := by
  obtain ⟨K, hK⟩ := exists_nat_gt (24 / (1-a))
  rw [div_lt_iff₀ (sub_pos.mpr h1)] at hK
  obtain ⟨r, hr, near⟩ := th K
  let δ := min r 1
  have hδ : 0 < δ := lt_min hr zero_lt_one
  have small (n : ℕ) : δ*a^n ≤ δ := mul_le_of_le_one_right hδ.le (pow_le_one₀ ha.le h1.le)
  refine ⟨δ, hδ, ?_⟩
  intro n
  induction n with
  | zero =>
    intro w hw
    exact norm_three (hS hc) ((mem_closedBall.mp hw).trans ((small 0).trans (min_le_right _ _)))
  | succ n ih =>
    intro w hw
    let R := δ*a^n
    have pos : 0 < R := by unfold R; positivity
    have hR : R ≤ 1 := (small n).trans (min_le_right _ _)
    have hwr : dist w c ≤ a*R := by
      rw [mem_closedBall, pow_succ', ← mul_assoc, mul_comm δ a, mul_assoc] at hw
      exact hw
    have p : 0 < (1-a)*R/24 := by positivity
    have e : (1-a)*R/24 ≤ r := by
      have l : R ≤ r := (small n).trans (min_le_left _ _)
      nlinarith
    have d : dist c w ≤ K * ((1-a)*R/24) := by
      rw [dist_comm]
      nlinarith [mul_lt_mul_of_pos_right hK pos]
    obtain ⟨y, hy, hwy⟩ := near _ p e w d
    exact extend_bound hS (hS hc) pos hR h1 ih hwr hy hwy

/-- Every fixed-order derivative, taken with respect to the parameter,
grows more slowly than every exponential with base bigger than one. -/
@[expose] public def Subexponential (c : ℂ) : Prop :=
  ∀ k : ℕ, ∀ b : ℝ, 1 < b →
    Tendsto (fun n : ℕ ↦ ‖iteratedDeriv k (critical n) c‖ / b^n) atTop (𝓝 0)

public theorem slow_of_thick {S : Set ℂ} (hS : S ⊆ M) {c : ℂ} (hc : c ∈ S)
    (th : ThickAt S c) : Subexponential c := by
  intro k b hb
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have tend : Tendsto (fun a : ℝ ↦ a^k * b) (𝓝[<] 1) (𝓝 b) := by
    simpa using ((tendsto_id.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)) (a := 1))).pow k).mul_const b
  obtain ⟨a, ha, hab⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (a := (0 : ℝ))
    zero_lt_one)).and (tend.eventually_const_lt hb)).exists
  obtain ⟨δ, hp, disks⟩ := disk_bound hS hc th ha.1 ha.2
  have ha0 := ha.1
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (by positivity)) (inv_lt_one_of_one_lt₀ hab)).const_mul
      ((k.factorial : ℝ)*3/δ^k)
  rw [mul_zero] at lim
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) lim
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c := c) (R := δ*a^n) (C := 3) k (by positivity) (critical_entire n).diffContOnCl
    (fun z hz ↦ disks n z (sphere_subset_closedBall hz))
  refine (div_le_div_of_nonneg_right h (pow_nonneg hb0.le n)).trans_eq ?_
  rw [mul_pow, inv_pow, mul_pow, ← pow_mul, Nat.mul_comm n k, pow_mul]
  field_simp

public theorem slow_ae (S : Set ℂ) (hS : S ⊆ M) (hs : MeasurableSet S) :
    ∀ᵐ c ∂volume.restrict S, Subexponential c := by
  filter_upwards [ae_restrict_mem hs, thick_ae S] with c hc h
  exact slow_of_thick hS hc h

end
end MandelbrotArea.Periods
