module

public import MandelbrotArea.PrecriticalLandingsBridge
public import MandelbrotArea.ExceptionalReduction
public import MandelbrotArea.Density
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Nullity Criteria and Porosity Engine for Infinitely Renormalizable Parameters

Builds directly on `PrecriticalLandingsBridge`, `ExceptionalReduction`, and
`Density.thick_ae` to advance swarm goal `goal:c54b1e8f`
(`volume {c : ℂ | Renorm.InfiniteReturns c} = 0`):

1. Concentrates the planar Lebesgue measure of `InfiniteReturns` on
   `coreExceptional ∩ Synchronized c A` (simultaneously removing neutral cycles,
   uncontrolled/non-slow-rate parameters, nonrecurrent parameters, exponentially
   expanding parameters, and ample parameters).
2. Proves a general porosity-to-nullity engine on `exceptional` and
   `InfiniteReturns` directly from `Density.thick_ae`, yielding immediate
   nullity for `InfiniteReturns` parameters with bounded-ratio attracting or
   escaping holes at arbitrarily small scales.
3. Proves a self-contained Banach-contraction attracting-disk theorem around
   any periodic center `critical q a = 0` and combines it with porosity to give
   a quantitative zero-area criterion on `InfiniteReturns` using only native
   `MandelbrotArea.Periods` definitions.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

open Renorm

/-! ### 1. Core-exceptional + synchronized reduction for `InfiniteReturns` -/

/-- Almost every infinitely renormalizable parameter lies in `coreExceptional`. -/
public theorem infiniteReturns_ae_core :
    ({c : ℂ | InfiniteReturns c} : Set ℂ) =ᵐ[volume]
      {c : ℂ | InfiniteReturns c ∧ c ∈ coreExceptional} := by
  rw [eventuallyEqSet_iff]
  filter_upwards [eventuallyEqSet_iff.mp exceptional_ae_core] with c hc
  constructor
  · intro hinf
    exact ⟨hinf, hc.mp hinf.exceptional_mem⟩
  · intro h
    exact h.1

/-- Removing all verified null subfamilies preserves the planar measure of `InfiniteReturns`. -/
public theorem infiniteReturns_volume_eq_core :
    volume {c : ℂ | InfiniteReturns c} =
      volume {c : ℂ | InfiniteReturns c ∧ c ∈ coreExceptional} :=
  measure_congr infiniteReturns_ae_core

/-- Nullity of `InfiniteReturns` is equivalent to nullity of its core-exceptional
synchronized subset for a single absolute derivative bound `A > 0`. -/
public theorem infiniteReturns_null_iff_core_synchronized :
    ∃ A : ℝ, 0 < A ∧
      (volume {c : ℂ | InfiniteReturns c} = 0 ↔
        volume {c : ℂ | InfiniteReturns c ∧ c ∈ coreExceptional ∧
          Ramified.Landing.Synchronized c A} = 0) := by
  obtain ⟨A, hA, hsync⟩ :=
    Ramified.Landing.FullPull.Gap.RigidReturn.Factor.synchronized
  refine ⟨A, hA, ?_⟩
  constructor
  · intro h0
    exact measure_mono_null (fun _ h ↦ h.1) h0
  · intro h0
    rw [infiniteReturns_volume_eq_core]
    refine measure_mono_null (fun c h ↦ ?_) h0
    exact ⟨h.1, h.2, hsync c h.1 h.2.2.2.2.2.2.2⟩

/-! ### 2. Porosity-to-nullity engine on `exceptional` and `InfiniteReturns` -/

/-- `c` is porous in `S` if arbitrarily small closed balls disjoint from `S` occur
at bounded relative distance from `c`. -/
@[expose] public def PorousIn (S : Set ℂ) (c : ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
    ∃ w : ℂ, ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ dist c w ≤ C * r ∧ Disjoint (closedBall w r) S

public lemma not_thickAt_of_porousIn {S : Set ℂ} {c : ℂ} (h : PorousIn S c) :
    ¬ ThickAt S c := by
  rintro hthick
  obtain ⟨C, _, hpor⟩ := h
  let K : ℕ := Nat.ceil C
  obtain ⟨δ, hδ, hball⟩ := hthick K
  obtain ⟨w, r, hr, hrδ, hcw, hdisj⟩ := hpor δ hδ
  have hCK : C ≤ (K : ℝ) := Nat.le_ceil C
  have hcwK : dist c w ≤ (K : ℝ) * r :=
    hcw.trans (mul_le_mul_of_nonneg_right hCK hr.le)
  obtain ⟨y, hyS, hyw⟩ := hball r hr hrδ w hcwK
  exact Set.disjoint_left.mp hdisj (mem_closedBall.mpr hyw) hyS

/-- Every porous subset of `exceptional` has planar Lebesgue measure zero. -/
public theorem exceptional_porous_null :
    volume {c : ℂ | c ∈ exceptional ∧ PorousIn exceptional c} = 0 := by
  have hae : ∀ᵐ c ∂volume.restrict exceptional, ThickAt exceptional c :=
    thick_ae exceptional
  have h0 : volume (exceptional ∩ {c : ℂ | ¬ ThickAt exceptional c}) = 0 := by
    have h1 : (volume.restrict exceptional) {c : ℂ | ¬ ThickAt exceptional c} = 0 := by
      simpa only [ae_iff, not_not] using hae
    rwa [Measure.restrict_apply' exceptional_measurable, Set.inter_comm] at h1
  exact measure_mono_null (fun _ h ↦ And.intro h.1 (not_thickAt_of_porousIn h.2)) h0

/-- Every infinitely renormalizable parameter that is porous in `exceptional`
belongs to a planar Lebesgue measure zero set. -/
public theorem infiniteReturns_porous_null :
    volume {c : ℂ | InfiniteReturns c ∧ PorousIn exceptional c} = 0 :=
  measure_mono_null (fun _ h ↦ And.intro h.1.exceptional_mem h.2) exceptional_porous_null

/-- Infinitely renormalizable parameters admitting arbitrarily small attracting disks
at bounded relative distance have planar Lebesgue measure zero. -/
public theorem infiniteReturns_attracting_hole_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
        ∃ w : ℂ, ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ dist c w ≤ C * r ∧
          closedBall w r ⊆ attracting} = 0 := by
  refine measure_mono_null (fun c h ↦ ?_) infiniteReturns_porous_null
  obtain ⟨hinf, C, hC, hhole⟩ := h
  refine And.intro hinf ⟨C, hC, fun δ hδ ↦ ?_⟩
  obtain ⟨w, r, hr, hrδ, hcw, hsub⟩ := hhole δ hδ
  refine ⟨w, r, hr, hrδ, hcw, Set.disjoint_left.mpr fun z hz hze ↦ ?_⟩
  exact hze.2 (hsub hz)

/-- Infinitely renormalizable parameters admitting arbitrarily small escaping disks
at bounded relative distance have planar Lebesgue measure zero. -/
public theorem infiniteReturns_escaping_hole_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
        ∃ w : ℂ, ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ dist c w ≤ C * r ∧
          closedBall w r ⊆ Mᶜ} = 0 := by
  refine measure_mono_null (fun c h ↦ ?_) infiniteReturns_porous_null
  obtain ⟨hinf, C, hC, hhole⟩ := h
  refine And.intro hinf ⟨C, hC, fun δ hδ ↦ ?_⟩
  obtain ⟨w, r, hr, hrδ, hcw, hsub⟩ := hhole δ hδ
  refine ⟨w, r, hr, hrδ, hcw, Set.disjoint_left.mpr fun z hz hze ↦ ?_⟩
  exact hsub hz hze.1

/-! ### 3. Quantitative Banach-contraction attracting disks around periodic centers -/

private lemma quad_iterate_differentiable (c : ℂ) (q : ℕ) :
    Differentiable ℂ ((quad c)^[q]) := by
  induction q with
  | zero => exact differentiable_id
  | succ q ih =>
    have hstep : (quad c)^[q + 1] = fun z ↦ ((quad c)^[q] z) ^ 2 + c := by
      funext z
      rw [Function.iterate_succ_apply']
      rfl
    rw [hstep]
    exact (ih.pow 2).add (differentiable_const c)

/-- If `(quad c)^[q]` has derivative at most `θ < 1` on `closedBall 0 ρ` and maps `0`
within `(1 - θ) * ρ`, then `(quad c)^[q]` has an attracting fixed point in `closedBall 0 ρ`,
so `c ∈ attracting`. -/
public theorem attracting_of_contraction_disk {c : ℂ} {q : ℕ} {ρ θ : ℝ}
    (hρ : 0 < ρ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hderiv : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖deriv ((quad c)^[q]) z‖ ≤ θ)
    (hzero : ‖(quad c)^[q] 0‖ ≤ (1 - θ) * ρ) :
    c ∈ attracting := by
  let s : Set ℂ := closedBall (0 : ℂ) ρ
  have hs_conv : Convex ℝ s := convex_closedBall (0 : ℂ) ρ
  have hs_closed : IsClosed s := isClosed_closedBall
  let K : NNReal := ⟨θ, hθ0⟩
  have hlip : LipschitzOnWith K ((quad c)^[q]) s := by
    refine Convex.lipschitzOnWith_of_nnnorm_deriv_le
      (fun z _ ↦ quad_iterate_differentiable c q z)
      (fun z hz ↦ ?_) hs_conv
    exact_mod_cast hderiv z hz
  have hmaps : MapsTo ((quad c)^[q]) s s := by
    intro z hz
    have hz_norm : ‖z‖ ≤ ρ := by simpa [s, mem_closedBall_zero_iff] using hz
    have h0_mem : (0 : ℂ) ∈ s := mem_closedBall_self hρ.le
    have hdist : dist ((quad c)^[q] z) ((quad c)^[q] 0) ≤ θ * dist z 0 :=
      hlip.dist_le_mul z hz 0 h0_mem
    rw [dist_eq_norm, dist_zero_right] at hdist
    have htri : ‖(quad c)^[q] z‖ ≤ ‖(quad c)^[q] 0‖ + ‖(quad c)^[q] z - (quad c)^[q] 0‖ :=
      norm_le_insert' _ _
    have hθz : θ * ‖z‖ ≤ θ * ρ := mul_le_mul_of_nonneg_left hz_norm hθ0
    rw [mem_closedBall_zero_iff]
    linarith
  have : CompleteSpace s := hs_closed.completeSpace_coe
  have : Nonempty s := ⟨⟨0, mem_closedBall_self hρ.le⟩⟩
  let g : s → s := fun z ↦ ⟨(quad c)^[q] z.1, hmaps z.2⟩
  have hcontr : ContractingWith K g := by
    refine ⟨by exact_mod_cast hθ1, ?_⟩
    intro x y
    exact hlip x.2 y.2
  let p : s := hcontr.fixedPoint g
  have hfix : (quad c)^[q] p.1 = p.1 := congrArg Subtype.val (hcontr.fixedPoint_isFixedPt)
  have hmul : ‖(orbit c p.1 q).2‖ < 1 := by
    have hd : deriv ((quad c)^[q]) p.1 = (orbit c p.1 q).2 := (state c p.1 q).2.deriv
    rw [← hd]
    exact (hderiv p.1 p.2).trans_lt hθ1
  exact mem_iUnion.mpr ⟨q, p.1, (state c p.1 q).1.trans hfix, hmul⟩

/-- Quantitative hyperbolic component disk around a periodic center `critical q a = 0`:
uniform dynamical contraction on `closedBall 0 ρ` and a uniform parameter derivative
bound `M_p` on `closedBall a r` with `M_p * r ≤ (1 - θ) * ρ` force
`closedBall a r ⊆ attracting`. -/
public theorem center_attracting_ball_of_deriv_bound {a : ℂ} {q : ℕ} {r ρ θ M_p : ℝ}
    (hcenter : critical q a = 0) (hr : 0 < r) (hρ : 0 < ρ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hdyn : ∀ w ∈ closedBall a r, ∀ z ∈ closedBall (0 : ℂ) ρ,
      ‖deriv ((quad w)^[q + 1]) z‖ ≤ θ)
    (hparam : ∀ w ∈ closedBall a r, ‖deriv (critical q) w‖ ≤ M_p)
    (hradius : M_p * r ≤ (1 - θ) * ρ) :
    closedBall a r ⊆ attracting := by
  intro w hw
  have hmvt : ‖critical q w - critical q a‖ ≤ M_p * ‖w - a‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ critical_entire q x) hparam
      (convex_closedBall a r) (mem_closedBall_self hr.le) hw
  have hwa : ‖w - a‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hw
  have hM0 : 0 ≤ M_p := (norm_nonneg _).trans (hparam a (mem_closedBall_self hr.le))
  have hcrit_w : ‖(quad w)^[q + 1] 0‖ ≤ (1 - θ) * ρ := by
    have heq : (quad w)^[q + 1] 0 = critical q w := by
      rw [Function.iterate_succ_apply, critical_eq]
      simp [quad]
    rw [heq]
    rw [hcenter, sub_zero] at hmvt
    exact hmvt.trans ((mul_le_mul_of_nonneg_left hwa hM0).trans hradius)
  exact attracting_of_contraction_disk hρ hθ0 hθ1 (hdyn w hw) hcrit_w

/-- Quantitative zero-area criterion for `InfiniteReturns` via periodic-center
Banach-contraction disks: parameters admitting arbitrarily small scales with a periodic
center `a` satisfying the contraction and parameter-derivative bounds at bounded
relative distance `dist c a ≤ C * r` form a planar Lebesgue measure zero set. -/
public theorem infiniteReturns_center_contraction_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
        ∃ (a : ℂ) (q : ℕ) (r ρ θ M_p : ℝ),
          critical q a = 0 ∧ 0 < r ∧ r ≤ δ ∧ 0 < ρ ∧ 0 ≤ θ ∧ θ < 1 ∧
          dist c a ≤ C * r ∧
          (∀ w ∈ closedBall a r, ∀ z ∈ closedBall (0 : ℂ) ρ,
            ‖deriv ((quad w)^[q + 1]) z‖ ≤ θ) ∧
          (∀ w ∈ closedBall a r, ‖deriv (critical q) w‖ ≤ M_p) ∧
          M_p * r ≤ (1 - θ) * ρ} = 0 := by
  refine measure_mono_null (fun c h ↦ ?_) infiniteReturns_attracting_hole_null
  obtain ⟨hinf, C, hC, hex⟩ := h
  refine And.intro hinf ⟨C, hC, fun δ hδ ↦ ?_⟩
  obtain ⟨a, q, r, ρ, θ, M_p, hcenter, hr, hrδ, hρ, hθ0, hθ1, hca, hdyn, hparam, hrad⟩ := hex δ hδ
  exact ⟨a, r, hr, hrδ, hca,
    center_attracting_ball_of_deriv_bound hcenter hr hρ hθ0 hθ1 hdyn hparam hrad⟩

/-! ### 4. First-derivative Newton center existence and transversality-to-nullity -/

/-- First-derivative Newton contraction: if `deriv (critical q)` stays within relative
distortion `1/2` of `L = deriv (critical q) c ≠ 0` on `closedBall c R` and
`‖critical q c‖ ≤ (1 / 4) * ‖L‖ * R`, then there is a periodic center `a ∈ closedBall c (R / 2)`
with `critical q a = 0`. -/
public theorem exists_center_of_first_deriv_distortion {c : ℂ} {q : ℕ} {R : ℝ}
    (hR : 0 < R) (hL : deriv (critical q) c ≠ 0)
    (hdist : ∀ w ∈ closedBall c R,
      ‖deriv (critical q) w - deriv (critical q) c‖ ≤ (1 / 2) * ‖deriv (critical q) c‖)
    (hval : ‖critical q c‖ ≤ (1 / 4) * ‖deriv (critical q) c‖ * R) :
    ∃ a ∈ closedBall c (R / 2), critical q a = 0 := by
  let L : ℂ := deriv (critical q) c
  have hLpos : 0 < ‖L‖ := norm_pos_iff.mpr hL
  let T : ℂ → ℂ := fun w ↦ w - L⁻¹ * critical q w
  let s : Set ℂ := closedBall c (R / 2)
  have hs_sub : s ⊆ closedBall c R := closedBall_subset_closedBall (by linarith)
  have hT_diff : ∀ w : ℂ, DifferentiableAt ℂ T w := fun w ↦
    differentiableAt_id.sub ((differentiableAt_const L⁻¹).mul (critical_entire q w))
  have hT_deriv : ∀ w : ℂ, deriv T w = L⁻¹ * (L - deriv (critical q) w) := by
    intro w
    have hd1 : HasDerivAt (fun x : ℂ ↦ x) 1 w := hasDerivAt_id w
    have hd2 : HasDerivAt (fun x : ℂ ↦ L⁻¹ * critical q x) (L⁻¹ * deriv (critical q) w) w :=
      (critical_entire q w).hasDerivAt.const_mul L⁻¹
    have hd : HasDerivAt T (1 - L⁻¹ * deriv (critical q) w) w := hd1.sub hd2
    rw [hd.deriv, mul_sub, inv_mul_cancel₀ hL]
  have hT_bound : ∀ w ∈ s, ‖deriv T w‖ ≤ (1 / 2 : ℝ) := by
    intro w hw
    rw [hT_deriv w, norm_mul, norm_inv, norm_sub_rev]
    have h1 := hdist w (hs_sub hw)
    rw [inv_mul_le_iff₀ hLpos]
    linarith
  let K : NNReal := ⟨1 / 2, by norm_num⟩
  have hlip : LipschitzOnWith K T s := by
    refine Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun w _ ↦ hT_diff w)
      (fun w hw ↦ ?_) (convex_closedBall c (R / 2))
    exact_mod_cast hT_bound w hw
  have hmaps : MapsTo T s s := by
    intro w hw
    have hc_mem : c ∈ s := mem_closedBall_self (by linarith)
    have hstep1 : dist (T w) (T c) ≤ (1 / 2 : ℝ) * dist w c :=
      hlip.dist_le_mul w hw c hc_mem
    have hstep2 : dist (T c) c ≤ R / 4 := by
      rw [dist_eq_norm]
      change ‖c - L⁻¹ * critical q c - c‖ ≤ R / 4
      rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_inv]
      rw [inv_mul_le_iff₀ hLpos]
      linarith
    have hwc : dist w c ≤ R / 2 := mem_closedBall.mp hw
    have htri : dist (T w) c ≤ dist (T w) (T c) + dist (T c) c := dist_triangle _ _ _
    rw [mem_closedBall]
    linarith
  have : CompleteSpace s := isClosed_closedBall.completeSpace_coe
  have : Nonempty s := ⟨⟨c, mem_closedBall_self (by linarith)⟩⟩
  let g : s → s := fun w ↦ ⟨T w.1, hmaps w.2⟩
  have hcontr : ContractingWith K g := by
    refine ⟨by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1), ?_⟩
    intro x y
    exact hlip x.2 y.2
  let a : s := hcontr.fixedPoint g
  have hfix : T a.1 = a.1 := congrArg Subtype.val hcontr.fixedPoint_isFixedPt
  have hzero : critical q a.1 = 0 := by
    have hsub : L⁻¹ * critical q a.1 = 0 := by
      have : a.1 - L⁻¹ * critical q a.1 = a.1 := hfix
      linear_combination -this
    rcases mul_eq_zero.mp hsub with hinv | hcrit
    · exact (inv_ne_zero hL hinv).elim
    · exact hcrit
  exact ⟨a.1, a.2, hzero⟩

/-- First-derivative-only transversality-to-nullity criterion for `InfiniteReturns`:
combines `exists_center_of_first_deriv_distortion`, `center_attracting_ball_of_deriv_bound`,
and `infiniteReturns_attracting_hole_null`. No second derivatives and no pre-given periodic
center are required; `‖deriv (critical q) c‖` cancels in the porosity ratio. -/
public theorem infiniteReturns_transversality_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ K : ℝ, 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
        ∃ (q : ℕ) (R ρ θ : ℝ),
          0 < R ∧ R ≤ δ ∧ 0 < ρ ∧ 0 ≤ θ ∧ θ < 1 ∧
          deriv (critical q) c ≠ 0 ∧
          (∀ w ∈ closedBall c R,
            ‖deriv (critical q) w - deriv (critical q) c‖ ≤ (1 / 2) * ‖deriv (critical q) c‖) ∧
          ‖critical q c‖ ≤ (1 / 4) * ‖deriv (critical q) c‖ * R ∧
          (∀ w ∈ closedBall c R, ∀ z ∈ closedBall (0 : ℂ) ρ,
            ‖deriv ((quad w)^[q + 1]) z‖ ≤ θ) ∧
          ‖deriv (critical q) c‖ * R ≤ K * (1 - θ) * ρ} = 0 := by
  refine measure_mono_null (fun c h ↦ ?_) infiniteReturns_attracting_hole_null
  obtain ⟨hinf, K, hK1, hex⟩ := h
  refine And.intro hinf ⟨3 * K / 2, by linarith, fun δ hδ ↦ ?_⟩
  obtain ⟨q, R, ρ, θ, hR, hRδ, hρ, hθ0, hθ1, hL, hdist, hval, hdyn, htrans⟩ := hex δ hδ
  obtain ⟨a, ha_mem, hcenter⟩ := exists_center_of_first_deriv_distortion hR hL hdist hval
  have hLpos : 0 < ‖deriv (critical q) c‖ := norm_pos_iff.mpr hL
  let r : ℝ := R / (3 * K)
  have hr_pos : 0 < r := by positivity
  have hr_le_half : r ≤ R / 2 := by
    change R / (3 * K) ≤ R / 2
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hr_le_δ : r ≤ δ := hr_le_half.trans (by linarith)
  have hball_sub : closedBall a r ⊆ closedBall c R := by
    intro w hw
    have hwa : dist w a ≤ r := mem_closedBall.mp hw
    have hac : dist a c ≤ R / 2 := mem_closedBall.mp ha_mem
    have htri : dist w c ≤ dist w a + dist a c := dist_triangle w a c
    rw [mem_closedBall]
    linarith
  have hparam : ∀ w ∈ closedBall a r,
      ‖deriv (critical q) w‖ ≤ (3 / 2) * ‖deriv (critical q) c‖ := by
    intro w hw
    have h1 := hdist w (hball_sub hw)
    have htri : ‖deriv (critical q) w‖ ≤
        ‖deriv (critical q) c‖ + ‖deriv (critical q) w - deriv (critical q) c‖ :=
      norm_le_insert' _ _
    linarith
  have hrad : ((3 / 2) * ‖deriv (critical q) c‖) * r ≤ (1 - θ) * ρ := by
    have hr_eq : ((3 / 2) * ‖deriv (critical q) c‖) * r =
        (‖deriv (critical q) c‖ * R) / (2 * K) := by
      dsimp only [r]
      field_simp [show (K : ℝ) ≠ 0 by linarith]
    rw [hr_eq, div_le_iff₀ (by linarith)]
    nlinarith
  have hattr : closedBall a r ⊆ attracting :=
    center_attracting_ball_of_deriv_bound hcenter hr_pos hρ hθ0 hθ1
      (fun w hw ↦ hdyn w (hball_sub hw)) hparam hrad
  have hca : dist c a ≤ (3 * K / 2) * r := by
    have hac : dist c a ≤ R / 2 := by
      rw [dist_comm]
      exact mem_closedBall.mp ha_mem
    have hr_mul : (3 * K / 2) * r = R / 2 := by
      dsimp only [r]
      field_simp [show (K : ℝ) ≠ 0 by linarith]
    linarith
  exact ⟨a, r, hr_pos, hr_le_δ, hca, hattr⟩

end
end MandelbrotArea.Periods
