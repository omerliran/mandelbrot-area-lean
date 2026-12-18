module

public import MandelbrotArea.InverseRecurrence
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative tests with no unknown branch radius

An increasing sequence of periods meeting the prescribed regions gives
a tower automatically. The first test uses just an orbit at each center.
The higher-order version can be checked with finite field operations
at each level given the center, period and size of the region.
-/

open Set Filter MeasureTheory Metric
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

/-- The theorem of existence and uniqueness supplies this center without
any assumption on the regions. -/
public def central (U : ↑components) : ↑centers :=
  (Equiv.ofBijective componentOf center_bijection).symm U

public theorem central_spec (U : ↑components) : componentOf (central U) = U :=
  (Equiv.ofBijective componentOf center_bijection).apply_symm_apply U

@[expose] public def jac (U : ↑components) :=
  ‖centerDerivative (central U) (period U - 1)‖

public theorem center_estimate (U : ↑components) :
    ball (central U).val (1/(4*jac U)) ⊆ U.val ∧ π ≤ jac U^2 * volume.real U.val := by
  have h := center_mem (central U)
  rw [central_spec] at h
  have v := (index_spec (central U)).1
  rw [index,central_spec] at v
  exact center_geometry h v

@[expose] public def prefixArea (U : ↑components) (m : ℕ) :=
  ∑ k ∈ Finset.range m, Jet.term (central U) k

public theorem prefix_sum (U : ↑components) :
    HasSum (Jet.term (central U)) (volume.real U.val) := by
  have t := center_hasSum (central U)
  rw [central_spec] at t
  exact t.congr_fun (Jet.term_eq _)

public theorem prefix_le (U : ↑components) (m : ℕ) : prefixArea U m ≤ volume.real U.val := by
  rw [← (prefix_sum U).tsum_eq]
  exact (prefix_sum U).summable.sum_le_tsum _ fun k _ ↦ by unfold Jet.term; positivity

public theorem prefix_half (U : ↑components) : ∃ m, volume.real U.val ≤ 2*prefixArea U m := by
  have h := (prefix_sum U).tendsto_sum_nat.eventually
    (lt_mem_nhds (half_lt_self (component_area_pos U)))
  obtain ⟨m,hm⟩ := h.exists
  exact ⟨m,by unfold prefixArea; linarith⟩

namespace Neighborhoods

variable (W : Neighborhoods)

/-- Only the incidence data and the periods are needed from the
parameter-space model. -/
public def from_periods {c : ℂ} (U : ℕ → ↑components)
    (hit : ∀ j, c ∈ W.region (U j)) (longer : StrictMono (fun j ↦ period (U j))) : W.Tower c :=
  ⟨U,hit,longer,fun j ↦ component_center (U j)⟩

@[expose] public def orbitRatio (U : ↑components) := (W.scaleRadius U * jac U)^2

public theorem orbit_comparison (U : ↑components) :
    volume.real (W.region U) ≤ W.orbitRatio U * volume.real U.val := by
  rw [← W.radius_area,orbitRatio,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (center_estimate U).2 (sq_nonneg _)

public theorem orbit_linear {c : ℂ} (U : ℕ → ↑components)
    (hit : ∀ j, c ∈ W.region (U j)) (longer : StrictMono (fun j ↦ period (U j)))
    {K : ℝ} (p : 0 < K) (bound : ∀ᶠ j in atTop, W.orbitRatio (U j) ≤ K*((j:ℝ)+1)) :
    W.LinearCover c := by
  refine ⟨U,K,(W.from_periods U hit longer).distinct,p,hit,?_⟩
  filter_upwards [bound] with j hj
  exact (W.orbit_comparison _).trans (mul_le_mul_of_nonneg_right hj measureReal_nonneg)

/-- The ratio must be very large in aggregate at almost every parameter,
simultaneously for all increasing period sequences through that point. -/
public theorem orbit_ae :
    ∀ᵐ c : ℂ ∂volume, ∀ U : ℕ → ↑components, (∀ j, c ∈ W.region (U j)) →
      StrictMono (fun j ↦ period (U j)) →
      Summable (fun j ↦ 1 / W.orbitRatio (U j)) ∧ ¬ BlockBound (fun j ↦ W.orbitRatio (U j)) := by
  filter_upwards [W.thin_ae] with c thin U hit longer
  let t := W.from_periods U hit longer
  have b := t.reciprocal (b := fun j ↦ W.orbitRatio (U j)) thin (fun j ↦ W.orbit_comparison (U j))
  exact ⟨b.2,fun h ↦ h.divergent b.1 b.2⟩

/-- Pointwise equivalence with finite witnesses, allowing the depth of
the Taylor truncation to vary with the level. -/
public theorem finite_cover_iff (c : ℂ) :
    W.LinearCover c ↔ ∃ (U : ℕ → ↑components) (K : ℝ) (m : ℕ → ℕ),
      Function.Injective U ∧ 0 < K ∧ (∀ n, c ∈ W.region (U n)) ∧
      ∀ᶠ n in atTop, volume.real (W.region (U n)) ≤ K*((n:ℝ)+1)*prefixArea (U n) (m n) := by
  constructor
  · rintro ⟨U,K,inj,p,hit,b⟩
    choose m hm using fun n ↦ prefix_half (U n)
    refine ⟨U,2*K,m,inj,by positivity,hit,?_⟩
    filter_upwards [b] with n hn
    exact hn.trans ((mul_le_mul_of_nonneg_left (hm n)
      (by positivity : 0 ≤ K*((n:ℝ)+1))).trans_eq (by ring))
  · rintro ⟨U,K,m,inj,p,hit,b⟩
    refine ⟨U,K,inj,p,hit,?_⟩
    filter_upwards [b] with n hn
    exact hn.trans (mul_le_mul_of_nonneg_left (prefix_le _ _) (by positivity))

end Neighborhoods
end
end MandelbrotArea.Periods
