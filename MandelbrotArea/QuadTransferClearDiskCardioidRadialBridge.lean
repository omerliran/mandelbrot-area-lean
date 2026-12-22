module

public import MandelbrotArea.QuadTransferClearDiskWindowRigidityBridge
public import MandelbrotArea.PeerExtraction

/-!
# Pass 122: Cardioid Area Limit, Uniform Radial-Atom Convergence, and Exact Quantifier Gap on ClearDiskDoublingTwin

This module connects Pass 121's diverging Shape.Window extraction (r_k * jac H_k → ∞) with
PeerExtraction and ShapeArea to establish exact cardioid-area and radial-atom rigidity on
clear-disk sequences and isolate the exact quantifier gap on ClearDiskDoublingTwin:

1. Fixed-scale clear-disk cardioid area & area-to-distance asymptotics
   (clearDisk_fixed_scale_cardioid_area_and_ratio):
   On any fixed-scale clear-disk sequence (ε > 0, N : ℕ, z_k → 0, Stops c (z_k) (n_k) (H_k),
   score c (H_k) → ∞), proves:
   - jac(H_k)^2 * volume.real(H_k) → 3 * π / 2,
   - score(c, H_k) * volume.real(H_k) / dist(c, H_k)^2 → 3 * π / 2,
   - volume.real(H_k) / dist(c, H_k)^2 → 0.
2. Fixed-scale clear-disk uniform radial-atom & radial-total convergence
   (clearDisk_fixed_scale_uniform_radial_atoms):
   On the same fixed-scale clear-disk sequences, proves:
   - TendstoUniformlyOn (fun k => Shape.localAtom (H k)) scaledRadial atTop {w : ℂ | ‖w‖ = 1},
   - HasSum (fun j => -2 * ((limUnder atTop (fun k => Shape.mass (H k) j) : ℝ) : ℂ)) Shape.radialTotal.
3. Shrinking-radius zero-offset clear-disk cardioid & radial rigidity
   (clearDisk_shrinking_radius_cardioid_and_radial):
   Even when R_k / dist(c, H_k) → 0, whenever clear (central H_k) R_k (period H_k - 1) holds
   eventually with R_k * jac(H_k) → ∞, PeerExtraction gives the exact 3*π/2 area limit,
   uniform local-atom convergence, and radialTotal sum.
4. Exact score-vs-radius threshold on ClearDiskDoublingTwin
   (clearDiskDoublingTwin_exact_area_or_near_period_gap):
   For any ClearDiskDoublingTwin c witness sequence (H_k, G_k, m_k) with R_k := (m_k + 1)⁻¹ * dist(c, H_k),
   splits exhaustively into:
   - (A) zero-offset clear disks with R_k * jac(H_k) → ∞ (forcing exact 3*π/2 cardioid area &
     uniform radial-atom convergence), OR
   - (B) either R_k * jac(H_k) does not tend to ∞, or infinitely many k contain a near-period
     critical hit w_k ∈ ball(central H_k, R_k) with period H_k - 1 - m_k ≤ i < period H_k - 1.
-/

namespace MandelbrotArea.QuadTransferClearDiskCardioidRadialBridge

noncomputable section

open scoped Topology Real
open MeasureTheory Filter Set Metric
open MandelbrotArea
open MandelbrotArea.Schottky
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.QuadTransferClearDiskDoublingCollapseBridge
open MandelbrotArea.QuadTransferClearDiskWindowRigidityBridge

/-- Original Theorem 1 (Fixed-scale clear-disk cardioid area & area-to-distance asymptotics):
On any fixed-scale clear-disk sequence (ε > 0, N : ℕ, z_k → 0, Stops c (z_k) (n_k) (H_k),
score c (H_k) → ∞):
- jac(H_k)^2 * volume.real(H_k) → 3 * π / 2,
- score(c, H_k) * volume.real(H_k) / dist(c, H_k)^2 → 3 * π / 2,
- volume.real(H_k) / dist(c, H_k)^2 → 0. -/
public theorem clearDisk_fixed_scale_cardioid_area_and_ratio
    {c : ℂ} {ε : ℝ} (hinf : InfiniteReturns c) (hε : 0 < ε) (N : ℕ)
    {n : ℕ → ℕ} {z : ℕ → ℂ} {H : ℕ → ↑components}
    (hz : Tendsto z atTop (𝓝 0))
    (hzero : ∀ k, (quad c)^[n k] (z k) = 0)
    (hstop : ∀ k, Stops c (z k) (n k) (H k))
    (hsc : Tendsto (fun k => score c (H k)) atTop atTop)
    (hcl : ∀ k, clear (central (H k)).val (ε * dist c (central (H k)).val) (period (H k) - 1 - N)) :
    Tendsto (fun k => jac (H k) ^ 2 * volume.real (H k).val) atTop (𝓝 (3 * π / 2)) ∧
    Tendsto (fun k => score c (H k) * volume.real (H k).val /
      dist c (central (H k)).val ^ 2) atTop (𝓝 (3 * π / 2)) ∧
    Tendsto (fun k => volume.real (H k).val / dist c (central (H k)).val ^ 2) atTop (𝓝 0) := by
  obtain ⟨r, hwin, hrad⟩ := clearDisk_fixed_scale_diverging_shape_window hinf hε N hz hzero hstop hsc hcl
  have harea : Tendsto (fun k => jac (H k) ^ 2 * volume.real (H k).val) atTop (𝓝 (3 * π / 2)) :=
    Shape.area_limit hwin hrad
  have hsc_ratio : Tendsto (fun k => score c (H k) * volume.real (H k).val /
      dist c (central (H k)).val ^ 2) atTop (𝓝 (3 * π / 2)) := by
    refine harea.congr fun k => ?_
    have hpos : 0 < dist c (central (H k)).val :=
      center_dist_pos hinf.exceptional_mem.2 (H k)
    have hsq_ne : dist c (central (H k)).val ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
    unfold score
    rw [mul_pow]
    field_simp [hsq_ne]
  have hzero_ratio : Tendsto (fun k => volume.real (H k).val /
      dist c (central (H k)).val ^ 2) atTop (𝓝 0) := by
    have hinv_sc : Tendsto (fun k => (score c (H k))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsc
    have hmul : Tendsto (fun k => (score c (H k) * volume.real (H k).val /
        dist c (central (H k)).val ^ 2) * (score c (H k))⁻¹) atTop (𝓝 ((3 * π / 2) * 0)) :=
      hsc_ratio.mul hinv_sc
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [hsc.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
    have hk_ne : score c (H k) ≠ 0 := hk.ne'
    field_simp [hk_ne]
  exact ⟨harea, hsc_ratio, hzero_ratio⟩

/-- Original Theorem 2 (Fixed-scale clear-disk uniform radial-atom & radial-total convergence):
On any fixed-scale clear-disk sequence (ε > 0, N : ℕ, z_k → 0, Stops c (z_k) (n_k) (H_k),
score c (H_k) → ∞):
- TendstoUniformlyOn (fun k => Shape.localAtom (H k)) scaledRadial atTop {w : ℂ | ‖w‖ = 1},
- HasSum (fun j => -2 * ((limUnder atTop (fun k => Shape.mass (H k) j) : ℝ) : ℂ)) Shape.radialTotal. -/
public theorem clearDisk_fixed_scale_uniform_radial_atoms
    {c : ℂ} {ε : ℝ} (hinf : InfiniteReturns c) (hε : 0 < ε) (N : ℕ)
    {n : ℕ → ℕ} {z : ℕ → ℂ} {H : ℕ → ↑components}
    (hz : Tendsto z atTop (𝓝 0))
    (hzero : ∀ k, (quad c)^[n k] (z k) = 0)
    (hstop : ∀ k, Stops c (z k) (n k) (H k))
    (hsc : Tendsto (fun k => score c (H k)) atTop atTop)
    (hcl : ∀ k, clear (central (H k)).val (ε * dist c (central (H k)).val) (period (H k) - 1 - N)) :
    TendstoUniformlyOn (fun k => Shape.localAtom (H k)) scaledRadial atTop {w : ℂ | ‖w‖ = 1} ∧
    HasSum (fun j => -2 * ((limUnder atTop (fun k => Shape.mass (H k) j) : ℝ) : ℂ))
      Shape.radialTotal := by
  obtain ⟨r, hwin, hrad⟩ := clearDisk_fixed_scale_diverging_shape_window hinf hε N hz hzero hstop hsc hcl
  exact ⟨Shape.uniform_atoms hwin hrad, Shape.total_from_centers hwin hrad⟩

/-- Original Theorem 3 (Shrinking-radius zero-offset clear-disk cardioid & radial rigidity):
Whenever clear (central H_k) R_k (period H_k - 1) holds eventually with R_k * jac(H_k) → ∞
(even if R_k / dist(c, H_k) → 0), PeerExtraction yields the exact 3*π/2 cardioid area limit,
uniform local-atom convergence, and radialTotal sum. -/
public theorem clearDisk_shrinking_radius_cardioid_and_radial
    {H : ℕ → ↑components} {R : ℕ → ℝ}
    (hcl : ∀ᶠ k in atTop, clear (central (H k)).val (R k) (period (H k) - 1))
    (hdiv : Tendsto (fun k => R k * jac (H k)) atTop atTop) :
    Tendsto (fun k => jac (H k) ^ 2 * volume.real (H k).val) atTop (𝓝 (3 * π / 2)) ∧
    TendstoUniformlyOn (fun k => Shape.localAtom (H k)) scaledRadial atTop {w : ℂ | ‖w‖ = 1} ∧
    HasSum (fun j => -2 * ((limUnder atTop (fun k => Shape.mass (H k) j) : ℝ) : ℂ))
      Shape.radialTotal := by
  obtain ⟨h1, h2⟩ := Peers.radial hcl hdiv
  exact ⟨Peers.area_limit hcl hdiv, h1, h2⟩

/-- Original Theorem 4 (Exact quantifier gap on ClearDiskDoublingTwin):
For any ClearDiskDoublingTwin c, along its witness sequence (H_k, G_k, m_k) with
R_k := (m_k + 1)⁻¹ * dist(c, H_k), EITHER:
- (A) zero-offset clearance holds eventually AND R_k * jac(H_k) → ∞, in which case H_k obeys
  the exact 3*π/2 cardioid area limit, uniform radial-atom convergence, and radialTotal sum, OR
- (B) either R_k * jac(H_k) does not tend to ∞, or infinitely many k contain a near-period
  critical hit w_k ∈ ball(central H_k, R_k) with period H_k - 1 - m_k ≤ i < period H_k - 1. -/
public theorem clearDiskDoublingTwin_exact_area_or_near_period_gap
    {c : ℂ} (hcl : ClearDiskDoublingTwin c) :
    ∃ (H : ℕ → ↑components) (m : ℕ → ℕ),
      let R : ℕ → ℝ := fun k => ((m k : ℝ) + 1)⁻¹ * dist c (central (H k)).val
      (Tendsto (fun k => jac (H k) ^ 2 * volume.real (H k).val) atTop (𝓝 (3 * π / 2)) ∧
        TendstoUniformlyOn (fun k => Shape.localAtom (H k)) scaledRadial atTop {w : ℂ | ‖w‖ = 1} ∧
        HasSum (fun j => -2 * ((limUnder atTop (fun k => Shape.mass (H k) j) : ℝ) : ℂ))
          Shape.radialTotal) ∨
      (¬ Tendsto (fun k => R k * jac (H k)) atTop atTop ∨
        ∃ᶠ k in atTop, ∃ w ∈ ball (central (H k)).val (R k),
          ∃ i, period (H k) - 1 - m k ≤ i ∧ i < period (H k) - 1 ∧ critical i w = 0) := by
  obtain ⟨_, _, _, _, _, _, H, _, m, hspec⟩ := hcl
  refine ⟨H, m, ?_⟩
  set R : ℕ → ℝ := fun k => ((m k : ℝ) + 1)⁻¹ * dist c (central (H k)).val
  by_cases hdiv : Tendsto (fun k => R k * jac (H k)) atTop atTop
  · by_cases hzero_cl : ∀ᶠ k in atTop, clear (central (H k)).val (R k) (period (H k) - 1)
    · exact Or.inl (clearDisk_shrinking_radius_cardioid_and_radial hzero_cl hdiv)
    · right; right
      have hfreq : ∃ᶠ k in atTop, ¬ clear (central (H k)).val (R k) (period (H k) - 1) :=
        not_eventually.mp hzero_cl
      refine hfreq.mono fun k hk => ?_
      unfold clear at hk
      push Not at hk
      obtain ⟨w, hw, i, hi_lt, hcrit⟩ := hk
      have hcl_k := (hspec k).2.2.2.2.2.2.2.2.2.2.2.2.2
      have hi_ge : period (H k) - 1 - m k ≤ i :=
        le_of_not_gt fun hlt => hcl_k w hw i hlt hcrit
      exact ⟨w, hw, i, hi_ge, hi_lt, hcrit⟩
  · exact Or.inr (Or.inl hdiv)

end

end MandelbrotArea.QuadTransferClearDiskCardioidRadialBridge
