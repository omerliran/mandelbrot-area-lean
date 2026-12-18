module

public import MandelbrotArea.Centers
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A necessary distortion condition for positive boundary area

Uniform control in the dynamical and parameter variables would put
attracting disks near a boundary point at comparable scales. At almost
every possible exceptional point this is impossible at every sufficiently
close center, regardless of period or dynamical scale.
-/

open Filter Metric Set MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

/-- The critical return is small on the parameter disk when measured
in units of a single dynamical trapping radius. -/
@[expose] public def RegularReturn (a : ℂ) (n : ℕ) (D K r : ℝ) :=
  critical n a = 0 ∧ 0 < r ∧
    ∀ w ∈ ball a D, FlatReturn w n r ∧ ‖critical n w‖ ≤ K*r

/-- A regular return at a center supplies an attracting disk with
radius at least D/(4K). -/
public theorem attracting_disk {a : ℂ} {n : ℕ} {D K r : ℝ} (hD : 0 < D) (hK : 1 ≤ K)
    (good : RegularReturn a n D K r) : closedBall a (D/(4*K)) ⊆ test (n+1) := by
  have pos := zero_lt_one.trans_le hK
  obtain ⟨e,hr,u⟩ := good
  intro w hw
  have h : w ∈ ball a D := by
    apply closedBall_subset_ball _ hw
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have an : AnalyticOnNhd ℂ (critical n) (ball a D) :=
    fun z _ ↦ (critical_entire n).analyticAt z
  have b := schwarz_local an hD (fun z hz ↦ (u z hz).2) h
  rw [e,dist_zero_right] at b
  apply capture_return hr (u w h).1
  apply b.trans
  apply (mul_le_mul_of_nonneg_left (mem_closedBall.mp hw) (by positivity :
    0 ≤ 2*(K*r)/D)).trans
  field_simp
  linarith

/-- Bounded aspect ratios fail uniformly as centers approach c.
All periods and positive trapping radii are allowed. -/
@[expose] public def Degenerates (c : ℂ) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℂ, 0 < dist c a → dist c a < ε →
    ∀ n r, ¬ RegularReturn a n (dist c a) K r

public theorem degenerates_of_thick {c : ℂ} (th : ThickAt exceptional c) :
    Degenerates c := by
  intro K hK
  obtain ⟨N,hN⟩ := exists_nat_gt (4*K)
  obtain ⟨δ,hδ,near⟩ := th N
  refine ⟨δ,hδ,?_⟩
  intro a ha small n r ret
  have p := zero_lt_one.trans_le hK
  have d : 0 < dist c a / (4*K) := div_pos ha (by positivity)
  have b : dist c a / (4*K) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have l : dist c a ≤ N * (dist c a / (4*K)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨w,hw,hit⟩ := near _ d b a l
  exact hw.2 (mem_iUnion.mpr ⟨_,attracting_disk ha hK ret (mem_closedBall.mpr hit)⟩)

public theorem boundary_obstruction :
    volume (frontier M) =
      volume {c | c ∈ frontier M ∧ c ∈ closure centers ∧ Degenerates c} := by
  apply measure_congr
  rw [eventuallyEqSet_iff]
  filter_upwards [(ae_restrict_iff' exceptional_measurable).mp (thick_ae exceptional)] with c h
  exact ⟨fun hc ↦ ⟨hc,boundary_centers hc,degenerates_of_thick (h (frontier_subset hc))⟩,
    fun hc ↦ hc.1⟩

/-- Almost every parameter exhibiting regular returns at arbitrarily
small scales lies in an attracting component or outside M. -/
public theorem regular_null :
    volume {c | c ∈ exceptional ∧ ∃ K : ℝ, 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (a : ℂ) (n : ℕ) (r : ℝ), 0 < dist c a ∧ dist c a < ε ∧
        RegularReturn a n (dist c a) K r} = 0 := by
  apply measure_mono_null (t := {c | ¬ (c ∈ exceptional → ThickAt exceptional c)}) _
    (ae_iff.mp ((ae_restrict_iff' exceptional_measurable).mp (thick_ae exceptional)))
  rintro c ⟨hc,K,hK,h⟩ he
  obtain ⟨ε,p,b⟩ := degenerates_of_thick (he hc) K hK
  obtain ⟨a,n,r,h₁,h₂,ret⟩ := h ε p
  exact b a h₁ h₂ n r ret

end
end MandelbrotArea.Periods
