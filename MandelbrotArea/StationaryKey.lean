module

public import MandelbrotArea.StationaryRestore
public import MandelbrotArea.StationaryReduction
public import MandelbrotArea.StationaryFiniteOverlap
public import MandelbrotArea.StationaryPolynomialGrowth
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination

/-!
# Two limiting estimates suffice for uniform marked regularity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section
namespace Focus
variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι} {q v : ℂ → ℂ} {d : ℝ}

/-- Uniform polynomial control at every fixed positive distance from
the limiting marks. The index threshold can depend on the point. -/
public theorem limit_growth
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ)
    {δ : ℝ} (dp : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, (∀ y ∈ E A U, δ ≤ dist z y) →
      ‖q z‖ ≤ C * (1+‖z‖)^3 := by
  obtain ⟨C,p,g⟩ := q_growth (half_pos dp)
  refine ⟨C,p,fun z off ↦ ?_⟩
  have mem : z ∈ (E A U)ᶜ := fun h ↦ dp.not_ge ((off _ h).trans_eq (dist_self z))
  refine le_of_tendsto (t.tendsto_at mem).norm ?_
  filter_upwards [E_near (A := A) (U := U) (isCompact_closedBall z (δ/2)) (half_pos dp)]
    with i near
  apply g
  intro y hy
  by_contra! bad
  obtain ⟨a,h,l⟩ := near y (mem_closedBall.mpr (dist_comm y z ▸ bad.le)) hy
  linarith only [bad,l,dist_triangle z y a,off a h]

public theorem product_contradiction
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ)
    (peak : ∃ x ∈ (E A U)ᶜ, 1 ≤ ‖q x‖)
    (td : Tendsto (fun i ↦ (A i).α) (U : Filter ι) (𝓝 d))
    (conv : TendstoLocallyUniformlyOn (fun i ↦ (A i).v) v (U : Filter ι) univ)
    (av : Differentiable ℂ v) (prod : ∀ x ∈ (E A U)ᶜ, (v x)^2 * q x = d) : False := by
  have dn : 0 ≤ d := ge_of_tendsto td (Eventually.of_forall fun i ↦
    div_nonneg zero_le_one (A i).mp.le)
  rcases dn.eq_or_lt with z|pos
  · subst d
    obtain ⟨x,hx,u⟩ := peak
    have loc : v =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(E_closed A U).isOpen_compl.mem_nhds hx,
        (an x hx).continuousAt.eventually_ne (norm_pos_iff.mp (zero_lt_one.trans_le u))]
        with y h ne
      have p := prod y h
      rw [Complex.ofReal_zero] at p
      exact (sq_eq_zero_iff.mp ((mul_eq_zero.mp p).resolve_right ne))
    have van : AnalyticOnNhd ℂ v univ := fun w _ ↦ av.analyticAt w
    have zero := van.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (mem_univ x) loc
    have e : v = fun _ ↦ 0 := funext fun w ↦ zero (mem_univ w)
    have s := (v_marks conv av (zero_mem_E A U)).2
    rw [e,deriv_const'] at s
    simp at s
  refine normalized_product_impossible mu an t td pos conv av prod ?_
  intro marks
  obtain ⟨C,_,g⟩ := limit_growth t zero_lt_one
  refine ⟨C,fun z h ↦ g z ?_⟩
  rw [marks]
  rintro _ ⟨m,rfl⟩
  rw [dist_eq_norm]
  exact le_trans (by simpa using h : 1 ≤ |(z - (m:ℂ)).im|) (Complex.abs_im_le_norm _)

end Focus

/-- The two analytic conclusions still needed. All the compactness
assumptions on the differential itself follow from the marked equations. -/
public theorem regular_of_limits
    (limits : ∀ (A : ℕ → Focus) (U : Ultrafilter ℕ),
      Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ℕ) (𝓝 1) →
      ∀ (q : ℂ → ℂ) (d : ℝ), AnalyticOnNhd ℂ q (Focus.E A U)ᶜ →
      TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ℕ) (Focus.E A U)ᶜ →
      (∃ x ∈ (Focus.E A U)ᶜ, 1 ≤ ‖q x‖) →
      Tendsto (fun i ↦ (A i).α) (U : Filter ℕ) (𝓝 d) →
      ∃ v : ℂ → ℂ, TendstoLocallyUniformlyOn (fun i ↦ (A i).v) v (U : Filter ℕ) univ ∧
        Differentiable ℂ v ∧ ∀ x ∈ (Focus.E A U)ᶜ, (v x)^2 * q x = d) :
    ∃ R : ℝ, 1 < R ∧ Sheets.Regular R := by
  apply Focus.regular
  intro A U mu
  obtain ⟨q,an,t,_,peak⟩ := Focus.model A U
  have b (i : ℕ) : (A i).α ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg zero_le_one (A i).mp.le,(div_le_one (A i).mp).mpr (A i).prof.one⟩
  obtain ⟨d,_,td⟩ := isCompact_Icc.ultrafilter_le_nhds
    (U.map fun i ↦ (A i).α) (s := Icc (0:ℝ) 1) (by
      rw [Ultrafilter.coe_map,le_principal_iff]
      exact (show ∀ᶠ i in (U : Filter ℕ), (A i).α ∈ Icc (0:ℝ) 1 from Eventually.of_forall b))
  rw [Ultrafilter.coe_map] at td
  obtain ⟨v,c,a,p⟩ := limits A U mu q d an t peak td
  exact Focus.product_contradiction mu an t peak td c a p

end
end MandelbrotArea.Periods.Stationary
