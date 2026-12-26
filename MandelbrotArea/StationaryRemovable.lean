module

public import MandelbrotArea.StationaryKey
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.DiscreteSubset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removable marks and global cubic growth

If both principal coefficients vanish, the limiting differential extends
through every mark. Its growth estimate away from the marks extends too.
Separation gives a clear circle around each mark, and the maximum modulus
principle bounds the entire function inside that circle.
-/

open Set Filter Metric
open scoped Topology

namespace MandelbrotArea.Periods.Stationary.Focus

variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι} {q Q : ℂ → ℂ}

private lemma fill_marks (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (parts : ∀ a ∈ E A U, ∃ f : ℂ → ℂ, AnalyticAt ℂ f a ∧ ∀ᶠ z in 𝓝[≠] a, q z = f z) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ ∀ z ∈ (E A U)ᶜ, Q z = q z := by
  classical
  let Q := (E A U).piecewise (fun z ↦ (𝓝[≠] z).limUnder q) q
  have off (z) (m : z ∈ (E A U)ᶜ) : Q z = q z :=
    (E A U).piecewise_eq_of_notMem _ _ m
  refine ⟨Q, ?_, off⟩
  intro a
  by_cases h : a ∈ E A U
  · obtain ⟨f,af,e⟩ := parts a h
    have lim : Tendsto q (𝓝[≠] a) (𝓝 (f a)) :=
      (af.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (EventuallyEq.symm e)
    have clear : (E A U)ᶜ ∈ 𝓝[≠] a := disjoint_principal_right.mp
      (isClosed_and_discrete_iff.mp ⟨E_closed A U, E_discrete A U⟩ a)
    have eq : ∀ᶠ z in 𝓝[≠] a, Q z = f z := by
      filter_upwards [clear, e] with z hz he
      exact (off z hz).trans he
    refine af.differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [eventually_nhdsWithin_iff.mp eq] with z hz
    rcases eq_or_ne z a with rfl|ne
    · exact ((E A U).piecewise_eq_of_mem _ _ h).trans lim.limUnder_eq
    · exact hz ne
  exact (an a h).differentiableAt.congr_of_eventuallyEq
    (eventually_of_mem ((E_closed A U).isOpen_compl.mem_nhds h) off)

/-- Removability gives an entire function with the same order of polynomial
growth as the original estimate away from the marks. -/
public theorem removable_growth (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ)
    (parts : ∀ a ∈ E A U, ∃ f : ℂ → ℂ, AnalyticAt ℂ f a ∧ ∀ᶠ z in 𝓝[≠] a, q z = f z) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ (∀ z ∈ (E A U)ᶜ, Q z = q z) ∧
      ∃ C : ℝ, ∀ z : ℂ, ‖Q z‖ ≤ C * (1+‖z‖)^3 := by
  obtain ⟨Q,d,off⟩ := fill_marks an parts
  have p : (0:ℝ) < 1/64 := by norm_num
  obtain ⟨C,c,g⟩ := limit_growth t p
  refine ⟨Q,d,off,8*C,fun z ↦ ?_⟩
  have bound (w : ℂ) (near : dist w z ≤ 1) (clear : ∀ y ∈ E A U, 1/64 ≤ dist w y) :
      ‖Q w‖ ≤ 8*C * (1+‖z‖)^3 := by
    have m : w ∈ (E A U)ᶜ := fun h ↦ p.not_ge ((clear _ h).trans_eq (dist_self w))
    have l : 1+‖w‖ ≤ 2*(1+‖z‖) := by
      rw [dist_eq_norm] at near
      linarith only [near, norm_le_norm_sub_add w z, norm_nonneg z]
    rw [off w m]
    refine (g w clear).trans ?_
    calc
      C * (1+‖w‖)^3 ≤ C * (2*(1+‖z‖))^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l 3) (zero_le_one.trans c)
      _ = 8*C * (1+‖z‖)^3 := by ring
  by_cases h : ∀ y ∈ E A U, 1/64 ≤ dist z y
  · exact bound z (by simp) h
  push Not at h
  obtain ⟨a,ha,hz⟩ := h
  have m : z ∈ closure (ball a (1/64)) := subset_closure (mem_ball.mpr hz)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball d.diffContOnCl ?_ m
  rw [frontier_ball _ p.ne']
  intro w hw
  have e := mem_sphere.mp hw
  apply bound w (by linarith only [hz,e,dist_triangle_right w z a])
  intro y hy
  rcases eq_or_ne y a with rfl|ne
  · exact e.ge
  linarith only [e,E_separated ha hy ne.symm,dist_triangle_left a y w]

end MandelbrotArea.Periods.Stationary.Focus
