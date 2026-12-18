module

public import MandelbrotArea.InteriorWitness
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Infinitely many nearby interior disks

This measure criterion allows arbitrarily small radii in the
multiplier plane. Distinct components force shrinking disks, and
the same disks preclude a density point of the complement.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {c : ℂ} {V : ℕ → ↑components}

public lemma area_zero (i : Injective V) :
    Tendsto (fun n ↦ volume.real (V n).val) atTop (𝓝 0) := by
  have j : Injective (central ∘ V) := fun u w e ↦
    i ((central_spec _).symm.trans ((congrArg componentOf e).trans (central_spec _)))
  have t := (centers_total.summable.comp_injective j).tendsto_atTop_zero
  simpa only [Function.comp_def,central_spec] using t

public structure NearDisks (c : ℂ) (V : ℕ → ↑components) : Prop where
  inj : Injective V
  near : ∃ K : ℕ, ∃ᶠ j in atTop, ∃ z : ℂ, ∃ r : ℝ, 0 < r ∧ ball z r ⊆ (V j).val ∧
      dist c z ≤ K*r

namespace NearDisks

variable (h : NearDisks c V)
include h

public lemma small :
    ∃ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, ∃ z : ℂ, ∃ r : ℝ,
      0 < r ∧ r ≤ ε ∧ ball z r ⊆ (V j).val ∧ dist c z ≤ K*r := by
  obtain ⟨K,u⟩ := h.near
  refine ⟨K,fun ε p ↦ ?_⟩
  apply (u.and_eventually ((area_zero h.inj).eventually
    (gt_mem_nhds (show 0 < ε^2*π by positivity)))).mono
  rintro j ⟨⟨z,r,v,t,x⟩,y⟩
  have l := (area_disk v t).trans_lt y
  have k := lt_of_mul_lt_mul_right l Real.pi_pos.le
  exact ⟨z,r,v,by nlinarith,t,x⟩

public lemma outside : c ∉ attracting := by
  intro e
  rw [← components_cover] at e
  obtain ⟨U,v⟩ := mem_iUnion.mp e
  obtain ⟨s,p,b⟩ := Metric.mem_nhds_iff.mp ((component_open U.property).mem_nhds v)
  obtain ⟨K,t⟩ := h.small
  have w : ∀ᶠ n in atTop, V n ≠ U := by
    by_cases u : ∃ m, V m = U
    · obtain ⟨m,rfl⟩ := u
      exact (eventually_gt_atTop m).mono fun _ l ↦ h.inj.ne l.ne'
    exact Eventually.of_forall fun j f ↦ u ⟨j,f⟩
  obtain ⟨j,⟨z,r,a,l,m,g⟩,y⟩ := ((t (s/(K+1:ℝ)) (by positivity)).and_eventually w).exists
  have d := (le_div_iff₀ (by positivity)).mp l
  have e : z ∈ ball c s := by rw [mem_ball,dist_comm]; linarith
  exact disjoint_left.mp (components_disjoint (V j).property U.property
    (fun e ↦ y (Subtype.ext e))) (m (mem_ball_self a)) (b e)

public lemma porous : ¬ ThickAt attractingᶜ c := by
  intro f
  obtain ⟨K,t⟩ := h.small
  obtain ⟨δ,p,g⟩ := f (2*K)
  obtain ⟨_,z,r,v,l,m,d⟩ := (t δ p).exists
  obtain ⟨x,e,y⟩ := g (r/2) (half_pos v) (by linarith) z (by push_cast; linarith)
  apply e
  rw [← components_cover]
  exact mem_iUnion.mpr ⟨_,m (mem_ball.mpr (y.trans_lt (half_lt_self v)))⟩

end NearDisks

public theorem disks_null : volume {c : ℂ | ∃ V, NearDisks c V} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [(ae_restrict_iff' attracting_open.measurableSet.compl).mp
    (thick_ae attractingᶜ)] with c h k
  obtain ⟨_,w⟩ := k
  exact w.porous (h w.outside)

public theorem frequent_access (i : Injective V)
    (v : ∃ᶠ j in atTop, ∃ b r, AccessAt (V j) c b r) : NearDisks c V := by
  refine ⟨i,48,v.mono ?_⟩
  rintro j ⟨b,r,t⟩
  refine ⟨_,_,t.positive,t.disk,?_⟩
  simpa using t.near

end NeutralCycle

end
end MandelbrotArea.Periods
