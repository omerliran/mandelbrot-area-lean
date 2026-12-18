module

public import MandelbrotArea.LongRays
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform landing of dynamical rays

A finite critical orbit disjoint from zero gives a continuous
landing map on the entire unit circle.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip

@[expose] public def land (c w : ℂ) := limUnder (𝓝[>] (0:ℝ)) (path c w)

section
variable (h : Shrinking c)

include h

public theorem Shrinking.approaches (k : ‖w‖ = 1) :
    Tendsto (path c w) (𝓝[>] 0) (𝓝 (land c w)) := by
  have H : Cauchy (map (path c w) (𝓝[>] 0)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε p ↦ ?_⟩
    obtain ⟨a,d,F⟩ := Shrinking.long h p
    refine ⟨path c w '' Ioc 0 a,image_mem_map (Ioc_mem_nhdsGT d),?_⟩
    rintro _ ⟨t,⟨v,l⟩,rfl⟩ _ ⟨u,⟨q,b⟩,rfl⟩
    rcases le_total t u with i|i
    · exact F w k t u v i b
    · rw [dist_comm]
      exact F w k u t q i l
  obtain ⟨x,t⟩ := cauchy_map_iff_exists_tendsto.mp H
  rw [land,t.limUnder_eq]
  exact t

public theorem Shrinking.near_land (p : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ w : ℂ, ‖w‖ = 1 → ∀ t : ℝ, 0 < t → t ≤ a →
      dist (land c w) (path c w t) < ε := by
  obtain ⟨a,d,F⟩ := Shrinking.long h (half_pos p)
  refine ⟨a,d,fun w k t v l ↦ lt_of_le_of_lt ?_ (half_lt_self p)⟩
  apply le_of_tendsto ((Shrinking.approaches h k).dist tendsto_const_nhds)
  filter_upwards [Ioc_mem_nhdsGT v] with u m using (F w k u t m.1 m.2 l).le

public theorem Shrinking.uniform_landing :
    TendstoUniformlyOn (fun t w ↦ path c w t) (land c) (𝓝[>] (0:ℝ)) (sphere 0 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε p
  obtain ⟨a,d,f⟩ := Shrinking.near_land h p
  filter_upwards [Ioc_mem_nhdsGT d] with t v w k using f w (by simpa using k) t v.1 v.2

public theorem Shrinking.continuous_land : ContinuousOn (land c) (sphere 0 1) := by
  apply (Shrinking.uniform_landing h).continuousOn
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t v w m
  exact ((path_cont h.mem (w:=w) (by simpa using m) (show 0 < t from v)).comp
    (f:=fun z : ℂ ↦ (z,t)) (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt

public theorem Shrinking.land_mem (k : ‖w‖ = 1) : land c w ∈ body c := by
  apply (body_iff h.mem).mpr
  have v : Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (continuous_id.tendsto (0:ℝ)).neg.rexp.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  apply tendsto_nhds_unique_of_eventuallyEq
    (((value_cont c).tendsto _).comp (Shrinking.approaches h k)) v
  filter_upwards [self_mem_nhdsWithin] with t m using path_value h.mem k m

public theorem Shrinking.land_iter (k : ‖w‖ = 1) (i : ℕ) :
    point c (land c w) i = land c (w^(2^i:ℕ)) := by
  have t : Tendsto (fun u : ℝ ↦ 2^i*u) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have f : Continuous (fun u : ℝ ↦ 2^i*u) := continuous_const.mul continuous_id
      simpa only [mul_zero] using (f.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with u v using mul_pos (by positivity) v
  have a : Continuous (fun z ↦ point c z i) :=
    (point_continuous i).comp (continuous_const.prodMk continuous_id)
  apply tendsto_nhds_unique_of_eventuallyEq
    ((a.tendsto _).comp (Shrinking.approaches h k)) ((Shrinking.approaches h (elevated k i)).comp t)
  filter_upwards [self_mem_nhdsWithin] with u v using path_iter h.mem k v i

end

variable (h : ReturnJet.finiteCritical c) (e : c ∉ centers)
include h e

public theorem approaches (k : ‖w‖ = 1) :
    Tendsto (path c w) (𝓝[>] 0) (𝓝 (land c w)) :=
  Shrinking.approaches (finite_shrinking h e) k

public theorem near_land (p : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ w : ℂ, ‖w‖ = 1 → ∀ t : ℝ, 0 < t → t ≤ a →
      dist (land c w) (path c w t) < ε :=
  Shrinking.near_land (finite_shrinking h e) p

public theorem uniform_landing :
    TendstoUniformlyOn (fun t w ↦ path c w t) (land c) (𝓝[>] (0:ℝ)) (sphere 0 1) :=
  Shrinking.uniform_landing (finite_shrinking h e)

public theorem continuous_land : ContinuousOn (land c) (sphere 0 1) :=
  Shrinking.continuous_land (finite_shrinking h e)

public theorem land_mem (k : ‖w‖ = 1) : land c w ∈ body c :=
  Shrinking.land_mem (finite_shrinking h e) k

public theorem land_iter (k : ‖w‖ = 1) (i : ℕ) :
    point c (land c w) i = land c (w^(2^i:ℕ)) :=
  Shrinking.land_iter (finite_shrinking h e) k i

end
end MandelbrotArea.Periods.Renorm.Julia
