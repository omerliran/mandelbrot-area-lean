module

public import MandelbrotArea.FullComponent
public import MandelbrotArea.Split
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The exceptional set splits pointwise

An open ball in the Mandelbrot set either belongs to one
attracting component or consists entirely of exceptional points.
The frontier of the attracting locus is exactly the frontier of M.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnRatio
noncomputable section

open ReturnJet
variable {a c z : ℂ} {n k : ℕ} {r : ℝ}

public lemma belongs {x : ℂ} (h : x ∈ attracting) :
    ∃ b : ↑centers, x ∈ (componentOf b).val := by
  rw [← components_cover] at h
  obtain ⟨U,m⟩ := mem_iUnion.mp h
  obtain ⟨b,rfl⟩ := center_bijection.2 U
  exact ⟨b,m⟩

public theorem saturated (b : ↑centers) {D : Set ℂ} (d : IsPreconnected D)
    (s : D ⊆ interior M) (t : (D ∩ (componentOf b).val).Nonempty) :
    D ⊆ (componentOf b).val := by
  obtain ⟨w,hx,h⟩ := t
  rw [full_component] at h ⊢
  rw [connectedComponentIn_eq h]
  exact d.subset_connectedComponentIn hx s

public theorem component_disk (b : ↑centers) (s : ball z r ⊆ M)
    (t : (ball z r ∩ (componentOf b).val).Nonempty) :
    ball z r ⊆ (componentOf b).val :=
  saturated b (convex_ball z r).isPreconnected (interior_maximal s isOpen_ball) t

public theorem alternative (s : ball z r ⊆ M) :
    (∃ b : ↑centers, ball z r ⊆ (componentOf b).val) ∨ ball z r ⊆ interior exceptional := by
  by_cases v : (ball z r ∩ attracting).Nonempty
  · obtain ⟨x,u,m⟩ := v
    obtain ⟨b,h⟩ := belongs m
    exact Or.inl ⟨b,component_disk b s ⟨x,u,h⟩⟩
  · exact Or.inr (interior_maximal (fun x hx ↦ ⟨s hx,fun h ↦ v ⟨x,hx,h⟩⟩) isOpen_ball)

public theorem at_closure (e : a ∈ interior M) (m : a ∈ closure attracting) :
    a ∈ attracting := by
  obtain ⟨R,p,h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp e)
  obtain ⟨x,d,u⟩ := mem_closure_iff.mp m _ isOpen_ball (mem_ball_self p)
  obtain ⟨b,v⟩ := belongs u
  exact connectedComponentIn_subset _ b.val (component_disk b h ⟨x,d,v⟩ (mem_ball_self p))

public theorem component_frontier (b : ↑centers) :
    frontier (componentOf b).val ⊆ frontier M := by
  rintro x ⟨h,g⟩
  refine ⟨closure_mono (component_sub _) h,fun e ↦ g ?_⟩
  obtain ⟨R,p,m⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp e)
  rw [(component_open (componentOf b).property).interior_eq]
  exact component_disk b m (mem_closure_iff.mp h _ isOpen_ball (mem_ball_self p)) (mem_ball_self p)

public theorem frontier_eq : frontier attracting = frontier M := by
  rw [frontier,attracting_open.interior_eq]
  exact Set.ext fun a ↦ ⟨fun h ↦ ⟨closure_mono all_subset h.1,
    fun e ↦ h.2 (at_closure e h.1)⟩,fun h ↦ ⟨boundary_approximated h,(frontier_subset h).2⟩⟩

public theorem exact_split : exceptional = frontier M ∪ interior exceptional := by
  refine Subset.antisymm ?_ (union_subset frontier_subset interior_subset)
  intro a h
  by_cases e : a ∈ interior M
  · exact Or.inr (hidden_eq ▸ (show a ∈ hidden from ⟨e,fun v ↦ h.2 (at_closure e v)⟩))
  exact Or.inl ⟨subset_closure h.1,e⟩

end
end MandelbrotArea.Periods.ReturnRatio
