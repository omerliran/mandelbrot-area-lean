module

public import MandelbrotArea.MovingRadius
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
# One full pullback of a trapping disk

Lift the last n steps first. The remaining step either admits an
ordinary inverse disk or uses the full preimage by squaring. In
both cases the new disk contains the original trapping disk.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

namespace BasinDisk

variable (d : BasinDisk c p n g V)
include d

public lemma ordinary (a : AnalyticOnNhd ℂ f disk) (z : f 0 = p)
    (e : ∀ z ∈ disk, (quad c)^[n+1] (f z) = g z) :
    BasinDisk c p n f (f '' disk) ∧
      ‖mulAt c p (n+1)‖*‖deriv f 0‖ = ‖deriv g 0‖ := by
  have t : MapsTo ((quad c)^[n+1] ∘ g) disk V := d.stable.comp d.chart.bij.mapsTo
  have y := on_sheet d.chart a e d.chart.analytic (d.at_zero.trans z.symm) t
  have s : V ⊆ f '' disk := d.chart.bij.image_eq ▸ image_subset_iff.mpr y
  constructor
  · apply d.enlarge (lift_chart d.chart a e) z s
    rintro _ ⟨w,hw,rfl⟩
    rw [e w hw]
    exact d.chart.bij.mapsTo hw
  · have k : (quad c)^[n+1] ∘ f =ᶠ[𝓝 0] g := by
      filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with w hw
      exact e _ hw
    have l := k.deriv_eq
    rw [deriv_comp _ (state _ _ _).2.differentiableAt
      (a _ Charts.center_mem).differentiableAt,z,(state _ _ _).2.deriv] at l
    rw [← norm_mul,mulAt,l]

public lemma branched (h : Phase c p n) (a : AnalyticOnNhd ℂ f disk) (z : f 0 = quad c p)
    (e : ∀ z ∈ disk, (quad c)^[n] (f z) = g z) (t : c ∈ f '' disk) :
    ∃ U φ ψ w, Pull c p n U V φ ψ w := by
  have m : MapsTo ((quad c)^[n] ∘ (quad c ∘ g)) disk V := by
    rw [← comp_assoc,← iterate_succ]
    exact d.stable.comp d.chart.bij.mapsTo
  have j : AnalyticOnNhd ℂ (quad c ∘ g) disk :=
    fun x hx ↦ ((d.chart.analytic _ hx).fun_pow 2).fun_add analyticAt_const
  have y := on_sheet d.chart a e j (by rw [comp_apply,d.at_zero,z]) m
  have sub : MapsTo (quad c) V (f '' disk) := by
    rw [← d.chart.bij.image_eq]
    rintro _ ⟨w,hw,rfl⟩
    exact y hw
  obtain ⟨x,hx,l⟩ := t
  have b := mem_ball_zero_iff.mp hx
  have v : AnalyticOnNhd ℂ (mobius x) disk :=
    fun w hw ↦ (contDiffAt_mobius (n := ⊤) b (mem_ball_zero_iff.mp hw)).analyticAt
  let ψ := g ∘ mobius x
  have r : DiskMap ψ V := DiskMap.of_bij
    (fun w hw ↦ (d.chart.analytic _ (mapsTo_mobius b hw)).comp (v _ hw))
    (d.chart.bij.comp (bijOn_mobius b))
  let k := fun w ↦ f (mobius x w) - c
  have o : AnalyticOnNhd ℂ k disk :=
    fun w hw ↦ ((a _ (mapsTo_mobius b hw)).comp (v _ hw)).sub analyticAt_const
  have i : InjOn k disk := fun _ hu _ hv eq ↦ injOn_mobius b hu hv
    ((lift_chart d.chart a e).bij.injOn (mapsTo_mobius b hu) (mapsTo_mobius b hv)
      (sub_left_injective eq))
  obtain ⟨φ,s,u,eq⟩ := square_chart o i (by simp [k,l])
  have incl : V ⊆ squarePre (k '' disk) := by
    intro w hw
    obtain ⟨t,ht,htw⟩ := sub hw
    obtain ⟨j,hj,q⟩ := (bijOn_mobius b).surjOn ht
    refine ⟨j,hj,?_⟩
    change f (mobius x j) - c = w^2
    rw [q,htw,quad,add_sub_cancel_right]
  have rr : ∀ t ∈ disk, (quad c)^[n+1] (φ t) = ψ (t^2) := by
    intro t ht
    rw [iterate_succ_apply,quad,eq _ ht,show k _ = _ from rfl,sub_add_cancel]
    exact e _ (mapsTo_mobius b (disk_square ht))
  obtain ⟨w,hw,val⟩ := s.bij.surjOn (incl (d.at_zero ▸ d.chart.bij.mapsTo Charts.center_mem))
  refine ⟨_,φ,ψ,w,⟨s,r,u,rr⟩,incl,hw,val,?_⟩
  rw [← rr w hw,val,h.cycle.fix]

public theorem pull (h : Phase c p n) :
    (∃ f U, BasinDisk c p n f U ∧ ‖mulAt c p (n+1)‖*‖deriv f 0‖ = ‖deriv g 0‖) ∨
      (∃ U φ ψ w, Pull c p n U V φ ψ w) := by
  have t : (quad c)^[n] (quad c p) = g 0 := by
    rw [← iterate_succ_apply,h.cycle.fix,d.at_zero]
  obtain ⟨l,a,z,e⟩ := regular_lift d.chart.analytic (d.avoids h) le_rfl t
  by_cases k : c ∈ l '' disk
  · exact Or.inr (d.branched h a z e k)
  obtain ⟨r,u,v,y⟩ := root_chart a z (fun x hx ne ↦ k ⟨x,hx,sub_eq_zero.mp ne⟩)
  exact Or.inl ⟨r,_,d.ordinary u v (fun x hx ↦ by rw [iterate_succ_apply,y _ hx,e _ hx])⟩

end BasinDisk

end
end MandelbrotArea.Periods.ReturnJet
