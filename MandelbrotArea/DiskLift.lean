module

public import MandelbrotArea.BasinDisk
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
# Comparing disk charts by analytic uniqueness

An analytic disk starting on a chosen inverse branch stays on it
as long as its forward image stays in the target. This gives nesting
of the pullbacks and monotonicity of the centered conformal radius.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

public lemma factor_chart (d : DiskMap g V) (a : AnalyticOnNhd ℂ f disk) (s : MapsTo f disk V) :
    ∃ k, AnalyticOnNhd ℂ k disk ∧ MapsTo k disk disk ∧ ∀ z ∈ disk, g (k z) = f z := by
  have h : MapsTo f disk (g '' disk) := d.bij.image_eq.symm ▸ s
  refine ⟨invFunOn g disk ∘ f,?_,fun _ hz ↦ (invFunOn_pos (h hz)).1,
    fun _ hz ↦ (invFunOn_pos (h hz)).2⟩
  intro z hz
  have e : AnalyticAt ℂ (invFunOn g disk) (f z) := by
    obtain ⟨w,hw,eq⟩ := h hz
    rw [← eq]
    exact inverse_analytic isOpen_ball d.bij.injOn hw (d.analytic w hw)
  exact e.comp (a _ hz)

public lemma radius_mono (a : DiskMap f U) (b : DiskMap g V) (s : U ⊆ V)
    (u : f 0 = g 0) : ‖deriv f 0‖ ≤ ‖deriv g 0‖ := by
  obtain ⟨k,an,m,e⟩ := factor_chart b a.analytic (a.bij.mapsTo.mono_right s)
  have k0 := b.bij.injOn (m Charts.center_mem) Charts.center_mem
    ((e 0 Charts.center_mem).trans u)
  have l : MapsTo k disk (closedBall (k 0) 1) := by
    rw [k0]
    exact m.mono_right ball_subset_closedBall
  have r : ‖deriv k 0‖ ≤ 1 := by
    simpa using Complex.norm_deriv_le_div_of_mapsTo_ball
      (fun x hx ↦ (an _ hx).differentiableAt.differentiableWithinAt) l one_pos
  have w : g ∘ k =ᶠ[𝓝 0] f := by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
    exact e z hz
  rw [← w.deriv_eq,deriv_comp _ (b.analytic _ (m Charts.center_mem)).differentiableAt
    (an _ Charts.center_mem).differentiableAt,k0,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) r

public lemma lift_chart (d : DiskMap g V) (a : AnalyticOnNhd ℂ f disk)
    (e : ∀ z ∈ disk, (quad c)^[q] (f z) = g z) : DiskMap f (f '' disk) := by
  apply DiskMap.of_bij a
  apply InjOn.bijOn_image
  exact fun x hx y hy eq ↦ d.bij.injOn hx hy ((e x hx).symm.trans (by rw [eq,e _ hy]))

public lemma on_sheet {b : ℂ → ℂ} (d : DiskMap g V) (a : AnalyticOnNhd ℂ f disk)
    (e : ∀ z ∈ disk, (quad c)^[q] (f z) = g z) (j : AnalyticOnNhd ℂ b disk)
    (u : b 0 = f 0) (m : MapsTo ((quad c)^[q] ∘ b) disk V) :
    MapsTo b disk (f '' disk) := by
  let Q := (quad c)^[q]
  have l := lift_chart d a e
  have i : InjOn Q (f '' disk) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ r
    exact congrArg f (d.bij.injOn hx hy ((e x hx).symm.trans (r.trans (e y hy))))
  have t : AnalyticOnNhd ℂ (Q ∘ b) disk :=
    fun x hx ↦ (iterate_entire c q _ (mem_univ _)).comp (j _ hx)
  obtain ⟨k,r,v,y⟩ := factor_chart d t m
  have h : AnalyticOnNhd ℂ (f ∘ k) disk := fun z hz ↦ (a _ (v hz)).comp (r z hz)
  have w : ∀ᶠ x in 𝓝 0, b x ∈ f '' disk :=
    (j 0 Charts.center_mem).continuousAt.eventually
      ((l.openImage disk isOpen_ball Subset.rfl).eventually_mem ⟨0,Charts.center_mem,u.symm⟩)
  have eq : f ∘ k =ᶠ[𝓝 0] b := by
    filter_upwards [w,ball_mem_nhds (0:ℂ) one_pos] with x hx t
    exact i (mem_image_of_mem f (v t)) hx ((e _ (v t)).trans (y _ t))
  have sub := h.eqOn_of_preconnected_of_eventuallyEq j (convex_ball _ _).isPreconnected
    Charts.center_mem eq
  exact fun x hx ↦ ⟨_,v hx,sub hx⟩

end
end MandelbrotArea.Periods.ReturnJet
