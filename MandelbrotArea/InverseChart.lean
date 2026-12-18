module

public import MandelbrotArea.QuotientCycle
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

/-!
# Analytic charts for two marked equations

The first coordinate is an equation to be set equal to zero.
The second coordinate is a local parameter.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]

public theorem invert {f : E → E} {x y : E} (a : AnalyticAt ℂ f x) (e : f x = y)
    (ker : ∀ z, fderiv ℂ f x z = 0 → z = 0) :
    ∃ g : E → E, AnalyticAt ℂ g y ∧ g y = x ∧ (∀ᶠ u in 𝓝 x, g (f u) = u) ∧
      ∀ᶠ v in 𝓝 y, f (g v) = v := by
  subst y
  let L := fderiv ℂ f x
  have t : Injective L := fun u v h ↦
    sub_eq_zero.mp (ker (u-v) (by rw [map_sub,h,sub_self]))
  have d : Bijective L := ⟨t,(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp t⟩
  let i := (LinearEquiv.ofBijective L.toLinearMap d).toContinuousLinearEquiv
  have g : HasStrictFDerivAt f i.toContinuousLinearMap x := a.hasStrictFDerivAt
  let P := g.toOpenPartialHomeomorph _
  have y : x ∈ P.source := g.mem_toOpenPartialHomeomorph_source
  exact ⟨P.symm,P.analyticAt_symm' (i := i) y a rfl,P.left_inv y,
    (P.open_source.eventually_mem y).mono (fun _ ↦ P.left_inv),
    (P.open_target.eventually_mem (P.map_source y)).mono (fun _ ↦ P.right_inv)⟩

end

public theorem scalar {f : ℂ → ℂ} {x y : ℂ} (a : AnalyticAt ℂ f x) (e : f x = y)
    (n : deriv f x ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g y ∧ g y = x ∧ (∀ᶠ u in 𝓝 x, g (f u) = u) ∧
      ∀ᶠ v in 𝓝 y, f (g v) = v := by
  apply invert a e
  intro z hz
  have l : fderiv ℂ f x z = z * deriv f x := by
    have k := map_smul (fderiv ℂ f x) z (1:ℂ)
    rw [smul_eq_mul,mul_one,smul_eq_mul] at k
    exact k
  exact (mul_eq_zero.mp (l.symm.trans hz)).resolve_right n

public theorem chart {f : ℂ × ℂ → ℂ × ℂ} {x : ℂ × ℂ} {y : ℂ}
    (a : AnalyticAt ℂ f x) (e : f x = (0,y))
    (ker : ∀ z, fderiv ℂ f x z = 0 → z = 0) :
    ∃ g : ℂ → ℂ × ℂ, AnalyticAt ℂ g y ∧ g y = x ∧
      (∀ᶠ u in 𝓝 x, (f u).1 = 0 → g (f u).2 = u) ∧
      ∀ᶠ v in 𝓝 y, f (g v) = (0,v) := by
  obtain ⟨h,b,z,s,t⟩ := invert a e ker
  have d : AnalyticAt ℂ (fun u : ℂ ↦ ((0:ℂ),u)) y := analyticAt_const.prod analyticAt_id
  refine ⟨fun u ↦ h (0,u),b.comp_of_eq d rfl,z,?_,d.continuousAt.eventually t⟩
  filter_upwards [s] with v hv e'
  rwa [← e',Prod.mk.eta]

variable {H : ℂ × ℂ → ℂ} {x : ℂ × ℂ}

@[expose] public def dc (H : ℂ × ℂ → ℂ) (x : ℂ × ℂ) := fderiv ℂ H x (1,0)
@[expose] public def dz (H : ℂ × ℂ → ℂ) (x : ℂ × ℂ) := fderiv ℂ H x (0,1)

public lemma split (H : ℂ × ℂ → ℂ) (x v : ℂ × ℂ) :
    fderiv ℂ H x v = dc H x * v.1 + dz H x * v.2 := by
  have t := map_add (fderiv ℂ H x) (v.1 • ((1:ℂ),(0:ℂ))) (v.2 • ((0:ℂ),(1:ℂ)))
  rw [map_smul,map_smul] at t
  simpa [Prod.smul_mk,dc,dz,mul_comm,Prod.mk_add_mk] using t

public lemma parameter_kernel (a : AnalyticAt ℂ H x) (s : dz H x ≠ 0) :
    ∀ v, fderiv ℂ (fun z ↦ (H z,z.1)) x v = 0 → v = 0 := by
  intro v hv
  rw [(a.differentiableAt.hasFDerivAt.prodMk hasFDerivAt_fst).fderiv] at hv
  change (fderiv ℂ H x v,v.1) = (0,0) at hv
  rw [Prod.mk.injEq] at hv
  apply Prod.ext hv.2
  have y := hv.1
  rw [split,hv.2,mul_zero,zero_add] at y
  exact (mul_eq_zero.mp y).resolve_left s

public lemma chart_parameter (a : AnalyticAt ℂ H x) (e : H x = 0) (s : dz H x ≠ 0) :
    ∃ g : ℂ → ℂ × ℂ, AnalyticAt ℂ g x.1 ∧ g x.1 = x ∧
      (∀ᶠ u in 𝓝 x, H u = 0 → g u.1 = u) ∧
      ∀ᶠ v in 𝓝 x.1, (H (g v),(g v).1) = (0,v) := by
  exact chart (a.prod analyticAt_fst) (Prod.ext e rfl) (parameter_kernel a s)

public lemma chart_mark (a : AnalyticAt ℂ H x) (e : H x = 0) (s : dc H x ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G x.2 ∧ G x.2 = x.1 ∧
      (∀ᶠ u in 𝓝 x, H u = 0 → G u.2 = u.1) ∧
      ∀ᶠ v in 𝓝 x.2, H (G v,v) = 0 := by
  have ker (v : ℂ × ℂ) (hv : fderiv ℂ (fun z ↦ (H z,z.2)) x v = 0) : v = 0 := by
    rw [(a.differentiableAt.hasFDerivAt.prodMk hasFDerivAt_snd).fderiv] at hv
    change (fderiv ℂ H x v,v.2) = (0,0) at hv
    rw [Prod.mk.injEq] at hv
    have y := hv.1
    rw [split,hv.2,mul_zero,add_zero] at y
    exact Prod.ext ((mul_eq_zero.mp y).resolve_left s) hv.2
  obtain ⟨g,b,l,r,t⟩ := chart (a.prod analyticAt_snd) (Prod.ext e rfl) ker
  refine ⟨fun v ↦ (g v).1,analyticAt_fst.comp b,congrArg Prod.fst l,
    r.mono (fun _ hv h ↦ congrArg Prod.fst (hv h)),?_⟩
  filter_upwards [t] with v hv
  change (H (g v),(g v).2) = (0,v) at hv
  rw [Prod.mk.injEq] at hv
  exact (congrArg H (show ((g v).1,v) = g v from Prod.ext rfl hv.2.symm)).trans hv.1

end NeutralCycle

end
end MandelbrotArea.Periods
