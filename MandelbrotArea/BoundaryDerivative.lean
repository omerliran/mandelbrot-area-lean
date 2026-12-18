module

public import MandelbrotArea.IntoParent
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

/-!
# The inverse multiplier is regular away from multiplier one

A vertical tangent would force the marked point velocity to vanish
because the return multiplier differs from one. The second marked
equation then cannot have velocity one.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

open Arc
variable {n : ℕ} {c p b : ℂ} {f : ℂ → ℂ × ℂ}

public theorem nonvertical (an : AnalyticAt ℂ f b) (v : f b = (c,p))
    (e : ∀ᶠ z in 𝓝 b, cycleSystem n (f z) = (0,z)) (l : b ≠ 1) :
    deriv (proj f) b ≠ 0 := by
  have t := (cycleSystem_analytic n (c,p)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq b
    an.differentiableAt.hasDerivAt v.symm
  have h := t.unique (((hasDerivAt_const b (0:ℂ)).prodMk
    (hasDerivAt_id' b)).congr_of_eventuallyEq e)
  have m := e.self_of_nhds
  rw [v] at m
  have r : mulAt c p (n+1) = b := congrArg Prod.snd m
  intro z
  have k := (hasFDerivAt_fst (𝕜:=ℂ) (p:=f b)).comp_hasDerivAt b an.differentiableAt.hasDerivAt
  have u : (deriv f b).1 = 0 := k.deriv.symm.trans z
  have y := congrArg Prod.fst h
  rw [tangent_eq] at y
  dsimp only at y
  rw [u,tangent_zero,r,← sub_one_mul] at y
  have j : deriv f b = 0 := Prod.ext u ((mul_eq_zero.mp y).resolve_left (sub_ne_zero.mpr l))
  rw [j,map_zero] at h
  exact zero_ne_one (congrArg Prod.snd h)

public theorem regular_angle (U : ↑components) (t : ‖b‖ = 1) (l : b ≠ 1) :
    deriv (extended U) b ≠ 0 := by
  let B := inverseBranch (central U)
  obtain ⟨⟨c,p⟩,v,s⟩ := exists_boundary B t
  have a := ((compact B).2 v).1
  obtain ⟨r,p0,q,f,w,m,k,e⟩ := extend B v s (regular a s t l)
  have A : Arc U b r (proj f) := by
    refine ⟨t,p0,q,fun _ hz ↦ analyticAt_fst.comp (w _ hz),
      fun _ hz ↦ congrArg Prod.fst (e hz),fun z hz ↦ ⟨(f z).2,?_⟩⟩
    have v := k z hz
    rw [index,central_spec] at v
    exact v
  have h : extended U =ᶠ[𝓝 b] proj f := mem_of_superset (ball_mem_nhds _ p0)
    (fun _ y ↦ A.local_eq y)
  rw [h.deriv_eq]
  exact nonvertical (n:=index (central U)) (w _ (mem_ball_self p0)) m
    (mem_of_superset (ball_mem_nhds _ p0) k) l

public theorem Contact.nonzero {U V : ↑components} {k : ℕ} {R : ℂ → ℂ}
    (h : Contact U V b k R) : deriv (extended V) 1 ≠ 0 := by
  have l : b ≠ 1 := by
    intro z
    have t := (h.primitive.pow_eq_one_iff_dvd 1).mp (by rw [z,one_pow])
    exact h.many.not_ge (Nat.le_of_dvd one_pos t)
  exact left_ne_zero_of_mul (h.scale ▸
    mul_ne_zero (neg_ne_zero.mpr (norm_pos_iff.mp (by rw [h.unit]; norm_num)))
      (regular_angle U h.unit l))

end NeutralCycle

end
end MandelbrotArea.Periods
