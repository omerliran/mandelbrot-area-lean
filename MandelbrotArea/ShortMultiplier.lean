module

public import MandelbrotArea.MarkedContact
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
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Contractible

/-!
# The repelling multiplier over a satellite component

Parameterize the child by its own multiplier. On the whole interior
the old cycle is repelling, and at the attaching parameter the derivative
of its multiplier in the new coordinate is minus the old multiplier
divided by the square of the period ratio.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {a : ↑centers} {c p : ℂ} {m k : ℕ} {f : ℂ → ℂ × ℂ}

public structure ShortPath (c p : ℂ) (m : ℕ) (f : ℂ → ℂ × ℂ) : Prop where
  an : AnalyticAt ℂ f (mulAt c p m)
  base : f (mulAt c p m) = (c,p)
  eq : ∀ᶠ v in 𝓝 (mulAt c p m),
        point (f v).1 (f v).2 m = (f v).2 ∧ mulAt (f v).1 (f v).2 m = v

@[expose] public def proj (f : ℂ → ℂ × ℂ) (t : ℂ) := (f t).1

public structure Repels (R : ℂ → ℂ) (b : ℂ) (k : ℕ) : Prop where
  unit : ‖b‖ = 1
  many : 1 < k
  analytic : AnalyticOnNhd ℂ R (ball 0 1)
  outside : ∀ t ∈ ball (0:ℂ) 1, 1 < ‖R t‖
  regular : AnalyticAt ℂ R 1
  attachment : R 1 = b
  slope : deriv R 1 * (k:ℂ)^2 = -b

namespace Drop
variable (h : Drop a c p m k)
include h

public lemma nonsingular (u : ShortPath c p m f) : deriv (proj f) (mulAt c p m) ≠ 0 := by
  have y := h.attachment u.an u.base u.eq
  intro z
  change deriv (fun x ↦ (f x).1) (mulAt c p m) = 0 at z
  rw [z,mul_zero,zero_mul,zero_mul] at y
  exact (Nat.cast_ne_zero.mpr (zero_lt_one.trans h.many).ne') y.symm

public theorem repelling (u : ShortPath c p m f) :
    ∃ F R, AtRoot a c p F ∧ Repels R (mulAt c p m) k ∧
      proj f ∘ R =ᶠ[𝓝 1] F ∧
      ∀ t ∈ ball (0:ℂ) 1, ∃ y : ℂ, point ((inverseBranch a).g t) y m = y ∧
        mulAt ((inverseBranch a).g t) y m = R t := by
  let b := mulAt c p m
  obtain ⟨_,F,w,t⟩ := h.scale
  have an : AnalyticAt ℂ (proj f) b := analyticAt_fst.comp u.an
  have b0 : proj f b = c := congrArg Prod.fst u.base
  obtain ⟨I,ia,i0,_,j⟩ := scalar an b0 (h.nonsingular u)
  let g := I ∘ F
  have g0 : g 1 = b := by simp [g,w.value,i0]
  have ga : AnalyticAt ℂ g 1 := ia.comp_of_eq w.analytic w.value
  have gi : Tendsto g (𝓝 1) (𝓝 b) := g0 ▸ ga.continuousAt
  have fg : proj f ∘ g =ᶠ[𝓝 1] F :=
    (show Tendsto F (𝓝 1) (𝓝 c) from w.value ▸ w.analytic.continuousAt).eventually j
  have sg : ∀ᶠ z in 𝓝 1, system m (f (g z)) = (0,F z) := by
    filter_upwards [gi.eventually u.eq,fg] with z ez hz
    exact Prod.ext (sub_eq_zero.mpr ez.1) hz
  obtain ⟨Z,za,y,z⟩ := w.glue h (u.an.comp_of_eq ga g0) sg
  let R := weight m ∘ Z
  have ra : AnalyticOnNhd ℂ R (ball 0 1) := fun v hv ↦ (an_weight _ _).comp (za v hv)
  have pre (t) (ht : t ∈ ball (0:ℂ) 1) : ∃ y : ℂ, point ((inverseBranch a).g t) y m = y ∧
      mulAt ((inverseBranch a).g t) y m = R t := by
    have u := z t ht
    rw [system,displacement,Prod.mk.injEq,sub_eq_zero] at u
    rw [← u.2]
    exact ⟨(Z t).2,u.1,rfl⟩
  have out (t) (ht : t ∈ ball (0:ℂ) 1) : 1 < ‖R t‖ := by
    obtain ⟨_,l,v⟩ := pre _ ht
    rw [← v]
    exact shorter_repels (layer_graph _ ht) h.positive h.shorter l
  have v : R =ᶠ[𝓝 1] g := by
    filter_upwards [y,gi.eventually u.eq] with r hr l
    rw [show R r = weight m (Z r) from rfl,hr]
    exact l.2
  refine ⟨F,R,w,⟨h.unit,h.many,ra,out,ga.congr v.symm,v.eq_of_nhds.trans g0,?_⟩,
    (v.fun_comp (proj f)).trans fg,pre⟩
  have d := (an.differentiableAt.hasDerivAt.comp_of_eq 1
    ga.differentiableAt.hasDerivAt g0.symm).deriv
  rw [fg.deriv_eq] at d
  have sc : deriv F 1 * (k:ℂ)^2 = -b * deriv (proj f) b := t _ u.an u.base u.eq
  rw [v.deriv_eq]
  apply mul_left_cancel₀ (h.nonsingular u)
  rw [← mul_assoc,← d,sc,mul_comm (-b)]

end Drop

end NeutralCycle

end
end MandelbrotArea.Periods
