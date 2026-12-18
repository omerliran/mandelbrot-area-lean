module

public import MandelbrotArea.CollisionSlope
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

/-!
# Matching the orders of the parameter and the multiplier

In power coordinates, both the displacement of the parameter and the
excess multiplier vanish to order d. The quotient has an explicit
nonzero value at the collision.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {a : ↑centers} {c p : ℂ} {m k d : ℕ} {G φ Y : ℂ → ℂ}

@[expose] public def liftedWeight (a : ↑centers) (G Y : ℂ → ℂ) (u : ℂ) :=
  mulAt (G (Y u)) (Y u) (index a+1)

@[expose] public def rate (c p : ℂ) (m k d : ℕ) :=
  -(mulAt c p m - 1)*dc (quotient m k) (c,p)*d

public structure Expansion (d : ℕ) (B L : ℂ → ℂ) : Prop where
  pos : 0 < d
  an : AnalyticAt ℂ B 0
  ct : ContinuousAt L 0
  nz : L 0 ≠ 0
  form : ∀ᶠ u in 𝓝 0, B u = 1 + u^d * L u

namespace Parametrizes
variable (h : Parametrizes a c p m k G) (s : Coordinate G c p d φ Y)
include h s

public lemma regular_rate : rate c p m k d ≠ 0 :=
  mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h.different)) h.transverse)
    (Nat.cast_ne_zero.mpr s.pos.ne')

public theorem expansion :
    ∃ L, Expansion d (liftedWeight a G Y) L ∧ L 0 = rate c p m k d := by
  let C (u : ℂ) := (G (Y u),Y u)
  have v : C 0 = (c,p) := by simp [C,s.base,h.base]
  have an : AnalyticAt ℂ C 0 :=
    (h.analytic.comp_of_eq s.analytic s.base).prod s.analytic
  let f := short m G ∘ Y
  have f0 : f 0 = 0 := by rw [show f 0 = short m G (Y 0) from rfl,s.base,h.starts]
  have t := h.short_deriv.comp_of_eq 0 s.analytic.differentiableAt.hasDerivAt s.base.symm
  have j : AnalyticAt ℂ f 0 := ((an_move m _).comp an).sub s.analytic
  let L (u : ℂ) := -(dslope f 0 u)*dc (quotient m k) (C u)*d / deriv Y u
  have y0 : L 0 = rate c p m k d := by
    unfold L rate
    rw [dslope_same,t.deriv,v]
    have ne := s.nonsingular
    field_simp
  have u : ContinuousAt (fun x ↦ dc (quotient m k) (C x)) 0 :=
    ((an_quotient m k (C 0)).fderiv.continuousAt.comp an.continuousAt).clm_apply
      continuousAt_const
  have n : (G ∘ Y) =ᶠ[𝓝 0] (fun x ↦ c+x^d) := s.normal
  refine ⟨L,⟨s.pos,(an_weight (index a+1) _).comp an,
    ((((j.dslope (c:=0)).continuousAt.neg.mul u).mul continuousAt_const).div s.analytic.deriv.continuousAt
      s.nonsingular),y0 ▸ h.regular_rate s,?_⟩,y0⟩
  filter_upwards [s.back.eventually h.formula,s.analytic.eventually_analyticAt,
    s.back.eventually h.analytic.eventually_analyticAt,n.deriv,
    s.analytic.deriv.continuousAt.eventually (eventually_ne_nhds s.nonsingular)]
      with z ez yz gz dz ne
  have eq : deriv G (Y z) * deriv Y z = (d:ℂ) * z^(d-1) := by
    rw [← (gz.differentiableAt.hasDerivAt.comp z yz.differentiableAt.hasDerivAt).deriv,
      dz,((hasDerivAt_pow d z).const_add c).deriv]
  have v := sub_smul_dslope f 0 z
  rw [sub_zero,smul_eq_mul,f0,sub_zero] at v
  apply sub_eq_iff_eq_add'.mp
  rw [liftedWeight,ez,show short m G (Y z) = f z from rfl,← v,
    show deriv G (Y z) = _ from (eq_div_iff ne).mpr eq]
  unfold L C
  rw [show z^d = z^(d-1)*z by rw [← pow_succ,Nat.sub_add_cancel s.pos]]
  ring

public lemma along :
    ∀ᶠ u in 𝓝 0, point (c+u^d) (Y u) (index a + 1) = Y u ∧
      mulAt (c+u^d) (Y u) (index a+1) = liftedWeight a G Y u := by
  filter_upwards [s.normal,s.back.eventually h.returns] with u e t
  rw [← e]
  exact ⟨t,rfl⟩

end Parametrizes

end NeutralCycle

end
end MandelbrotArea.Periods
