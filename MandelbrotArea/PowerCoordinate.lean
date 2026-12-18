module

public import MandelbrotArea.ShortPartial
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
# Power coordinates at a branch point

Factor the analytic germ and take an analytic root of the unit.
The two inverse germs are retained for transporting local assertions.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {c p : ℂ} {d : ℕ} {G Y φ : ℂ → ℂ}

public structure Coordinate (G : ℂ → ℂ) (c p : ℂ) (d : ℕ) (φ Y : ℂ → ℂ) : Prop where
  pos : 0 < d
  an : AnalyticAt ℂ φ p
  zero : φ p = 0
  regular : deriv φ p ≠ 0
  analytic : AnalyticAt ℂ Y 0
  base : Y 0 = p
  left : ∀ᶠ z in 𝓝 p, Y (φ z) = z
  right : ∀ᶠ u in 𝓝 0, φ (Y u) = u
  normal : ∀ᶠ u in 𝓝 0, G (Y u) = c+u^d

public theorem coordinate (an : AnalyticAt ℂ G p) (base : G p = c)
    (varies : ¬ G =ᶠ[𝓝 p] fun _ ↦ c) :
    ∃ d φ Y, Coordinate G c p d φ Y := by
  have nonconstant : ¬ ∀ᶠ z in 𝓝 p, G z - c = 0 :=
    fun h ↦ varies (h.mono fun _ hz ↦ sub_eq_zero.mp hz)
  obtain ⟨d,g,ga,gn,form⟩ :=
    (an.sub analyticAt_const).exists_eventuallyEq_pow_smul_nonzero_iff.mpr nonconstant
  have d0 : d ≠ 0 := by
    intro l
    have s := form.self_of_nhds
    simp [base,l] at s
    exact gn s.symm
  obtain ⟨r,hr,v⟩ := Metric.eventually_nhds_iff.mp
    (ga.eventually_analyticAt.and (ga.continuousAt.eventually (eventually_ne_nhds gn)))
  have b : AnalyticOnNhd ℂ g (ball p r) := fun _ h ↦ (v h).1
  obtain ⟨w,wa,e,t⟩ := b.exists_root (fun _ h ↦ (v h).2) d0
  have w0 := wa p (mem_ball_self hr)
  let φ (z : ℂ) := (z-p)*w z
  have fa : AnalyticAt ℂ φ p := (analyticAt_id.sub analyticAt_const).mul w0
  have fz : φ p = 0 := by simp [φ]
  have fd : deriv φ p ≠ 0 := by
    have s := (((hasDerivAt_id' p).sub_const p).fun_mul w0.differentiableAt.hasDerivAt).deriv
    unfold φ
    rw [s,sub_self,zero_mul,add_zero,one_mul,e]
    exact Complex.exp_ne_zero _
  obtain ⟨Y,ya,y0,l,s⟩ := scalar fa fz fd
  refine ⟨d,φ,Y,Nat.pos_of_ne_zero d0,fa,fz,fd,ya,y0,l,s,?_⟩
  have h : Tendsto Y (𝓝 0) (𝓝 p) := y0 ▸ ya.continuousAt
  filter_upwards [s,h.eventually form,h.eventually (ball_mem_nhds p hr)] with u su vu hu
  change G (Y u) - c = (Y u-p)^d • g (Y u) at vu
  rw [smul_eq_mul,t _ hu,← mul_pow,show (Y u-p)*w (Y u) = u from su] at vu
  exact (sub_eq_iff_eq_add'.mp vu)

namespace Coordinate

variable (s : Coordinate G c p d φ Y)
include s

public lemma back : Tendsto Y (𝓝 0) (𝓝 p) := s.base ▸ s.analytic.continuousAt
public lemma forth : Tendsto φ (𝓝 p) (𝓝 0) := s.zero ▸ s.an.continuousAt

public lemma nonsingular : deriv Y 0 ≠ 0 := by
  have e := (s.an.differentiableAt.hasDerivAt.comp_of_eq 0
    s.analytic.differentiableAt.hasDerivAt s.base.symm).unique
    ((hasDerivAt_id' _).congr_of_eventuallyEq s.right)
  exact right_ne_zero_of_mul (e.symm ▸ one_ne_zero)

public lemma branch (an : AnalyticAt ℂ G p) (h : deriv G p = 0) : 1 < d := by
  have e := (an.differentiableAt.hasDerivAt.comp_of_eq 0
    s.analytic.differentiableAt.hasDerivAt s.base.symm).unique
    (((hasDerivAt_pow d 0).const_add c).congr_of_eventuallyEq s.normal)
  have l := s.pos
  by_contra! v
  have u : d = 1 := by omega
  simp [u,h] at e

end Coordinate

end NeutralCycle

end
end MandelbrotArea.Periods
