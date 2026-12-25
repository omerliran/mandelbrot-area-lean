module

public import MandelbrotArea.MovingGermBlend
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Ray.Analytic.Holomorphic

/-!
# The normalized critical point persists under the transverse perturbation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace OrbitPatch
open Renorm Renorm.Recurrence Extremal Motion
open Renorm.Visits.Punctures
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {F G : ℂ → ℂ → ℂ} {Y : ℂ × ℂ → ℂ} {P : ℂ → ℂ}

public lemma ramified (q : QuadraticLike f U V) : deriv f 0 = 0 := by
  obtain ⟨α,β,p,s,z,v⟩ := q.degree_two
  let g := fun x : ℂ ↦ x^2
  have e : f ∘ α =ᶠ[𝓝 0] β ∘ g := by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with x i
    exact v _ i
  have w := e.deriv_eq
  have u := p.analytic 0 Charts.center_mem
  have j := p.bij.injOn.deriv_ne_zero isOpen_ball Charts.center_mem u
  have h : deriv g 0 = 0 := by simp [g]
  have y : DifferentiableAt ℂ g 0 := (show AnalyticAt ℂ g 0 from analyticAt_id.fun_pow 2).differentiableAt
  have bs : DifferentiableAt ℂ β (g 0) := (s.analytic _ (disk_square Charts.center_mem)).differentiableAt
  rw [deriv_comp _ (q.analytic _ (p.bij.mapsTo Charts.center_mem)).differentiableAt
    u.differentiableAt,deriv_comp (0:ℂ) bs y,h,mul_zero,z] at w
  exact (mul_eq_zero.mp w).resolve_right j

/-- The perturbation keeps the critical point at zero for every value of
the transverse parameter. This uses the positive order of the return. -/
public theorem marked (d : Deformation ((quad c)^[n+1]) U w S r H)
    (q : QuadraticLike ((quad c)^[n+1]) U V) (b : (0:ℂ) ∈ filled ((quad c)^[n+1]) U)
    (u : a ∈ ball (0:ℂ) r) (t : ℂ) :
    HasDerivAt (perturb H c n (a,t)) 0 0 := by
  obtain ⟨_,_,_,_,_,m⟩ := d.restrict q b
  have h := (m _ u).1
  have j := (h.analytic 0 h.critical_mem).differentiableAt.hasDerivAt
  rw [ramified h] at j
  have k (x) : HasDerivAt ((quad x)^[n+1]) 0 0 := by
    have r₀ := (iterate_entire x (n+1) 0 (mem_univ _)).differentiableAt.hasDerivAt
    rw [(return_derivatives x n).1] at r₀
    exact r₀
  simpa only [sub_zero,mul_zero,add_zero,perturb,family,Pi.add_apply,Pi.sub_apply] using!
    (j.add (((k (c+t)).sub (k c)).const_mul (1-a))).add_const (a*t)

end OrbitPatch
end
end MandelbrotArea.Periods.Parapuzzle
