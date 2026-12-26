module

public import MandelbrotArea.EdgePoissonTrace
public import MandelbrotArea.EdgePoissonRigid
public import MandelbrotArea.EdgePoissonPatch
public import MandelbrotArea.EdgePoissonScalar
public import MandelbrotArea.EdgePoissonOdd
public import MandelbrotArea.EdgePoissonDomain
public import MandelbrotArea.EdgePoissonTransfer

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

public import Ray.Schwarz.Mobius
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Convex.Contractible

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.AbsMax
public import Ray.Analytic.ConjConj
public import Mathlib.Topology.Piecewise

/-!
# Reflection through the lower edge without a prescribed argument
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

  {R ε : ℝ} {C u v : ℂ → ℂ}

  {h₁ h₂ V₁ V₂ : ℂ → ℝ}

/-- A scalar correction with boundary value one is a unit constant.
This avoids asserting that the original function already has a trace. -/
public theorem HalfData.constant (d : HalfData R u h₁) (w : RealTrace R h₁ g V₁) :
    ∃ b : ℂ, ‖b‖ = 1 ∧ ∀ z ∈ upperPart R, corrected u g z = b := by
  have t := d.adjust_cont w
  have r := d.adjust_one w
  obtain ⟨b,e⟩ := norm_rigid (upper_open R) (upper_connected d.pos)
    (upper_compact R) (upper_subset R) (d.correct_regular w)
    (fun _ i => d.correct_ne g i) t (d.adjust_norm w) r
  refine ⟨b,?_,e⟩
  have j : (0:ℂ) ∈ upperClosed R := ⟨mem_closedBall_self d.pos.le,by simp⟩
  have k : (0:ℂ) ∉ upperPart R := by simp [upperPart]
  have : (𝓝[upperPart R] (0:ℂ)).NeBot := mem_closure_iff_clusterPt.mp (upper_limit d.pos)
  have l : Tendsto (fun _ : ℂ => ‖b‖) (𝓝[upperPart R] 0) (𝓝 1) := by
    rw [← r 0 j k]
    apply ((t _ j).mono (upper_subset R)).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with z i
    exact (d.adjust_norm w z i).trans (congrArg norm (e z i))
  exact tendsto_nhds_unique tendsto_const_nhds l

/-- Reflect by constructing an odd harmonic extension of the log modulus. -/
public theorem HalfData.across (d : HalfData R u h₁) :
    ∃ f : ℂ → ℂ, Across 0 R u f := by
  obtain ⟨g,V,w⟩ := dirichlet d.pos d.scalar
  obtain ⟨b,q,e⟩ := d.constant w
  let F := fun z => b * Complex.exp (oddReal g z)
  refine ⟨F,d.pos,fun z i => analyticAt_const.mul (odd_regular w.analytic z i).cexp,?_,?_⟩
  · intro z i j
    show b * Complex.exp (oddReal g z) = u z
    rw [← e _ ⟨i,j⟩,corrected,mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]
  intro z _
  unfold F
  rw [map_mul,← Complex.exp_conj,odd_reflection,mul_mul_mul_comm,← Complex.exp_add,
      add_neg_cancel,Complex.exp_zero,mul_one,Complex.mul_conj',q]
  norm_num

/-- Collar reflection at each point of the lower edge. -/
public theorem reflect_band (p : 0 < ε) (a : AnalyticOnNhd ℂ u (band ε))
    (d : ∀ z : ℂ, z.im = 0 → Tendsto (fun w => ‖u w‖) (𝓝[band ε] z) (𝓝 1))
    (i : x.im = 0) :
    ∃ R : ℝ, R < ε ∧ ∃ g : ℂ → ℂ, Across x R u g := by
  obtain ⟨R,r,t,h,l,e,j⟩ := patch_norm p a.continuousOn d i
  have k : HalfData R (fun z => u (x + z)) h :=
    ⟨r,fun _ m => (a _ (upper_band t i m)).comp (analyticAt_const.add analyticAt_id),l,e,j⟩
  obtain ⟨g,w⟩ := k.across
  exact ⟨R,t,_,w.translate i⟩

public theorem Port.reflect (k : Port U C R ε) (p : Projection U P)
    (l : Raises P (C ∘ wind) (band ε) u) (i : x.im = 0) :
    ∃ r : ℝ, r < ε ∧ ∃ g : ℂ → ℂ, Across x r u g :=
  reflect_band k.thick l.analytic (fun _ m => k.edge p l m) i

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
