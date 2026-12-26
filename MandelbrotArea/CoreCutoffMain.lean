module

public import MandelbrotArea.CoreCutoffSign
public import MandelbrotArea.CoreCutoffCompact
public import MandelbrotArea.CoreCutoffRegion
public import MandelbrotArea.CoreCutoffExhaust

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

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

public import Ray.Schwarz.SchwarzPick

public import Mathlib.MeasureTheory.Function.Jacobian

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The total hyperbolic area bound on the core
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

  {δ : ℝ} {A J : Set ℂ}

  {l h₀ α β : ℝ}

  {L₀ R₀ : ℂ}

  {k a₀ : ℝ}

  {p η : ℝ}

  {L₁ R₁ L₂ R₂ : ℂ} {q p₁ q₁ : ℝ}

  {Idx : Type} {𝒞 : Idx → ℂ → ℂ} {Rₛ eₛ : Idx → ℝ} {i j : Idx}


  {H₀ H₁ : ℂ → ℝ} {A₀ : ℂ}
  {J₀ Lₛ : ℂ → ℂ}

  {G B₀ : ℂ → ℂ}
  {N T : Set ℂ} {χ : ℂ → ℝ}

/-- Every compact part of the core costs at most two pi per end. -/
public theorem Layout.compact_budget [Fintype Idx] (S : Layout Idx) (c : IsCompact T)
    (m : T ⊆ S.core) :
    IntegrableOn (fun z => density S.proj z ^ 2) T ∧
      (∫ z in T, density S.proj z ^ 2) ≤ 2 * π * Fintype.card Idx := by
  obtain ⟨s,B,h⟩ := S.cut_field c m
  obtain ⟨a,t⟩ := h.total
  have e : EqOn (fun z => density S.proj z ^ 2) (fun z => (Faber.bar B z).re) T := by
    intro z j
    have q : Faber.bar B z = Faber.bar (field S.proj) z := by
      rw [Faber.bar,Faber.bar,(h.target z j).fderiv_eq]
    exact (congrArg Complex.re (q.trans (S.cover.bar_field S.domain (m j).1))).symm
  have d : IntegrableOn (Faber.bar B) S.core := a.integrableOn
  have b : 0 ≤ᵐ[volume.restrict S.core] (fun z => (Faber.bar B z).re) := by
    filter_upwards [ae_restrict_mem S.core_closed.measurableSet] with z j
    exact h.real_nonneg j
  refine ⟨(a.re.integrableOn).congr_fun e.symm c.measurableSet,?_⟩
  rw [setIntegral_congr_fun c.measurableSet e]
  refine (setIntegral_mono_set d.re b (Eventually.of_forall fun _ j => m j)).trans ?_
  have r : (∫ z in S.core, (Faber.bar B z).re) = (∫ z in S.core, Faber.bar B z).re :=
    integral_re d
  change (∫ z in S.core, (Faber.bar B z).re) ≤ _
  rw [r,h.sum a t]
  simp [Complex.mul_re,Complex.mul_im]

/-- Total hyperbolic area of the entire core, without any behavior
assumed at the puncture at infinity. -/
public theorem Layout.core_area [Fintype Idx] (S : Layout Idx) :
    IntegrableOn (fun z => density S.proj z ^ 2) S.core ∧
      (∫ z in S.core, density S.proj z ^ 2) ≤ 2 * π * Fintype.card Idx :=
  closed_budget S.core_closed (fun _ => sq_nonneg _) (fun _ => S.compact_budget)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
