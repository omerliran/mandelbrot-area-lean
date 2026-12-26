module

public import MandelbrotArea.OppositeSpanExist
public import MandelbrotArea.OppositeSpanRange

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

/-!
# The span does not depend on direction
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

/-- The opposite direction exchanges the roles of the target and
source ends. Both endpoint radii rescale by k/p. -/
public theorem Opposite.swap (h : Opposite L₀ R₀ L₁ R₁ p q k) :
    Opposite L₁ R₁ L₀ R₀ k (k*q/p) p := by
  refine ⟨h.second,h.first,h.apart.symm,h.factor,?_,h.near_pos,?_,h.reverse,
    h.right,h.away,h.off⟩
  · exact (lt_div_iff₀ h.near_pos).mpr (mul_lt_mul_of_pos_left h.far h.factor)
  rw [h.transition h.first.distinct h.away,target,sub_self,across_zero h.near_pos]

public theorem Opposite.symmetry (h : Opposite L₀ R₀ L₁ R₁ p q k) :
    reach k (k*q/p) = reach p q := by
  have e : k*q/p/k = q/p := by
    rw [div_right_comm,mul_div_cancel_left₀ q h.factor.ne']
  rw [reach,reach,e]

public theorem Opposite.unique (h : Opposite L₀ R₀ L₁ R₁ p q k)
    (h' : Opposite L₀ R₀ L₁ R₁ p₁ q₁ a₀) : p = p₁ ∧ q = q₁ ∧ k = a₀ :=
  ⟨Complex.ofReal_injective (neg_inj.mp (h.right.symm.trans h'.right)),
    Complex.ofReal_injective (neg_inj.mp (h.left.symm.trans h'.left)),
    Complex.ofReal_injective (neg_inj.mp (h.reverse.symm.trans h'.reverse))⟩

/-- One length for either orientation of the same pair. -/
public theorem Opposite.same_reach (h : Opposite L₀ R₀ L₁ R₁ p q k)
    (h' : Opposite L₁ R₁ L₀ R₀ p₁ q₁ a₀) : reach p₁ q₁ = reach p q := by
  obtain ⟨rfl,rfl,_⟩ := h'.unique h.swap
  exact h.symmetry

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
