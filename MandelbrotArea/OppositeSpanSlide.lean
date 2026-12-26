module

public import MandelbrotArea.OppositeSpanSwap
public import MandelbrotArea.OppositeSpanFree
public import MandelbrotArea.OppositeSpanRank
public import MandelbrotArea.OppositeSpanColumn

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
# The length seen from a different sheet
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

public theorem reach_scale (s₀ : 0 < t) (p q : ℝ) : reach (t*p) (t*q) = reach p q := by
  rw [reach,reach,mul_div_mul_left _ _ s₀.ne']

/-- The horizontal length is constant over a deck orbit. -/
public theorem Opposite.translate (d : Opposite L₀ R₀ L₁ R₁ p q k)
    (w₀ : ClosedDeck P g) :
    ∃ t b₀ : ℝ, 0 < t ∧ Opposite (g L₀) (g R₀) (g L₁) (g R₁) (t*p) (t*q) b₀ ∧
      reach (t*p) (t*q) = reach p q ∧
      ∀ z ∈ disk, target (g L₀) (g R₀) (g z) = (t:ℂ) * target L₀ R₀ z := by
  obtain ⟨t,m,f⟩ := w₀.positive_factor d.first
  obtain ⟨s₀,n,h⟩ := w₀.positive_factor d.second
  have inj {x y : ℂ} (i : ‖x‖ = 1) (j : ‖y‖ = 1) (a : x ≠ y) : g x ≠ g y :=
    fun e => a (w₀.closed.injOn (mem_closedBall_zero_iff.mpr i.le)
      (mem_closedBall_zero_iff.mpr j.le) e)
  refine ⟨t,s₀*k,m,?_,reach_scale m p q,fun z i =>
    f z (ball_subset_closedBall i) (d.first.ne_right i)⟩
  refine ⟨w₀.carry d.first,w₀.carry d.second,inj d.first.right d.second.right d.apart,
    mul_pos m d.near_pos,mul_lt_mul_of_pos_left d.far m,mul_pos n d.factor,?_,?_,?_,
    inj d.second.left d.first.right d.off,inj d.first.left d.second.right d.away⟩
  · rw [f _ (mem_closedBall_zero_iff.mpr d.second.left.le) d.off,d.left,
      Complex.ofReal_mul,mul_neg]
  · rw [f _ (mem_closedBall_zero_iff.mpr d.second.right.le) d.apart.symm,d.right,
      Complex.ofReal_mul,mul_neg]
  rw [h _ (mem_closedBall_zero_iff.mpr d.first.right.le) d.apart,d.reverse,
    Complex.ofReal_mul,mul_neg]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
