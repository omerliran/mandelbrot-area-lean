module

public import MandelbrotArea.OppositeSpanInvolution
public import MandelbrotArea.OppositeSpanCarry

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
# Triviality of the stabilizer of an unordered pair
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

/-- A deck transformation preserving two separated arcs also fixes
their endpoints. Three fixed points imply identity. -/
public theorem ClosedDeck.keep_pair (w₀ : ClosedDeck P g) (a : Bank ε u) (a₁ : Bank δ v)
    (d : Oriented (shore u) L₀ R₀) (e : Oriented (shore v) L₁ R₁)
    (s₀ : Disjoint (closure (shore u)) (closure (shore v)))
    (m : g '' shore u = shore u) (n : g '' shore v = shore v) :
    EqOn g id (closedBall (0:ℂ) 1) := by
  have i : R₁ ∉ closure (shore u) := disjoint_left.mp s₀.symm e.right_mem.1
  have j : R₀ ∉ closure (shore v) := disjoint_left.mp s₀ d.right_mem.1
  obtain ⟨l₀,r₀⟩ := w₀.endpoints a a d d m e.right i
  obtain ⟨_,r₁⟩ := w₀.endpoints a₁ a₁ e e n d.right j
  exact w₀.three d.left d.right e.right d.distinct
    (ne_of_mem_of_not_mem d.left_mem.1 i) (ne_of_mem_of_not_mem d.right_mem.1 i)
    l₀ r₀ r₁

/-- An unordered pair has no nontrivial stabilizer, also when both
lifts correspond to the same physical hole. -/
public theorem ClosedDeck.pair_free (w₀ : ClosedDeck P g) (p₀ : Projection U P) (o : IsOpen U)
    (a : Bank ε u) (a₁ : Bank δ v)
    (d : Oriented (shore u) L₀ R₀) (e : Oriented (shore v) L₁ R₁)
    (s₀ : Disjoint (closure (shore u)) (closure (shore v)))
    (m : (g '' shore u = shore u ∧ g '' shore v = shore v) ∨
       (g '' shore u = shore v ∧ g '' shore v = shore u)) :
    EqOn g id (closedBall (0:ℂ) 1) := by
  rcases m with ⟨h,k₀⟩|⟨h,k₀⟩
  · exact w₀.keep_pair a a₁ d e s₀ h k₀
  apply w₀.no_involution p₀ o
  exact ((w₀.comp w₀).keep_pair a a₁ d e s₀ (by rw [image_comp,h,k₀])
    (by rw [image_comp,k₀,h])).mono ball_subset_closedBall

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
