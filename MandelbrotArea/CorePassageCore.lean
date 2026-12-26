module

public import MandelbrotArea.CorePassageWins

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
# Negative maximal rank places a physical point in the core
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
  {S : Layout Idx}

/-- Negative maximal rank rules out a lift in any removed half-cylinder. -/
public theorem Side.in_core {X : Side S} (i : z ∈ disk) (a : X.wins z)
    (v₀ : X.rank z < 0) : S.proj z ∈ S.core := by
  refine ⟨S.cover.into i,?_⟩
  intro l
  obtain ⟨j,y,b,e⟩ := mem_iUnion.mp l
  let Y := S.side j
  have m := band_thin (show (1:ℝ)/2 ≤ 1 by norm_num) b
  have e₁ : S.proj (Y.lift y) = S.proj z := (Y.cover m).symm.trans e
  obtain ⟨g,d,k⟩ := S.cover.closed_transitive S.domain i (Y.into m) e₁
  have r : 0 < Y.rank (g z) := by rw [k]; exact (S.turn j).ordered.low_pos b
  have t := (X.move_rank d i).trans_lt v₀
  have h : Y.arc ≠ (X.move d).arc := fun m => by
    rw [← Side.arc_ext m] at t
    exact r.not_ge t.le
  exact r.not_ge ((Side.move_wins d i a Y h).trans t).le

public theorem Passage.in_core {E : Passage S} (i : E.selects z) :
    E.start.chart z ∈ S.core := by
  rw [E.start.cover i.1]
  exact Side.in_core (E.start.into i.1) i.2.1 i.2.2.1

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
