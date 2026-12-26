module

public import MandelbrotArea.OppositeSpanUnique
public import MandelbrotArea.OppositeSpanPos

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
# Transport of oriented endpoints by deck maps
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

/-- Transport in the order induced by the disk. -/
public theorem ClosedDeck.orient (w₀ : ClosedDeck P g) (a : Bank ε u)
    (d : Oriented (shore u) L₀ R₀) :
    Oriented (g '' shore u) (g L₀) (g R₀) := by
  have inj : InjOn g (closure (shore u)) :=
    w₀.closed.injOn.mono (a.closure_bound.trans sphere_subset_closedBall)
  have bd : g '' (closure (shore u) \ shore u) =
      closure (g '' shore u) \ g '' shore u := by
    rw [inj.image_sdiff_subset subset_closure,w₀.shore_closure a]
  obtain ⟨t,h,f⟩ := w₀.positive_factor d.toEnds
  refine ⟨w₀.carry d.toEnds,bd ▸ mem_image_of_mem g d.left_mem,
    bd ▸ mem_image_of_mem g d.right_mem,?_,?_⟩
  · rintro _ ⟨x,i,rfl⟩
    obtain ⟨y,j,e⟩ := d.axis_pos x i
    exact ⟨t*y,mul_pos h j,by
      rw [f x (sphere_subset_closedBall (a.bound i)) (d.avoids i),e,Complex.ofReal_mul]⟩
  intro r₀ j
  obtain ⟨x,i,e⟩ := d.axis_onto _ (div_pos j h)
  refine ⟨g x,mem_image_of_mem g i,?_⟩
  rw [f x (sphere_subset_closedBall (a.bound i)) (d.avoids i),e,
    ← Complex.ofReal_mul,mul_div_cancel₀ _ h.ne']

/-- The set equality on arcs determines the ordered endpoint images. -/
public theorem ClosedDeck.endpoints (w₀ : ClosedDeck P g) (a : Bank ε u) (a₁ : Bank δ v)
    (d : Oriented (shore u) L₀ R₀) (e : Oriented (shore v) L₁ R₁)
    (m : g '' shore u = shore v) (h : ‖b‖ = 1) (i : b ∉ closure (shore v)) :
    g L₀ = L₁ ∧ g R₀ = R₁ := by
  have k₀ := w₀.orient a d
  rw [m] at k₀
  exact a₁.ordered_unique k₀ e h i

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
