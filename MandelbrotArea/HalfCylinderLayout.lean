module

public import MandelbrotArea.HalfCylinderEmbed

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
# A disjoint family of embedded half-cylinders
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

/-- Strip data at all ends of a plane exterior. -/
public structure Layout (Idx : Type) where
  region : Set ℂ
  proj : ℂ → ℂ
  chart : Idx → ℂ → ℂ
  radius : Idx → ℝ
  height : Idx → ℝ
  domain : IsOpen region
  cover : Projection region proj
  collars : Collars region chart radius height
  holes : regionᶜ = ⋃ i, chart i '' closedBall (0:ℂ) 1
  lift : Idx → ℂ → ℂ
  left : Idx → ℂ
  right : Idx → ℂ
  scale : Idx → ℝ
  shift : Idx → ℂ → ℂ
  endLift : ∀ i, EndLift proj (chart i) (height i) (lift i)
  turn : ∀ i, Circuit proj (lift i) (height i) (left i) (right i) (scale i) (shift i)

namespace Layout

@[expose] public def width (S : Layout Idx) (i : Idx) := stride (S.scale i)
@[expose] public def strip (S : Layout Idx) (i : Idx) :=
  projectStrip S.proj (S.left i) (S.right i)
@[expose] public def lower (S : Layout Idx) (i : Idx) :=
  funnel S.proj (S.left i) (S.right i)
@[expose] public def core (S : Layout Idx) := S.region \ ⋃ i, S.lower i

public theorem width_pos (S : Layout Idx) (i : Idx) : 0 < S.width i :=
  (S.turn i).positive (S.endLift i).toBank

public theorem lower_open (S : Layout Idx) (i : Idx) : IsOpen (S.lower i) :=
  (S.turn i).ordered.funnel_open S.cover S.domain

public theorem lower_in (S : Layout Idx) (i : Idx) : S.lower i ⊆ S.region := by
  rw [← (S.turn i).ordered.onto S.cover]
  exact image_mono (band_thin (by norm_num))

public theorem separate (S : Layout Idx) : Pairwise (Disjoint on S.lower) :=
  fun i j m => S.collars.disjoint S.cover S.domain (S.endLift i) (S.endLift j)
    (S.turn i).ordered (S.turn j).ordered m

public theorem embed (S : Layout Idx) (i : Idx) :
    BijOn (S.strip i) (window (S.width i) (1/2)) (S.lower i) :=
  S.collars.window_bij S.cover S.domain (S.endLift i) (S.turn i)

end Layout

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
