module

public import MandelbrotArea.EdgePoissonReflect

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
# The boundary line of a lifted end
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

/-- The straight boundary line in the unrolled collar. -/
@[expose] public def axis : Set ℂ := {z | z.im = 0}

/-- The image on the ideal circle of a reflected lift. -/
@[expose] public def shore (u : ℂ → ℂ) : Set ℂ := u '' axis

/-- A map into the disk above the line, continuing through it
by reciprocal reflection. -/
public structure Bank (ε : ℝ) (u : ℂ → ℂ) : Prop where
  pos : 0 < ε
  inside : MapsTo u (band ε) disk
  regular : ∀ x ∈ axis, AnalyticAt ℂ u x
  unit : ∀ x ∈ axis, ‖u x‖ = 1
  outside : ∀ x ∈ axis, ∀ᶠ z in 𝓝 x, z.im < 0 → 1 < ‖u z‖
  reciprocal : ∀ x ∈ axis, ∀ᶠ z in 𝓝 x, u z * conj (u (conj z)) = 1

public theorem Bank.continuous (a : Bank ε u) : ContinuousOn u axis :=
  fun _ i => (a.regular _ i).continuousAt.continuousWithinAt

public theorem Bank.bound (a : Bank ε u) : shore u ⊆ sphere 0 1 := by
  rintro _ ⟨x,i,rfl⟩
  exact mem_sphere_zero_iff_norm.mpr (a.unit x i)

/-- A single continuation, using the forced upper limit at points
of the boundary. The lower formula is only needed near the line. -/
@[expose] public def seam (ε : ℝ) (u : ℂ → ℂ) (z : ℂ) :=
  if 0 < z.im then u z else if z.im < 0 then (conj (u (conj z)))⁻¹
  else limUnder (𝓝[band ε] z) u

public theorem seam_eq (u : ℂ → ℂ) (ε : ℝ) : EqOn (seam ε u) u (band ε) :=
  fun _ i => ite_eq_left i.1

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
