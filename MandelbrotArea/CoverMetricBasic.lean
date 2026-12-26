module

public import MandelbrotArea.HalfCylinderBuild
public import MandelbrotArea.FaberPotential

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

/-!
# Densities in the disk, the strip and the plane exterior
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


/-- Hyperbolic density in the unit disk, with curvature −1. -/
@[expose] public def diskDensity (z : ℂ) : ℝ := 2 / (1 - ‖z‖^2)

/-- Density on the covered surface, evaluated using a chosen sheet.
The projection formula below will show independence of the sheet. -/
@[expose] public def density (P : ℂ → ℂ) (x : ℂ) : ℝ :=
  let z := invFunOn P disk x
  diskDensity z / ‖deriv P z‖

/-- The density in the strip of height one. -/
@[expose] public def bandDensity (z : ℂ) := π / Real.sin (π*z.im)

public theorem disk_gap (i : z ∈ disk) : 0 < 1 - ‖z‖^2 :=
  sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp i) (by decide))

public theorem diskDensity_pos (i : z ∈ disk) : 0 < diskDensity z :=
  div_pos (by norm_num) (disk_gap i)

public theorem bandDensity_pos (i : z ∈ band 1) : 0 < bandDensity z :=
  div_pos Real.pi_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos i.1)
    (mul_lt_of_lt_one_right Real.pi_pos i.2))

public theorem Projection.reg (p₀ : Projection U P) (o : IsOpen U) (i : z ∈ disk) :
    deriv P z ≠ 0 :=
  p₀.sections.nonzero o i (p₀.analytic z i) (p₀.into i)

public theorem Projection.sheet (p₀ : Projection U P) (i : x ∈ U) :
    invFunOn P disk x ∈ disk ∧ P (invFunOn P disk x) = x :=
  invFunOn_pos (by rw [← p₀.onto] at i; exact i)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
