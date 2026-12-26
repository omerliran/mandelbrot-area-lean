module

public import MandelbrotArea.DiskLiftBoundary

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

/-!
# Analytic collars of finite ends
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

/-- The universal coordinate of an annular collar. -/
@[expose] public def band (ε : ℝ) : Set ℂ := {s | 0 < s.im ∧ s.im < ε}

/-- Period-one covering of the outside of the unit circle. -/
@[expose] public def wind (s : ℂ) : ℂ := Complex.exp (-(2 * π * Complex.I) * s)

/-- An analytic closed disk missing the domain. The immediately
adjacent annulus embeds in the domain. -/
public structure Port (U : Set ℂ) (C : ℂ → ℂ) (R ε : ℝ) : Prop where
  thick : 0 < ε
  room : Real.exp (2 * π * ε) ≤ R
  analytic : AnalyticOnNhd ℂ C (ball 0 R)
  inj : InjOn C (ball 0 R)
  missing : ∀ z, ‖z‖ ≤ 1 → C z ∉ U
  shell : ∀ z, 1 < ‖z‖ → ‖z‖ < Real.exp (2 * π * ε) → C z ∈ U

public theorem Port.large (k : Port U C R ε) : 1 < R :=
  (Real.one_lt_exp_iff.mpr (mul_pos (mul_pos zero_lt_two Real.pi_pos) k.thick)).trans_le k.room

public theorem Port.center (k : Port U C R ε) : (0:ℂ) ∈ ball 0 R :=
  mem_ball_self (zero_lt_one.trans k.large)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
