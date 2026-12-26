module

public import MandelbrotArea.ShoreChartInverse
public import MandelbrotArea.ShoreChartSigns
public import MandelbrotArea.ShoreChartInterval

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
# The punctured unit circle in a real coordinate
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

public theorem arcPoint_ne (s : ℝ) : (s:ℂ) + Complex.I ≠ 0 := by
  intro e
  simpa using congrArg Complex.im e

public theorem arcPoint_cont (b : ℂ) : Continuous (arcPoint b) :=
  continuous_iff_continuousAt.mpr fun s =>
    (bend_reg b (arcPoint_ne s)).continuousAt.comp Complex.continuous_ofReal.continuousAt

public theorem linearize_cont (i : z ≠ b) : ContinuousAt (linearize b) z :=
  Complex.continuous_re.continuousAt.comp (flatten_reg i).continuousAt

public theorem linearize_arcPoint (q : ‖b‖ = 1) (s : ℝ) :
    linearize b (arcPoint b s) = s := by
  rw [linearize,arcPoint,flatten_bend q (arcPoint_ne s),Complex.ofReal_re]

public theorem arcPoint_inj (q : ‖b‖ = 1) : Injective (arcPoint b) :=
  LeftInverse.injective (linearize_arcPoint q)

public theorem arcPoint_linearize (q : ‖b‖ = 1) (i : z ≠ b) (e : ‖z‖ = 1) :
    arcPoint b (linearize b z) = z := by
  have a : (linearize b z : ℂ) = flatten b z := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    rw [Complex.ofReal_im,flatten_im q,e,one_pow,sub_self,zero_div]
  rw [arcPoint,a,bend_flatten q i]

/-- A point on a second disjoint open arc stays out of the closure. -/
public theorem Bank.misses (d : Bank ε u) (q : Bank δ v) (e : Disjoint (shore u) (shore v))
    (i : b ∈ shore v) : b ∉ closure (shore u) := by
  intro h
  obtain ⟨z,t,j⟩ := mem_closure_iff_nhds.mp h _ (q.exposed i)
  exact disjoint_left.mp e j (t (mem_sphere_zero_iff_norm.mp (d.bound j)))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
