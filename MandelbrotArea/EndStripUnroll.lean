module

public import MandelbrotArea.EndStripBand
public import MandelbrotArea.EndStripConstant
public import MandelbrotArea.EndStripEscape
public import MandelbrotArea.EndStripLog
public import MandelbrotArea.EndStripWind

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
# The unrolled collar is embedded and leaves compact sets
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

/-- A lift of the collar exists, with any prescribed point in the fiber. -/
public theorem Port.lift (k : Port U C R ε) (p : Projection U P) (o : IsOpen U)
    (i : x ∈ band ε) (j : y ∈ disk) (e : P y = C (wind x)) :
    ∃ u : ℂ → ℂ, Raises P (C ∘ wind) (band ε) u ∧ u x = y :=
  p.lift o (band_open ε) (band_simple k.thick) k.wind_reg k.wind_into i j e

public theorem Port.unroll (k : Port U C R ε) (p : Projection U P) (o : IsOpen U) :
    ∃ u : ℂ → ℂ, Raises P (C ∘ wind) (band ε) u := by
  obtain ⟨x,i⟩ := (band_connected k.thick).nonempty
  have j := k.wind_into i
  rw [← p.onto] at j
  obtain ⟨y,m,e⟩ := j
  obtain ⟨u,v,_⟩ := k.lift p o i m e
  exact ⟨u,v⟩

/-- The winding about the omitted point prevents any lift from
closing up. The only logarithms needed are continuous. -/
public theorem Port.injective (k : Port U C R ε) (p : Projection U P)
    (v : Raises P (C ∘ wind) (band ε) u) : InjOn u (band ε) := by
  obtain ⟨f,h,b⟩ := k.logarithm
  obtain ⟨g,d,a⟩ := p.logarithm (k.missing 0 (by simp))
  let c : ℂ := 2 * π * Complex.I
  have n : c ≠ 0 := by
    have r : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero r) Complex.I_ne_zero
  let L := fun z => g (u z) - (-(c) * z + f (wind z))
  have m : ContinuousOn L (band ε) := by
    have w : ContinuousOn wind (band ε) := fun z _ => (Surface.wind_reg z).continuousAt.continuousWithinAt
    exact (d.comp v.analytic.continuousOn v.into).sub
      ((continuousOn_const.mul continuousOn_id).add (h.comp w (fun _ i => k.wind_mem i)))
  have q : ∀ z ∈ band ε, Complex.exp (L z) = 1 := by
    intro z i
    have e : Complex.exp (-c * z + f (wind z)) = C (wind z) - C 0 := by
      rw [Complex.exp_add]
      exact b _ (k.wind_mem i)
    have w : Complex.exp (g (u z)) = Complex.exp (-c * z + f (wind z)) := by
      rw [a _ (v.into i),v.over z i,e]
      rfl
    unfold L
    rw [Complex.exp_sub,w, div_self (Complex.exp_ne_zero _)]
  intro x i y j t
  have w : wind x = wind y := k.inj (k.wind_mem i) (k.wind_mem j)
    (((v.over x i).symm.trans (congrArg P t)).trans (v.over y j))
  have l := constant_log (band_connected k.thick).isPreconnected m q i j
  unfold L at l
  rw [t,w] at l
  exact mul_left_cancel₀ (neg_ne_zero.mpr n)
    (add_right_cancel (sub_right_injective l))

/-- The lifted collar escapes each compact subdisk at every
point of its lower edge. No boundary value for the lift is assumed. -/
public theorem Port.edge (k : Port U C R ε) (p : Projection U P)
    (v : Raises P (C ∘ wind) (band ε) u) (e : x.im = 0) :
    Tendsto (fun z => ‖u z‖) (𝓝[band ε] x) (𝓝 1) := by
  have m : wind x ∈ ball 0 R := mem_ball_zero_iff.mpr ((wind_unit e).trans_lt k.large)
  exact p.escape v ((k.analytic _ m).continuousAt.comp (Surface.wind_reg x).continuousAt)
    (k.missing _ (wind_unit e).le)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
