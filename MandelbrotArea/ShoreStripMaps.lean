module

public import MandelbrotArea.ShoreStripLog
public import MandelbrotArea.ShoreStripExp
public import MandelbrotArea.ShoreStripLid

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
# The height-one strip chart and its inverse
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

public theorem Ends.ne_right (d : Ends L₀ R₀) (i : z ∈ disk) : z ≠ R₀ :=
  fun h => (mem_ball_zero_iff.mp i).ne ((congrArg norm h).trans d.right)

public theorem Ends.to_band (d : Ends L₀ R₀) : MapsTo (channel L₀ R₀) disk (band 1) :=
  fun _ i => level_band (d.up i)

public theorem Ends.to_disk (d : Ends L₀ R₀) : MapsTo (unchannel L₀ R₀) (band 1) disk :=
  fun _ i => d.in_disk (unfold_up i)

public theorem Ends.channel_reg (d : Ends L₀ R₀) : AnalyticOnNhd ℂ (channel L₀ R₀) disk :=
  fun _ i => (level_regular (.inl (d.up i))).comp (d.target_reg (d.ne_right i))

public theorem Ends.unchannel_reg (d : Ends L₀ R₀) :
    AnalyticOnNhd ℂ (unchannel L₀ R₀) (band 1) :=
  fun z i => (d.source_reg (unfold_up i).le).comp (unfold_regular z)

public theorem Ends.undo_level (d : Ends L₀ R₀) (i : z ≠ R₀)
    (j : target L₀ R₀ z ≠ 0) : unchannel L₀ R₀ (channel L₀ R₀ z) = z := by
  rw [unchannel,channel,unfold_reverse j,d.undo i]

public theorem Ends.reverse_level (d : Ends L₀ R₀)
    (i : z ∈ band 1 ∨ z ∈ axis ∨ z.im = 1) :
    channel L₀ R₀ (unchannel L₀ R₀ z) = z := by
  have h : 0 ≤ (unfoldLevel z).im := by
    rcases i with a|a|a
    · exact (unfold_up a).le
    · obtain ⟨_,_,e⟩ := unfold_real a
      rw [e,Complex.ofReal_im]
    · obtain ⟨_,_,e⟩ := unfold_lid a
      rw [e,Complex.ofReal_im]
  rw [channel,unchannel,d.back h,level_reverse i]

public theorem Ends.inverse (d : Ends L₀ R₀) :
    InvOn (unchannel L₀ R₀) (channel L₀ R₀) disk (band 1) := by
  refine ⟨fun z i => d.undo_level (d.ne_right i) ?_,fun _ j => d.reverse_level (.inl j)⟩
  exact fun h => (d.up i).ne' (by rw [h,Complex.zero_im])

public theorem Ends.chart (d : Ends L₀ R₀) : BijOn (channel L₀ R₀) disk (band 1) :=
  d.inverse.bijOn d.to_band d.to_disk

public theorem Ends.reverse_chart (d : Ends L₀ R₀) : BijOn (unchannel L₀ R₀) (band 1) disk :=
  d.inverse.symm.bijOn d.to_disk d.to_band

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
