module

public import MandelbrotArea.ShoreStripAxis
public import MandelbrotArea.ShoreStripSign
public import MandelbrotArea.ShoreStripMono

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
# The period is a strictly positive translation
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

public theorem Circuit.channel_step (d : Circuit P u ε L₀ R₀ k g)
    (i : z ∈ disk ∪ shore u) :
    channel L₀ R₀ (g z) = channel L₀ R₀ z + (stride k : ℂ) := by
  have l : z ∈ closedBall (0:ℂ) 1 ∧ z ≠ R₀ ∧ target L₀ R₀ z ≠ 0 := by
    rcases i with j|j
    · exact ⟨ball_subset_closedBall j,d.ordered.ne_right j,
        fun h => (d.ordered.up j).ne' (by rw [h,Complex.zero_im])⟩
    obtain ⟨s,p,e⟩ := d.ordered.axis_pos _ j
    have r : ‖z‖ = 1 := by
      have e' := d.ordered.undo (d.ordered.avoids j)
      rw [e] at e'
      rw [← e']
      exact d.ordered.source_unit s
    exact ⟨mem_closedBall_zero_iff.mpr r.le,d.ordered.avoids j,
      e.symm ▸ Complex.ofReal_ne_zero.mpr p.ne'⟩
  rw [channel,channel,d.action z l.1 l.2.1,level_scale d.scale_pos l.2.2]

public theorem Circuit.base_step (d : Circuit P u ε L₀ R₀ k g) (i : z ∈ axis) :
    channel L₀ R₀ (u (z + 1)) = channel L₀ R₀ (u z) + (stride k : ℂ) := by
  rw [← d.edge _ i]
  exact d.channel_step (.inr (mem_image_of_mem u i))

public theorem Circuit.upper_step (d : Circuit P u ε L₀ R₀ k g) (a : Bank ε u)
    (i : z ∈ band ε) :
    channel L₀ R₀ (u (z + 1)) = channel L₀ R₀ (u z) + (stride k : ℂ) := by
  rw [← d.period _ i]
  exact d.channel_step (.inl (a.inside i))

/-- The signed period is positive in the original orientation.
Vertical difference quotients control the horizontal derivative. -/
public theorem Circuit.positive (d : Circuit P u ε L₀ R₀ k g) (a : Bank ε u) :
    0 < stride k := by
  let F := channel L₀ R₀ ∘ u
  have r : ∀ z ∈ axis, AnalyticAt ℂ F z := fun _ i =>
    (d.ordered.axis_reg _ (mem_image_of_mem u i)).comp (a.regular _ i)
  have t : MapsTo F axis axis := d.ordered.to_axis.comp (mapsTo_image u axis)
  have f : ∀ z ∈ band ε, 0 < (F z).im := fun _ i => (d.ordered.to_band (a.inside i)).1
  have m := monotone_base r (fun _ i => upper_sign a.pos (r _ i) i (t i) f)
  have s := m (show (0:ℝ) ≤ 1 from zero_le_one)
  have e := d.base_step (show (0:ℂ) ∈ axis from rfl)
  simp only [Complex.ofReal_zero,Complex.ofReal_one,F,comp_apply] at s
  rw [zero_add] at e
  rw [e,Complex.add_re,Complex.ofReal_re] at s
  exact lt_of_le_of_ne (by linarith only [s]) (stride_ne d.scale_pos d.nontrivial).symm

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
