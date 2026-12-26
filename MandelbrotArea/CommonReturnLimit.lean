module

public import MandelbrotArea.CommonReturnSurvive
public import MandelbrotArea.CommonReturnAlong
public import MandelbrotArea.CommonReturnModel
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# Compact limiting frames at arbitrary growing depths
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k N : ℕ} {D E V U W K H A B S T : Set ℂ} {x y z a c : ℂ} {L δ r σ : ℝ}
  {ψ φ g f : ℂ → ℂ} {b : Sizes} {ι : Type*} {u : Ultrafilter ι}
  {P Q R : ι → ℂ → ℂ} {X : ι → ℂ} {M J : ι → ℕ}

/-- The critical point never escapes from the limiting return, and on
the open limiting source the original entire maps converge jointly. -/
public theorem weak_model (u : Ultrafilter ι) (j : Tendsto J (u : Filter ι) atTop)
    (h : ∀ᶠ i in (u : Filter ι), Weak b (M i) (J i) (X i) (P i) (Q i)) :
    ∃ ψ φ f : ℂ → ℂ, DiskMap ψ (ψ '' disk) ∧ DiskMap φ (φ '' disk) ∧
      Model f (ψ '' disk) (φ '' disk) ∧
      TendstoLocallyUniformlyOn P ψ (u : Filter ι) disk ∧
      TendstoLocallyUniformlyOn Q φ (u : Filter ι) disk ∧
      Along u (fun i => normalized (M i) (X i)) f (ψ '' disk) := by
  obtain ⟨ψ,φ,a,t,_,_,c,d,z,k,_⟩ := weak_pair u h
  have o (w : ℂ) (p : w ∈ disk) : ψ (-w) = -ψ w :=
    tendsto_nhds_unique_of_eventuallyEq (c.tendsto_at (Charts.neg_mem p))
      (c.tendsto_at p).neg (h.mono fun _ e => e.base.odd p)
  obtain ⟨f,e,m⟩ := chart_model a t z o b.small k
  have l := chart_along a t (h.mono fun _ e => e.base) c d e
  have p : 0 ∈ filled f (ψ '' disk) :=
    survives_limit h a.analytic.continuousOn c l j (h.mono fun _ v => v.long) tendsto_const_nhds
  exact ⟨ψ,φ,f,a,t,m p,c,d,l⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
