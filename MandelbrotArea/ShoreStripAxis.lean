module

public import MandelbrotArea.ShoreStripMaps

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
# Continuation at the lower side and access to the upper side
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

public theorem Oriented.to_axis (a : Oriented A L₀ R₀) : MapsTo (channel L₀ R₀) A axis := by
  intro z i
  obtain ⟨t,p,e⟩ := a.axis_pos z i
  rw [channel,e]
  exact level_axis p

public theorem Oriented.from_axis (a : Oriented A L₀ R₀) : MapsTo (unchannel L₀ R₀) axis A := by
  intro z i
  obtain ⟨t,p,e⟩ := unfold_real i
  rw [unchannel,e]
  exact a.source_mem p

public theorem Oriented.axis_reg (a : Oriented A L₀ R₀) :
    AnalyticOnNhd ℂ (channel L₀ R₀) A :=
  fun _ i => (level_regular (.inr (a.axis_pos _ i))).comp (a.target_reg (a.avoids i))

public theorem Ends.reverse_axis_reg (d : Ends L₀ R₀) :
    AnalyticOnNhd ℂ (unchannel L₀ R₀) axis := by
  intro z i
  obtain ⟨t,_,e⟩ := unfold_real i
  have h : 0 ≤ (unfoldLevel z).im := by rw [e,Complex.ofReal_im]
  exact (d.source_reg h).comp (unfold_regular z)

public theorem Oriented.axis_inv (a : Oriented A L₀ R₀) :
    InvOn (unchannel L₀ R₀) (channel L₀ R₀) A axis := by
  refine ⟨fun z i => a.undo_level (a.avoids i) ?_,
    fun _ j => a.reverse_level (.inr (.inl j))⟩
  obtain ⟨_,t,e⟩ := a.axis_pos _ i
  rw [e]
  exact Complex.ofReal_ne_zero.mpr t.ne'

public theorem Oriented.axis_bij (a : Oriented A L₀ R₀) : BijOn (channel L₀ R₀) A axis :=
  a.axis_inv.bijOn a.to_axis a.from_axis

/-- The closed arc of every disjoint lift is on the opposite
line of the strip when the closures are disjoint. -/
public theorem Oriented.opposite (a : Oriented A L₀ R₀) (i : ‖z‖ = 1) (j : z ∉ closure A) :
    (channel L₀ R₀ z).im = 1 ∧ unchannel L₀ R₀ (channel L₀ R₀ z) = z := by
  obtain ⟨t,h,e⟩ := a.negative i j
  refine ⟨?_,a.undo_level (ne_of_mem_of_not_mem a.right_mem.1 j).symm ?_⟩
  · rw [channel,e]
    exact level_lid h
  rw [e]
  exact Complex.ofReal_ne_zero.mpr h.ne

public theorem Segment.lid (d : Segment b A l r) (i : z.im = 1) :
    ‖unchannel (arcPoint b l) (arcPoint b r) z‖ = 1 ∧
    unchannel (arcPoint b l) (arcPoint b r) z ∉ closure A := by
  obtain ⟨t,h,e⟩ := unfold_lid i
  let a := d.oriented
  rw [unchannel,e]
  refine ⟨a.source_unit t,?_⟩
  have m : 0 ≤ (t:ℂ).im := le_of_eq (Complex.ofReal_im _).symm
  intro j
  by_cases v : source (arcPoint b l) (arcPoint b r) t ∈ A
  · obtain ⟨s,q,f⟩ := a.axis_pos _ v
    have u := Complex.ofReal_injective ((a.back m).symm.trans f)
    exact (h.trans q).ne u
  have p : source (arcPoint b l) (arcPoint b r) t ∈ closure A \ A := ⟨j,v⟩
  rw [d.ends] at p
  rcases p with p|p
  · have o := a.back m
    rw [p,target,sub_self] at o
    exact Complex.ofReal_ne_zero.mpr h.ne o.symm
  exact a.source_avoids m p

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
