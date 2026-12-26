module

public import MandelbrotArea.ShoreAxisPair
public import MandelbrotArea.ShoreAxisNormalize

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
# A nonzero translation fixes the endpoints individually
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

/-- An arc-preserving deck map with no interior fixed point of the
arc fixes both ends individually. -/
public theorem Segment.fixed (d : Segment b (shore u) l r) (a : Bank ε u)
    (w : ClosedDeck P g) (e : g '' shore u = shore u)
    (p : ∀ z ∈ shore u, g z ≠ z) :
    g (arcPoint b l) = arcPoint b l ∧ g (arcPoint b r) = arcPoint b r := by
  let f : ℝ → ℝ := linearize b ∘ g ∘ arcPoint b
  have m (t : ℝ) (i : t ∈ Icc l r) : g (arcPoint b t) ∈ closure (shore u) := by
    rw [← e,← w.shore_closure a]
    exact mem_image_of_mem g (d.closed.mpr i)
  have n (t : ℝ) (i : t ∈ Icc l r) : g (arcPoint b t) ≠ b := by
    have h := m t i
    rw [d.full] at h
    obtain ⟨z,_,q⟩ := h
    rw [← q]
    exact bend_miss d.pole (arcPoint_ne z)
  have u₁ (t : ℝ) (i : t ∈ Icc l r) : arcPoint b (f t) = g (arcPoint b t) :=
    arcPoint_linearize d.pole (n t i) (w.edge _ (arcPoint_unit d.pole t))
  have c : ContinuousOn f (Icc l r) := by
    intro t i
    have j := sphere_subset_closedBall (a.closure_bound (d.closed.mpr i))
    exact ((linearize_cont (n t i)).comp (f:=g ∘ arcPoint b) ((w.regular _ j).continuousAt.comp
      (arcPoint_cont b).continuousAt)).continuousWithinAt
  have k : f '' {l,r} = {l,r} := by
    unfold f
    rw [image_comp,image_comp,image_insert_eq,image_singleton,w.pair_image d a e,
      image_insert_eq,image_singleton,linearize_arcPoint d.pole,linearize_arcPoint d.pole]
  have h (t : ℝ) (i : t ∈ Ioo l r) : f t ≠ t := by
    intro v
    apply p _ (d.mem.mpr i)
    exact (u₁ t (Ioo_subset_Icc_self i)).symm.trans (congrArg (arcPoint b) v)
  obtain ⟨j,s⟩ := interval_order d.proper c k h
  exact ⟨(u₁ l ⟨le_rfl,d.proper.le⟩).symm.trans (congrArg (arcPoint b) j),
    (u₁ r ⟨d.proper.le,le_rfl⟩).symm.trans (congrArg (arcPoint b) s)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
