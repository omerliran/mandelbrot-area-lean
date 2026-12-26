module

public import MandelbrotArea.ShoreAxisDilation
public import MandelbrotArea.ShoreAxisFixed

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
# Every circuit acts by a positive nontrivial dilation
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

/-- One circuit of the physical collar, expressed on the cover and in
the half-plane with both endpoints normalized. -/
public structure Circuit (P u : ℂ → ℂ) (ε : ℝ) (L R : ℂ) (k : ℝ) (g : ℂ → ℂ) : Prop where
  ordered : Oriented (shore u) L R
  scale_pos : 0 < k
  nontrivial : k ≠ 1
  deck : ClosedDeck P g
  period : ∀ z ∈ band ε, g (u z) = u (z + 1)
  edge : ∀ z ∈ axis, g (u z) = u (z + 1)
  action : ∀ z ∈ closedBall (0:ℂ) 1, z ≠ R → target L R (g z) = (k:ℂ) * target L R z

/-- Evaluate at coordinate one to identify the scaling constant. -/
public theorem Oriented.multiplier (d : Oriented (shore u) L₀ R₀) (a : Bank ε u)
    (w : ClosedDeck P g) (s : g '' shore u = shore u)
    (n : ∀ z ∈ shore u, g z ≠ z) (i : g L₀ = L₀) (j : g R₀ = R₀) :
    ∃ k : ℝ, 0 < k ∧ k ≠ 1 ∧ ∀ z ∈ closedBall (0:ℂ) 1, z ≠ R₀ →
      target L₀ R₀ (g z) = (k:ℂ) * target L₀ R₀ z := by
  obtain ⟨k,q⟩ := w.dilation d.toEnds i j
  obtain ⟨z,m,h⟩ := d.axis_onto 1 one_pos
  have v : g z ∈ shore u := s ▸ mem_image_of_mem g m
  obtain ⟨t,p,r⟩ := d.axis_pos _ v
  have e := q z (sphere_subset_closedBall (a.bound m)) (d.avoids m)
  rw [r,h,Complex.ofReal_one,mul_one] at e
  refine ⟨t,p,?_,e.symm ▸ q⟩
  intro f
  have l := r.trans ((congrArg (fun t : ℝ => (t:ℂ)) f).trans h.symm)
  have b := congrArg (source L₀ R₀) l
  rw [d.undo (d.avoids v),d.undo (d.avoids m)] at b
  exact n z m b

public theorem EndLift.circuit (a : EndLift P C ε u) (d : Port U C R ε)
    (p : Projection U P) (o : IsOpen U) (h : Segment b (shore u) l r) :
    ∃ k : ℝ, ∃ g : ℂ → ℂ, Circuit P u ε (arcPoint b l) (arcPoint b r) k g := by
  obtain ⟨g,w,e,i,j⟩ := a.period d p o 1
  simp only [Int.cast_one] at i j
  have n := a.free_axis d p j
  obtain ⟨l₁,r₁⟩ := h.fixed a.toBank w e n
  obtain ⟨k,f,q,v⟩ := h.oriented.multiplier a.toBank w e n l₁ r₁
  exact ⟨k,g,h.oriented,f,q,w,i,j,v⟩

/-- A second disjoint open arc suffices to normalize the first one. -/
public theorem EndLift.has_circuit (a : EndLift P C ε u) (d : Port U C R ε)
    (p : Projection U P) (o : IsOpen U) (q : Bank δ v) (i : Disjoint (shore u) (shore v)) :
    ∃ L R : ℂ, ∃ k : ℝ, ∃ g : ℂ → ℂ, Circuit P u ε L R k g := by
  obtain ⟨b,j⟩ := q.connected.nonempty
  obtain ⟨l,r,h⟩ := a.segment (mem_sphere_zero_iff_norm.mp (q.bound j)) (a.misses q i j)
  exact ⟨_,_,a.circuit d p o h⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
