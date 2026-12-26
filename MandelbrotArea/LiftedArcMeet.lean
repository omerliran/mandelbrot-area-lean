module

public import MandelbrotArea.LiftedArcOpen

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
# Disjoint lifts give disjoint open boundary arcs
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

/-- If two real traces agree, every pair of neighborhoods
already meets upstairs on the disk side. -/
public theorem Bank.meet (d : Bank ε u) (q : Bank δ v) (i : x ∈ axis) (j : y ∈ axis)
    (e : u x = v y) (a : A ∈ 𝓝 x) (b : B ∈ 𝓝 y) :
    ∃ z ∈ A ∩ band ε, ∃ w ∈ B ∩ band δ, u z = v w := by
  have m : u x ∈ closure disk := by
    rw [disk,closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.mpr (d.unit x i).le
  have r := q.touch j b
  rw [← e] at r
  obtain ⟨t,⟨h,k⟩,p⟩ := mem_closure_iff_nhds.mp m _ (inter_mem (d.touch i a) r)
  obtain ⟨z,l,c⟩ := h.1 p
  obtain ⟨w,o,f⟩ := k.1 p
  exact ⟨z,l,w,o,c.trans f.symm⟩

public theorem Bank.inj (d : Bank ε u) (l : InjOn u (band ε)) : InjOn u axis := by
  intro x i y j e
  by_contra n
  obtain ⟨A,B,a,b,v,w,k⟩ := t2_separation n
  obtain ⟨z,⟨r,t⟩,h,⟨s,p⟩,c⟩ := d.meet d i j e (a.mem_nhds v) (b.mem_nhds w)
  exact disjoint_left.mp k r (l t p c ▸ s)

public theorem Bank.disjoint (d : Bank ε u) (q : Bank δ v)
    (k : Disjoint (u '' band ε) (v '' band δ)) : Disjoint (shore u) (shore v) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,i,rfl⟩ ⟨y,j,e⟩
  obtain ⟨z,h,w,l,f⟩ := d.meet q i j e.symm univ_mem univ_mem
  exact disjoint_left.mp k (mem_image_of_mem u h.2) ⟨w,l.2,f.symm⟩

/-- Relative openness in the unit circle. -/
public theorem Bank.exposed (d : Bank ε u) (j : z ∈ shore u) :
    ∀ᶠ w in 𝓝 z, ‖w‖ = 1 → w ∈ shore u := by
  obtain ⟨x,i,rfl⟩ := j
  filter_upwards [d.touch i univ_mem] with w h
  intro t
  exact image_mono inter_subset_right (h.2 t)

/-- At any scale in the collar, a neighborhood of the ideal
arc lies in that lifted collar on its disk side. -/
public theorem Bank.near (d : Bank ε u) (j : z ∈ shore u) (a : 0 < δ) :
    ∀ᶠ w in 𝓝 z, w ∈ disk → w ∈ u '' band δ := by
  obtain ⟨x,i,rfl⟩ := j
  have o : IsOpen {s : ℂ | s.im < δ} := isOpen_lt Complex.continuous_im continuous_const
  have l : x.im < δ := (show x.im = 0 from i).trans_lt a
  filter_upwards [d.touch i (o.mem_nhds l)] with w h
  intro t
  obtain ⟨y,⟨r,b⟩,e⟩ := h.1 t
  exact ⟨y,⟨b.1,r⟩,e⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
