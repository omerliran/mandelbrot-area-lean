module

public import MandelbrotArea.ClosedShoreNear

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
# A touching lifted arc must overlap its translate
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

/-- A shift of one open arc cannot move a touching arc to a third,
disjoint arc. Near the contact the two intervals occupy both sides. -/
public theorem touch_overlap (d : ClosedDeck P g) (a : Bank ε u) (j : Bank δ v)
    (h : Segment b (shore u) l r) (k : Segment b (shore v) α β)
    (s : Disjoint (shore u) (shore v)) (e : g '' shore u = shore u)
    (i : x ∈ closure (shore u)) (n : x ∈ closure (shore v)) (f : g x = x) :
    ¬ Disjoint (g '' shore v) (shore v) := by
  have z : x ∉ shore v := by
    intro t
    exact a.misses j s t i
  have t : x ∈ closure (g '' shore v) := by
    rw [← d.shore_closure j]
    exact ⟨x,n,f⟩
  obtain ⟨y,m,w⟩ := mem_closure_iff_nhds.mp t _ (h.beside k s i n)
  obtain ⟨y,p,rfl⟩ := w
  have c := mem_sphere_zero_iff_norm.mp (j.bound p)
  have b₁ : y ∈ closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.mpr c.le
  have b₂ : x ∈ closedBall (0:ℂ) 1 := sphere_subset_closedBall (j.closure_bound n)
  rcases m (d.edge y c) with l|l|l
  · exact (z (d.closed.injOn b₁ b₂ (l.trans f.symm) ▸ p)).elim
  · rw [← e] at l
    obtain ⟨w,b,r⟩ := l
    exact (disjoint_left.mp s b (d.closed.injOn (sphere_subset_closedBall (a.bound b))
      b₁ r ▸ p)).elim
  exact not_disjoint_iff.mpr ⟨_,mem_image_of_mem g p,l⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
