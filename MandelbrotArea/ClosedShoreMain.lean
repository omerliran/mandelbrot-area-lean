module

public import MandelbrotArea.ClosedShoreOverlap
public import MandelbrotArea.ClosedShoreRigid
public import MandelbrotArea.ClosedShoreSquare
public import MandelbrotArea.ClosedShorePeriod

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
# The closed arcs of distinct lifts are disjoint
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

/-- Distinct lifted arcs in a common finite chart cannot share an
endpoint. The period square fixes the two ends of the first arc. If
there were contact it would preserve the other arc as well, forcing
the fourth power to fix three points. -/
public theorem EndLift.apart {D : ℂ → ℂ} {T : ℝ}
    (a : EndLift P C ε u) (j : EndLift P D δ v)
    (c : Port U C R ε) (t : Port U D T δ)
    (p : Projection U P) (o : IsOpen U)
    (h : Segment b (shore u) l r) (k : Segment b (shore v) α β)
    (s : Disjoint (shore u) (shore v)) : Disjoint (closure (shore u)) (closure (shore v)) := by
  obtain ⟨g,d,e,m⟩ := a.shift_four c p o
  have w := d.comp d
  have q : (g ∘ g) '' shore u = shore u := by rw [image_comp,e,e]
  apply disjoint_left.mpr
  intro x i n
  have f : (g ∘ g) x = x :=
    d.fix_pair a.toBank h e (x:=x) ⟨i,fun r => j.misses a.toBank s.symm r n⟩
  have y := touch_overlap w a.toBank j.toBank h k s q i n f
  have z := (j.alternative j t p o w).resolve_right y
  apply m
  exact (w.comp w).force h k s (fun _ b => w.fix_pair a.toBank h q b)
    (fun _ b => w.fix_pair j.toBank k z b)

/-- A third nonempty open lift gives a pole outside both closures. -/
public theorem EndLift.separate {D : ℂ → ℂ} {T η : ℝ}
    (a : EndLift P C ε u) (j : EndLift P D δ v)
    (c : Port U C R ε) (t : Port U D T δ)
    (p : Projection U P) (o : IsOpen U)
    (s : Disjoint (shore u) (shore v))
    (m : Bank η g) (e : Disjoint (shore u) (shore g)) (f : Disjoint (shore v) (shore g)) :
    Disjoint (closure (shore u)) (closure (shore v)) := by
  obtain ⟨b,q⟩ := m.connected.nonempty
  have l := mem_sphere_zero_iff_norm.mp (m.bound q)
  obtain ⟨_,_,h⟩ := a.segment l (a.misses m e q)
  obtain ⟨_,_,k⟩ := j.segment l (j.misses m f q)
  exact a.apart j c t p o h k s

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
