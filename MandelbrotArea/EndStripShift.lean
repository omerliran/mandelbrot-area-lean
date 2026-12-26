module

public import MandelbrotArea.EndStripUnroll
public import MandelbrotArea.EndStripTurn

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
# The stabilizer of each lifted end acts by integral translations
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

/-- An integral translation of the argument lifts the same collar. -/
public theorem Raises.shift (l : Raises P (C ∘ wind) (band ε) u) (n : ℤ) :
    Raises P (C ∘ wind) (band ε) (fun z => u (z + (n:ℂ))) := by
  have b : MapsTo (fun z => z + (n:ℂ)) (band ε) (band ε) := fun _ i => band_add i n
  refine ⟨l.analytic.comp (fun _ _ => analyticAt_id.add analyticAt_const) b,l.into.comp b,?_⟩
  intro z i
  rw [l.over _ (band_add i n),comp_apply,wind_add,comp_apply]

/-- Whenever two unrolled collars at the same end meet, one is
an integral translate of the other throughout the strip. -/
public theorem Port.compare (k : Port U C R ε) (p : Projection U P) (o : IsOpen U)
    (l : Raises P (C ∘ wind) (band ε) u) (d : Raises P (C ∘ wind) (band ε) v)
    (i : x ∈ band ε) (j : y ∈ band ε) (e : u x = v y) :
    ∃ n : ℤ, x = y + (n:ℂ) ∧ ∀ z ∈ band ε, u (z + (n:ℂ)) = v z := by
  have w : wind x = wind y := k.inj (k.wind_mem i) (k.wind_mem j)
    (((l.over x i).symm.trans (congrArg P e)).trans (d.over y j))
  obtain ⟨n,h⟩ := (wind_eq x y).mp w
  refine ⟨n,h,fun _ a => (l.shift n).unique d p o (band_open ε)
    (band_connected k.thick).isPreconnected j ?_ a⟩
  exact (congrArg u h.symm).trans e

/-- All integral shifts are implemented by closed deck maps. -/
public theorem Port.translate (k : Port U C R ε) (p : Projection U P) (o : IsOpen U)
    (l : Raises P (C ∘ wind) (band ε) u) (n : ℤ) :
    ∃ g : ℂ → ℂ, ClosedDeck P g ∧ ∀ z ∈ band ε, g (u z) = u (z + (n:ℂ)) := by
  obtain ⟨g,w,e⟩ := p.collide o (band_open ε) (band_connected k.thick) l (l.shift n)
  exact ⟨g,w,fun _ i => e i⟩

/-- The stabilizer of one lifted end acts by translations. -/
public theorem Port.stabilizer (k : Port U C R ε) (p : Projection U P) (o : IsOpen U)
    (l : Raises P (C ∘ wind) (band ε) u) (d : Deck P g)
    (m : ¬ Disjoint ((g ∘ u) '' band ε) (u '' band ε)) :
    ∃ n : ℤ, ∀ z ∈ band ε, g (u z) = u (z + (n:ℂ)) := by
  obtain ⟨_,⟨x,i,rfl⟩,y,j,e⟩ := not_disjoint_iff.mp m
  obtain ⟨n,_,r⟩ := k.compare p o l (d.act l) j i e
  exact ⟨n,fun _ a => (r _ a).symm⟩

/-- No nonzero period fixes any point in the open disk. -/
public theorem Port.free (k : Port U C R ε) (p : Projection U P) (o : IsOpen U)
    (l : Raises P (C ∘ wind) (band ε) u) (d : Deck P g)
    {n : ℤ} (r : n ≠ 0) (e : ∀ z ∈ band ε, g (u z) = u (z + (n:ℂ)))
    (i : x ∈ disk) : g x ≠ x := by
  intro a
  have s := d.raises.unique (Raises.trivial P) p o open_disk
    disk_simple.isPathConnected.isConnected.isPreconnected i a
  obtain ⟨y,j⟩ := (band_connected k.thick).nonempty
  have h : y + (n:ℂ) = y := k.injective p l (band_add j n) j
    ((e y j).symm.trans (s (l.into j)))
  exact r (Int.cast_eq_zero.mp (add_left_cancel (h.trans (add_zero y).symm) : (n:ℂ) = 0))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
