module

public import MandelbrotArea.LiftedArcEnd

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
# Deck translates of the same boundary arc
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

public theorem ClosedDeck.identity (P : ℂ → ℂ) : ClosedDeck P id :=
  ⟨⟨DiskMap.of_bij (fun _ _ => analyticAt_id) (bijOn_id _),fun _ _ => rfl⟩,
    fun _ _ => analyticAt_id,bijOn_id _,fun _ e => e⟩

/-- The same period action on the open band and along the ideal circle. -/
public theorem EndLift.period (l : EndLift P C ε u) (k : Port U C R ε)
    (p : Projection U P) (o : IsOpen U) (n : ℤ) :
    ∃ g : ℂ → ℂ, ClosedDeck P g ∧ g '' shore u = shore u ∧
      (∀ z ∈ band ε, g (u z) = u (z + (n:ℂ))) ∧
      ∀ z ∈ axis, g (u z) = u (z + (n:ℂ)) := by
  obtain ⟨g,w,r⟩ := k.translate p o l.toRaises n
  exact ⟨g,w,l.push l.toBank w n r,r,l.pass l.toBank w n r⟩

public theorem EndLift.pair (l : EndLift P C ε u) (m : EndLift P C ε v)
    (k : Port U C R ε) (p : Projection U P) (o : IsOpen U)
    (w : ClosedDeck P g) (i : ¬ Disjoint (g '' shore u) (shore v)) :
    ∃ n : ℤ, (∀ z ∈ band ε, g (u z) = v (z + (n:ℂ))) ∧
      ∀ z ∈ axis, g (u z) = v (z + (n:ℂ)) := by
  obtain ⟨h,d,e,b⟩ := l.move k p w
  rw [← b] at i
  have a : ¬ Disjoint (h '' band ε) (v '' band ε) := fun t => i (d.disjoint m.toBank t)
  obtain ⟨_,⟨x,t,rfl⟩,y,j,q⟩ := not_disjoint_iff.mp a
  obtain ⟨n,_,f⟩ := k.compare p o m.toRaises d.toRaises j t q
  have r : ∀ z ∈ band ε, g (u z) = v (z + (n:ℂ)) := fun _ s =>
    (e s).symm.trans (f _ s).symm
  exact ⟨n,r,l.pass m.toBank w n r⟩

/-- The open arcs at one end are equal or disjoint, including after
an arbitrary change of sheets. -/
public theorem EndLift.alternative (l : EndLift P C ε u) (m : EndLift P C ε v)
    (k : Port U C R ε) (p : Projection U P) (o : IsOpen U) (w : ClosedDeck P g) :
    g '' shore u = shore v ∨ Disjoint (g '' shore u) (shore v) := by
  apply or_iff_not_imp_right.mpr
  intro i
  obtain ⟨n,r,_⟩ := l.pair m k p o w i
  exact l.push m.toBank w n r

/-- The action on the arc determines the integer shift uniquely. -/
public theorem EndLift.unique (l : EndLift P C ε u) (k : Port U C R ε)
    (p : Projection U P) {n m : ℤ} (i : x ∈ axis)
    (a : g (u x) = u (x + (n:ℂ))) (b : g (u x) = u (x + (m:ℂ))) : n = m := by
  have t : x + (n:ℂ) ∈ axis := by simpa [axis] using i
  have r : x + (m:ℂ) ∈ axis := by simpa [axis] using i
  exact Int.cast_injective (α:=ℂ) (add_left_cancel (l.axis_inj k p t r (a.symm.trans b)))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
