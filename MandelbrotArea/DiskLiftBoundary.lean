module

public import MandelbrotArea.DiskLiftDeck
public import MandelbrotArea.DiskLiftForm
public import MandelbrotArea.DiskLiftClosed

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

/-!
# Deck transformations extend analytically across the circle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

/-- The canonical continuation of a deck map to the unit circle.
The projection itself need not extend on the full circle. -/
public structure ClosedDeck (P g : ℂ → ℂ) : Prop extends Deck P g where
  regular : AnalyticOnNhd ℂ g (closedBall 0 1)
  closed : BijOn g (closedBall 0 1) (closedBall 0 1)
  edge : ∀ z, ‖z‖ = 1 → ‖g z‖ = 1

public theorem Deck.extend (v : Deck P g) :
    ∃ G : ℂ → ℂ, ClosedDeck P G ∧ EqOn G g disk := by
  obtain ⟨a,i,u,q,b⟩ := fractional v.map
  have n : u ≠ 0 := norm_ne_zero_iff.mp (by rw [q]; exact one_ne_zero)
  obtain ⟨A,m,r⟩ := mob_closed i
  let G := fun z => u * mobius a z
  have e : EqOn g G disk := fun _ j => b _ j
  have l : AnalyticOnNhd ℂ G (closedBall 0 1) :=
    fun _ j => analyticAt_const.mul (A _ j)
  have rot : BijOn (fun z => u * z) (closedBall 0 1) (closedBall 0 1) := by
    refine ⟨fun z j => ?_,fun _ _ _ _ h => mul_left_cancel₀ n h,fun z j => ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul,q,one_mul]
      exact mem_closedBall_zero_iff.mp j
    refine ⟨u⁻¹ * z,?_,mul_inv_cancel_left₀ n z⟩
    rw [mem_closedBall_zero_iff,norm_mul,norm_inv,q,inv_one,one_mul]
    exact mem_closedBall_zero_iff.mp j
  have a' : LeftInvOn (mobius a) (mobius a) (closedBall 0 1) := fun _ j => r _ j
  have d : BijOn (mobius a) (closedBall 0 1) (closedBall 0 1) :=
    ⟨m,a'.injOn,fun z j => ⟨_,m j,r z j⟩⟩
  refine ⟨G,⟨⟨DiskMap.of_bij (l.mono ball_subset_closedBall) (v.map.bij.congr e),
    fun _ j => (congrArg P (e j).symm).trans (v.over _ j)⟩,l,rot.comp d,?_⟩,e.symm⟩
  intro z j
  change ‖u * mobius a z‖ = 1
  rw [norm_mul, q, mob_edge i j, one_mul]

public theorem ClosedDeck.agree (v : ClosedDeck P g) (w : ClosedDeck P h)
    (i : EqOn g h disk) : EqOn g h (closedBall 0 1) :=
  i.of_subset_closure v.regular.continuousOn w.regular.continuousOn
    ball_subset_closedBall (by rw [disk,closure_ball _ one_ne_zero])

public theorem ClosedDeck.comp (v : ClosedDeck P g) (w : ClosedDeck P h) :
    ClosedDeck P (g ∘ h) :=
  ⟨v.toDeck.comp w.toDeck,v.regular.comp w.regular w.closed.mapsTo,v.closed.comp w.closed,
    fun _ j => v.edge _ (w.edge _ j)⟩

public theorem ClosedDeck.inverse (v : ClosedDeck P g) :
    ∃ h : ℂ → ℂ, ClosedDeck P h ∧ InvOn h g (closedBall 0 1) (closedBall 0 1) := by
  obtain ⟨h,w,e⟩ := v.toDeck.inverse.extend
  obtain ⟨l,r⟩ := v.map.bij.invOn_invFunOn
  have left : EqOn (h ∘ g) id disk :=
    fun _ i => (e (v.map.bij.mapsTo i)).trans (l i)
  have right : EqOn (g ∘ h) id disk :=
    fun _ i => (congrArg g (e i)).trans (r i)
  have k : closedBall (0:ℂ) 1 ⊆ closure disk := by rw [disk,closure_ball _ one_ne_zero]
  exact ⟨h,w,left.of_subset_closure (w.comp v).regular.continuousOn
    continuousOn_id ball_subset_closedBall k,right.of_subset_closure
      (v.comp w).regular.continuousOn continuousOn_id ball_subset_closedBall k⟩

public theorem Deck.act (v : Deck P g) (k : Raises P f V h) : Raises P f V (g ∘ h) :=
  ⟨v.map.analytic.comp k.analytic k.into,v.map.bij.mapsTo.comp k.into,
    fun z i => (v.over _ (k.into i)).trans (k.over z i)⟩

/-- Two lifts of the same map on a nonempty connected open patch
differ by a single deck transformation defined through the circle. -/
public theorem Projection.collide (p : Projection U P) (o : IsOpen U)
    (d : IsOpen V) (s : IsConnected V) (v : Raises P f V g) (w : Raises P f V h) :
    ∃ G : ℂ → ℂ, ClosedDeck P G ∧ EqOn (G ∘ g) h V := by
  obtain ⟨x,i⟩ := s.nonempty
  obtain ⟨u,k,b⟩ := p.transitive o (v.into i) (w.into i)
    ((w.over x i).trans (v.over x i).symm)
  obtain ⟨G,a,e⟩ := k.extend
  exact ⟨G,a,(a.act v).unique w p o d s.isPreconnected i ((e (v.into i)).trans b)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
