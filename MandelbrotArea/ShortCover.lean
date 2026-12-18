module

public import MandelbrotArea.ShortRepels
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Contractible

/-!
# Covering by shorter periodic points

Marking any shorter periodic point over an attracting component
is an unbranched finite covering. Here a fixed compact ball suffices,
because all the relevant solutions lie in its interior.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

open Topology

variable {m q : ℕ} {c p : ℂ}

@[expose] public def displacement (m : ℕ) (x : ℂ × ℂ) := move m x - x.2
@[expose] public def system (m : ℕ) (x : ℂ × ℂ) := (displacement m x,x.1)
@[expose] public def large : Set (ℂ × ℂ) := closedBall 0 4

public lemma an_displacement (m : ℕ) (x : ℂ × ℂ) : AnalyticAt ℂ (displacement m) x :=
  (an_move _ _).sub analyticAt_snd

public lemma an_system (m : ℕ) (x : ℂ × ℂ) : AnalyticAt ℂ (system m) x :=
  (an_displacement _ _).prod analyticAt_fst

public lemma dz_displacement (m : ℕ) (c p : ℂ) :
    dz (displacement m) (c,p) = mulAt c p m - 1 :=
  (vertical _ (an_displacement m (c,p))).unique
    ((state _ _ _).2.fun_sub (hasDerivAt_id' _))

public lemma bijective_system (l : mulAt c p m ≠ 1) :
    Bijective (fderiv ℂ (system m) (c,p)) := by
  have v := parameter_kernel (an_displacement m (c,p))
    (by rw [dz_displacement]; exact sub_ne_zero.mpr l)
  let L := fderiv ℂ (system m) (c,p)
  have t : Injective L := fun u w h ↦
    sub_eq_zero.mp (v (u-w) (by change L (u-w) = 0; rw [map_sub,h,sub_self]))
  exact ⟨t,(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp t⟩

public lemma eligible {x : ℂ × ℂ} (p : 0 < m) (l : m < q)
    (t : system m x ∈ {0} ×ˢ layer q) :
    x ∈ interior large ∧ Bijective (fderiv ℂ (system m) x) := by
  have c : x.1 ∈ layer q := t.2
  have b : point x.1 x.2 m = x.2 := sub_eq_zero.mp (show displacement m x = 0 from t.1)
  have v := in_M c
  refine ⟨?_,bijective_system (fun e ↦ (shorter_repels c p l b).ne' (by rw [e,norm_one]))⟩
  apply interior_maximal (show ball (0:ℂ × ℂ) 4 ⊆ large from ball_subset_closedBall) isOpen_ball
  rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
  exact ⟨lt_of_le_of_lt (show ‖x.1‖ ≤ 2 from critical_bound v 0) (by norm_num),
    lt_of_le_of_lt (bounded v p b) (by norm_num)⟩

public theorem cover (p : 0 < m) (l : m < q) :
    IsCoveringMapOn (large.domRestrict (system m)) ({0} ×ˢ layer q) := by
  let s := large ∩ system m ⁻¹' ({0} ×ˢ layer q)
  let _ : CompactSpace large := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have loc : IsLocalHomeomorphOn (system m) s := by
    intro x hx
    let L := fderiv ℂ (system m) x
    let i := (LinearEquiv.ofBijective L.toLinearMap
      (eligible p l hx.2).2).toContinuousLinearEquiv
    have d : HasStrictFDerivAt (system m) i.toContinuousLinearMap x :=
      (an_system m x).hasStrictFDerivAt
    exact ⟨d.toOpenPartialHomeomorph _,d.mem_toOpenPartialHomeomorph_source,rfl⟩
  have co : Continuous (system m) :=
    continuous_iff_continuousAt.mpr fun x ↦ (an_system m x).continuousAt
  change IsCoveringMapOn (system m ∘ (Subtype.val : large → ℂ × ℂ)) _
  apply IsCoveringMapOn.of_isLocalHomeomorphOn (co.comp continuous_subtype_val)
  exact loc.comp (restrict_open fun _ hx ↦ (eligible p l hx).1)
    (fun x hx ↦ ⟨x.property,hx⟩)

end NeutralCycle

end
end MandelbrotArea.Periods
