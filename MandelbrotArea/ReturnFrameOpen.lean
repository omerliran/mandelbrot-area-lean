module

public import MandelbrotArea.ReturnFrameBound
public import MandelbrotArea.ReturnFrameWalls
public import MandelbrotArea.ReturnFrameMoving
public import MandelbrotArea.ReturnFrameNest
public import MandelbrotArea.ReturnFrameChoose
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# Openness of the strict finite itinerary conditions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k N : ℕ} {D E V U : Set ℂ} {x y z a c : ℂ} {L δ r σ : ℝ}
  {ψ φ g f : ℂ → ℂ}
variable {b : Sizes} {ι : Type*} {F : Filter ι} {P Q : ι → ℂ → ℂ} {X : ι → ℂ}

/-- It suffices to continue a slightly smaller pair of charts. The
first shrink leaves an open margin for the second shrink. Along every
converging ultrafilter one may use arbitrary compatible lifts. -/
public theorem Strict.stable (h : Strict b m n x ψ φ) (u : Ultrafilter ι)
    (l : Tendsto X (u : Filter ι) (𝓝 x)) : ∀ᶠ i in (u : Filter ι), X i ∈ admits b m n := by
  obtain ⟨t,p,q,ls,lt,s,v⟩ := h.choose
  have p2 : 0 < t^2 := by positivity
  have q2 : t^2 < 1 := pow_lt_one₀ p.le q (by decide)
  obtain ⟨P,Q,g,w,c,d,ds,dt,a,e⟩ := converging_lifts u h p q l
  have f := shrink_chart h.base.target p2 q2
  have inside : shrink φ (t^2) '' disk ⊆ φ '' disk := by
    rw [shrink_disk _ p2]
    exact image_mono (ball_subset_ball q2.le)
  have first : g '' disk ⊆ ψ '' disk := by
    rw [disk,e _ le_rfl,mul_one]
    exact image_mono (ball_subset_ball q.le)
  have nest := nesting_estimates u h p q l s v
    (w.mono fun _ k => ⟨k.1,k.2.1⟩) c d a e
  have walls := tower_persists u h.base q q2 l a.analytic.continuousOn first
    f.analytic.continuousOn inside c d
  have B := bound_persists u p2 q2 f.analytic.continuousOn d
    (fun _ k => h.bounded _ (subset_closure (inside k))) tendsto_const_nhds
  have T := bound_persists u p2 q2 f.analytic.continuousOn d
    (fun _ k => h.original _ (subset_closure (inside k)))
    (tendsto_const_nhds.mul (dyn_tendsto m l).norm)
  filter_upwards [w,nest,walls,B,T,(dyn_tendsto m l).eventually_ne h.base.ne,
    l.norm.eventually (gt_mem_nhds h.param),
    (tendsto_const_nhds.mul ds).eventually (lt_mem_nhds ls),
    (tendsto_const_nhds.mul dt).eventually (lt_mem_nhds lt)]
    with i wt ht u B T ne y r₁ r₂
  obtain ⟨ps,pt,z,eq⟩ := wt
  have sub := shrink_closure pt.analytic.continuousOn p2 q2
  refine ⟨shrink (P i) t,shrink (Q i) (t^2),
    ⟨ne,shrink_chart ps p q,shrink_chart pt p2 q2,?_,shrink_eq p q eq,?_,?_⟩,y,?_,?_,
    fun _ j => B _ (sub j),fun _ j => T _ (sub j),ht.1,ht.2⟩
  · simp [shrink,z]
  · rw [shrink_disk _ p]
    exact u.1
  · rw [shrink_disk _ p,shrink_disk _ p2]
    exact u.2
  · rw [shrink_norm ps.analytic p]
    exact r₁
  rw [shrink_norm pt.analytic p2]
  exact r₂

public theorem open_admits (b : Sizes) (m n : ℕ) : IsOpen (admits b m n) := by
  apply isOpen_iff_ultrafilter.mpr
  rintro x ⟨ψ,φ,h⟩ u l
  exact h.stable u (X := id) (tendsto_id.mono_right l)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
