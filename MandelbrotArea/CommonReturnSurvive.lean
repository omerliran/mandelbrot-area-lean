module

public import MandelbrotArea.CommonReturnIterate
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
# Persistence of the limiting itinerary in the open source
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k N : ℕ} {D E V U W K H A B S T : Set ℂ} {x y z a c : ℂ} {L δ r σ : ℝ}
  {ψ φ g f : ℂ → ℂ} {b : Sizes} {ι : Type*} {u : Ultrafilter ι}
  {P Q R : ι → ℂ → ℂ} {X : ι → ℂ} {M J : ι → ℕ}

/-- Surviving the first n tests in the source of a return. -/
@[expose] public def survives (m : ℕ) (x : ℂ) (ψ : ℂ → ℂ) (n : ℕ) :=
  {z : ℂ | ∀ j < n, (normalized m x)^[j] z ∈ ψ '' disk}

public lemma survives_mono (p : k ≤ n) : survives m x ψ n ⊆ survives m x ψ k :=
  fun _ h j s => h j (s.trans_le p)

public lemma Weak.early_point (h : Weak b m n x ψ φ) (v : z ∈ ψ '' disk)
    (w : normalized m x z ∈ ψ '' disk) : z ∈ ψ '' closedBall 0 b.r := by
  obtain ⟨u,y,rfl⟩ := v
  obtain ⟨t,a,e⟩ := h.collar w
  rw [h.base.equation u y] at e
  have eq := h.base.target.bij.injOn (b.small_disk a) (disk_square y) e
  rw [eq,mem_closedBall_zero_iff,norm_pow] at a
  refine ⟨u,mem_closedBall_zero_iff.mpr ?_,rfl⟩
  nlinarith [b.inner,norm_nonneg u]

public lemma Weak.long (h : Weak b m n x ψ φ) : 0 ∈ survives m x ψ n := by
  have eq (j : ℕ) : (normalized m x)^[j] 0 = (mark m j).eval x := by
    induction j with
    | zero => simp [mark_zero]
    | succ j ih => rw [iterate_succ_apply',ih,mark_next h.base.ne]
  intro j l
  rw [eq j]
  exact image_mono b.inner_disk (h.early j l)

/-- A long surviving orbit under moving returns has its limiting
initial point in the limiting filled set. The return periods may vary. -/
public theorem survives_limit {D : ι → ℕ}
    (h : ∀ᶠ i in (u : Filter ι), Weak b (M i) (J i) (X i) (P i) (Q i))
    (a : ContinuousOn ψ disk) (c : TendstoLocallyUniformlyOn P ψ (u : Filter ι) disk)
    (l : Along u (fun i => normalized (M i) (X i)) f (ψ '' disk))
    (v : Tendsto D (u : Filter ι) atTop) {Z : ι → ℂ}
    (p : ∀ᶠ i in (u : Filter ι), Z i ∈ survives (M i) (X i) (P i) (D i))
    (t : Tendsto Z (u : Filter ι) (𝓝 z)) : z ∈ filled f (ψ '' disk) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    apply image_mono b.inner_disk
    apply subdisk_limit u b.upper a c (l.iterate j ih t)
    filter_upwards [h,p,v.eventually (eventually_gt_atTop (j+1))] with i w s r
    apply w.early_point (s j (by omega))
    rw [← iterate_succ_apply' (normalized (M i) (X i)) j]
    exact s _ r

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
