module

public import MandelbrotArea.ReturnFrameOrbit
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
# Strict returns give both boundary margins and genuine itineraries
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

public lemma Strict.weak (h : Strict b m n x ψ φ) : Weak b m n x ψ φ := by
  have sub : ψ '' disk ⊆ φ '' closedBall 0 (b.r^2) :=
    subset_closure.trans (h.collar.trans (image_mono ball_subset_closedBall))
  refine ⟨h.base,h.param.le,h.src.le,h.tgt.le,fun z l => (h.bounded z (subset_closure l)).le,
    fun z l => (h.original z (subset_closure l)).le,sub,?_,sub (h.visits n le_rfl)⟩
  intro j p
  obtain ⟨z,d,e⟩ := h.visits j p.le
  obtain ⟨w,wq,eq⟩ := sub (h.visits (j+1) p)
  rw [mark_next h.base.ne,← e,h.base.equation z d] at eq
  have l := h.base.target.bij.injOn (b.small_disk wq) (disk_square d) eq
  rw [l,mem_closedBall_zero_iff,norm_pow] at wq
  refine ⟨z,mem_closedBall_zero_iff.mpr ?_,e⟩
  nlinarith [b.inner,norm_nonneg z]

public lemma physical_map (h : DiskMap f (f '' disk)) (v : dyn x m ≠ 0) :
    DiskMap (physical m x ∘ f) (physical m x '' (f '' disk)) := by
  refine DiskMap.of_bij (fun z p => (h.analytic z p).div_const) ?_
  rw [image_image]
  exact (show InjOn (physical m x ∘ f) disk from fun _ s _ t e =>
    h.bij.injOn s t (div_left_inj' v |>.mp e)).bijOn_image

public lemma Frame.physical_lift (h : Frame m x ψ φ) :
    Lift ((quad x)^[m+1]) (physical m x ∘ φ)
      (physical m x '' (ψ '' disk)) (physical m x '' (φ '' disk)) := by
  refine ⟨physical_map h.target h.ne,physical m x ∘ ψ,physical_map h.source h.ne,?_,?_⟩
  · simp [h.zero,physical]
  intro w hw
  rw [Function.comp_apply,Function.comp_apply,← h.equation w hw,physical,physical,normalized,
    mul_div_cancel_left₀ _ h.ne]

public lemma Weak.return_map (h : Weak b m n x ψ φ) :
    QuadraticLike ((quad x)^[m+1])
      (physical m x '' (ψ '' disk)) (physical m x '' (φ '' disk)) := by
  have p := h.base.physical_lift
  have compact : IsCompact (physical m x '' (φ '' closedBall 0 (b.r^2))) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (h.base.target.analytic.continuousOn.mono b.small_disk)).image
        (continuous_id'.div_const _)
  have sub := closure_minimal (image_mono (f := physical m x) h.collar) compact.isClosed
  exact ⟨p.open_source,p.open_target,compact.of_isClosed_subset isClosed_closure sub,
    sub.trans (image_mono (image_mono b.small_disk)),(iterate_entire x _).mono (subset_univ _),
    p.maps,p.proper,p.degree_two⟩

public lemma Strict.itinerary (h : Strict b m n x ψ φ) :
    Itinerary m n x (physical m x '' (ψ '' disk)) (physical m x '' (φ '' disk)) b.L := by
  refine ⟨h.weak.return_map,h.base.tower,h.base.outside,?_,?_⟩
  · intro j p
    refine ⟨_,h.visits j p,?_⟩
    rw [physical,eval_mark,mul_div_cancel_left₀ _ h.base.ne]
  rintro z ⟨w,l,rfl⟩
  rw [physical,mul_div_cancel₀ _ h.base.ne]
  exact h.weak.bounded _ (image_mono b.small_disk (h.weak.collar l))

public lemma admits_mono (p : j ≤ n) : admits b m n ⊆ admits b m j := by
  rintro x ⟨ψ,φ,h⟩
  exact ⟨ψ,φ,{ h with visits := fun i l => h.visits i (l.trans p) }⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
