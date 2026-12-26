module

public import MandelbrotArea.ReturnFrameDisk
public import MandelbrotArea.ReturnFrameImages
public import MandelbrotArea.ReturnFrameKernelLimit
public import MandelbrotArea.StationaryMontel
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
# Compactness of normalized disk charts independent of the period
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

/-- Keep a common ultrafilter when comparing different witnesses.
Bounds on the open disk and a lower derivative bound suffice. -/
public theorem normal_chart (u : Ultrafilter ι) (s : 0 < σ)
    (h : ∀ᶠ i in (u : Filter ι), DiskMap (P i) (P i '' disk) ∧ σ ≤ ‖deriv (P i) 0‖ ∧
      ∀ w ∈ disk, ‖P i w‖ ≤ L) :
    ∃ f : ℂ → ℂ, DiskMap f (f '' disk) ∧ σ ≤ ‖deriv f 0‖ ∧
      TendstoLocallyUniformlyOn P f (u : Filter ι) disk ∧
      TendstoLocallyUniformlyOn (deriv ∘ P) (deriv f) (u : Filter ι) disk := by
  obtain ⟨f,a,l,d⟩ := Stationary.montel u (F := P) (V := disk) isOpen_ball
    (fun _ _ sub => ⟨L,h.mono (fun _ t =>
      ⟨t.1.analytic.mono sub,fun _ w => t.2.2 _ (sub w)⟩)⟩)
  have p : σ ≤ ‖deriv f 0‖ :=
    ge_of_tendsto (d.tendsto_at Charts.center_mem).norm (h.mono fun _ t => t.2.1)
  exact ⟨f,limit_disk a l (h.mono fun _ t => t.1) (norm_pos_iff.mp (s.trans_le p)),p,l,d⟩

/-- A compact limit of pairs of normalized charts, with no condition on
the periods or depths. -/
public theorem weak_pair (u : Ultrafilter ι) {M N : ι → ℕ}
    (h : ∀ᶠ i in (u : Filter ι), Weak b (M i) (N i) (X i) (P i) (Q i)) :
    ∃ ψ φ : ℂ → ℂ, DiskMap ψ (ψ '' disk) ∧ DiskMap φ (φ '' disk) ∧
      b.σ ≤ ‖deriv ψ 0‖ ∧ b.σ ≤ ‖deriv φ 0‖ ∧
      TendstoLocallyUniformlyOn P ψ (u : Filter ι) disk ∧
      TendstoLocallyUniformlyOn Q φ (u : Filter ι) disk ∧
      ψ 0 = 0 ∧ ψ '' disk ⊆ φ '' closedBall 0 (b.r^2) ∧
      ∀ z ∈ φ '' disk, ‖z‖ ≤ b.L := by
  obtain ⟨ψ,s,d,l,_⟩ := normal_chart u (P := P) (L := b.L) b.lower (h.mono fun i w =>
    ⟨w.base.source,w.src,fun z h => w.bounded _ (image_mono b.small_disk
      (w.collar (mem_image_of_mem _ h)))⟩)
  obtain ⟨φ,t,e,r,_⟩ := normal_chart u (P := Q) (L := b.L) b.lower (h.mono fun i w =>
    ⟨w.base.target,w.tgt,fun z h => w.bounded _ (mem_image_of_mem _ h)⟩)
  refine ⟨ψ,φ,s,t,d,e,l,r,?_,?_,?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (l.tendsto_at Charts.center_mem)
      tendsto_const_nhds (h.mono fun _ w => w.base.zero)
  · rintro _ ⟨z,p,rfl⟩
    exact subdisk_limit u b.small t.analytic.continuousOn r (l.tendsto_at p)
      (h.mono fun _ w => w.collar (mem_image_of_mem _ p))
  rintro _ ⟨z,p,rfl⟩
  exact le_of_tendsto (r.tendsto_at p).norm
    (h.mono fun _ w => w.bounded _ (mem_image_of_mem _ p))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
