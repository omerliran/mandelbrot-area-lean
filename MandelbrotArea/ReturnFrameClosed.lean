module

public import MandelbrotArea.ReturnFrameNormal
public import MandelbrotArea.ReturnFrameStable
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
# Weak disk witnesses on the closure of a parameter window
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

public lemma mark_tendsto (m j : ℕ) (l : Tendsto X F (𝓝 x)) :
    Tendsto (fun i => (mark m j).eval (X i)) F (𝓝 ((mark m j).eval x)) :=
  ((mark m j).continuous.continuousAt (x := x)).tendsto.comp l

/-- Disjoint towers, even with unmarked choices of charts, persist at
boundary parameters. Nondegeneracy of the target prevents loss of scale. -/
public theorem weak_limit (u : Ultrafilter ι) (l : Tendsto X (u : Filter ι) (𝓝 x))
    (h : ∀ᶠ i in (u : Filter ι), Weak b m n (X i) (P i) (Q i)) :
    ∃ ψ φ : ℂ → ℂ, Weak b m n x ψ φ ∧ TendstoLocallyUniformlyOn P ψ (u : Filter ι) disk ∧
      TendstoLocallyUniformlyOn Q φ (u : Filter ι) disk := by
  obtain ⟨ψ,φ,s,t,a,d,c,e,z,p,y⟩ := weak_pair (M := fun _ => m) (N := fun _ => n) u h
  have orig : ∀ w ∈ φ '' disk, ‖w‖ ≤ b.T * ‖dyn x m‖ := by
    rintro _ ⟨w,v,rfl⟩
    exact le_of_tendsto_of_tendsto (e.tendsto_at v).norm
      (tendsto_const_nhds.mul (dyn_tendsto m l).norm)
      (h.mono fun _ j => j.original _ (mem_image_of_mem _ v))
  have ne : dyn x m ≠ 0 := by
    intro bad
    have zero (w) (v : w ∈ disk) : φ w = 0 := by
      simpa [bad] using orig _ (mem_image_of_mem _ v)
    have b : (1/2 : ℂ) ∈ disk := by norm_num [disk]
    have := t.bij.injOn Charts.center_mem b ((zero _ Charts.center_mem).trans (zero _ b).symm)
    norm_num at this
  refine ⟨ψ,φ,⟨⟨ne,s,t,z,?_,?_,?_⟩,le_of_tendsto l.norm (h.mono fun _ w => w.param),
    a,d,y,orig,p,?_,?_⟩,c,e⟩
  · intro w hw
    exact tendsto_nhds_unique_of_eventuallyEq (normalized_tendsto m ne l (c.tendsto_at hw))
      (e.tendsto_at (disk_square hw)) (h.mono fun _ v => v.base.equation _ hw)
  · intro i j q r f
    exact frame_disjoint m i j l ne s s c c
      (h.mono fun _ v => ⟨v.base.source,v.base.source,v.base.tower _ _ q r f⟩)
  · intro i q r
    simpa using frame_disjoint m i 0 l ne s t c e (h.mono fun _ v =>
      ⟨v.base.source,v.base.target,by simpa using v.base.outside i q r⟩)
  · intro j q
    exact subdisk_limit u b.upper s.analytic.continuousOn c (mark_tendsto m j l)
      (h.mono fun _ v => v.early j q)
  exact subdisk_limit u b.small t.analytic.continuousOn e (mark_tendsto m n l)
    (h.mono fun _ v => v.last)

public theorem closure_admits (h : x ∈ closure (admits b m n)) :
    ∃ ψ φ, Weak b m n x ψ φ := by
  obtain ⟨u,k,t⟩ := mem_closure_iff_ultrafilter.mp h
  choose! P Q bnd using fun y (p : y ∈ admits b m n) =>
    (show ∃ ψ φ, Strict b m n y ψ φ from p)
  have l : Tendsto (fun z => z) (u : Filter ℂ) (𝓝 x) := tendsto_id.mono_right t
  have p : ∀ᶠ i in (u : Filter ℂ), i ∈ admits b m n := k
  obtain ⟨ψ,φ,w,_⟩ := weak_limit u l (p.mono fun i j => (bnd i j).weak)
  exact ⟨ψ,φ,w⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
