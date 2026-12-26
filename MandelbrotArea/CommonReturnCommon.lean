module

public import MandelbrotArea.CommonReturnLimit
public import MandelbrotArea.CommonReturnEquality
public import MandelbrotArea.CommonReturnPull
public import MandelbrotArea.ReturnFrameInterior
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
# Uniform comparison of long finite return domains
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

variable {P' Q' : ι → ℂ → ℂ} {Z : ι → ℂ}

/-- Every sufficiently long surviving trajectory starts in the same
component of the intersection of the two moving source disks as zero. -/
public theorem common_points (u : Ultrafilter ι) {D : ι → ℕ}
    (j : Tendsto J (u : Filter ι) atTop) (d : Tendsto D (u : Filter ι) atTop)
    (h : ∀ᶠ i in (u : Filter ι), Weak b (M i) (J i) (X i) (P i) (Q i))
    (k : ∀ᶠ i in (u : Filter ι), Weak b (M i) (J i) (X i) (P' i) (Q' i))
    (p : ∀ᶠ i in (u : Filter ι), Z i ∈ survives (M i) (X i) (P i) (D i)) :
    ∀ᶠ i in (u : Filter ι), Z i ∈ connectedComponentIn (P i '' disk ∩ P' i '' disk) 0 := by
  obtain ⟨ψ,φ,f,a,_,s,c,_,l⟩ := weak_model u j h
  obtain ⟨ψ',φ',g,a',_,s',c',_,l'⟩ := weak_model u j k
  have eq := l.same l' s s' (fun _ z => (normalized_analytic _ _ z (mem_univ _)).differentiableAt)
  have bound : closedBall (0:ℂ) b.L ∈ u.map Z := by
    apply Ultrafilter.mem_map.mpr
    filter_upwards [h,p,d.eventually (eventually_gt_atTop 0)] with i e v r
    have z : Z i ∈ P i '' disk := v 0 r
    exact mem_closedBall_zero_iff.mpr (e.bounded _ (image_mono b.small_disk (e.collar z)))
  obtain ⟨z,_,r⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ bound
  rw [Ultrafilter.coe_map] at r
  have t : Tendsto Z (u : Filter ι) (𝓝 z) := r
  have b := survives_limit h a.analytic.continuousOn c l d p t
  have both : filled f (ψ '' disk) ⊆ ψ '' disk ∩ ψ' '' disk :=
    subset_inter s.inside (eq.subset.trans s'.inside)
  obtain ⟨ρ,y,w⟩ := nhds_basis_closedBall.mem_iff.mp
    ((s.quad.open_source.inter s'.quad.open_source).mem_nhds (both b))
  let K := filled f (ψ '' disk) ∪ closedBall z ρ
  have cp : IsCompact K := s.compact.union (isCompact_closedBall _ _)
  have con : IsPreconnected K :=
    s.connected.2.union' ⟨z,b,mem_closedBall_self y.le⟩ (convex_closedBall _ _).isPreconnected
  have sub : K ⊆ ψ '' disk ∩ ψ' '' disk := union_subset both w
  have first := compact_inside a c (h.mono fun _ v => v.base.source.analytic) le_rfl cp
    (sub.trans inter_subset_left)
  have second := compact_inside a' c' (k.mono fun _ v => v.base.source.analytic) le_rfl cp
    (sub.trans inter_subset_right)
  filter_upwards [first,second,t.eventually (closedBall_mem_nhds _ y)] with i v v' u
  exact con.subset_connectedComponentIn (Or.inl s.critical) (subset_inter v v') (Or.inr u)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
