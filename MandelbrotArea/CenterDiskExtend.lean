module

public import MandelbrotArea.CenterDiskTree
public import MandelbrotArea.CenterDiskContinuum
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen


import Ray.Multibrot.Bottcher
import Ray.Dynamics.Potential
import Ray.Multibrot.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Moving the limit set while preserving collisions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Trail
open Motion Outside Renorm Renorm.Julia Renorm.Access Gluing Rim
open Renorm.Envelope
open RiemannSphere OneDimension
open Surgery.Flow
open Backward.Tube.Slice (ann)
open Complex (exp)
open scoped OnePoint RiemannSphere
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {J L : ℂ → Set ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}
@[expose] public def cluster (f : ℂ → ℂ) (U : Set ℂ) :=
  {x | ∀ n, x ∈ closure (deep f U n)}

public lemma deep_sub (f : ℂ → ℂ) (U : Set ℂ) (n : ℕ) : deep f U n ⊆ tree f U := by
  rintro x ⟨i,_,l⟩
  exact ⟨i,l⟩

public lemma cluster_sub (f : ℂ → ℂ) (U : Set ℂ) :
    cluster f U ⊆ closure (tree f U) :=
  fun _ v ↦ closure_mono (deep_sub _ _ 0) (v _)

public lemma cluster_nodes (s : Principal f U a H) (h : a ∈ M) (u : a ≠ 0) :
    MapsTo H.symm (frontier (body a)) (cluster f U) := by
  intro z v n
  refine H.symm.continuous.continuousWithinAt.mem_closure (density h u v n) ?_
  rintro y ⟨i,j,d⟩
  exact ⟨i,j,nodes s h d⟩

public lemma deep_next (f : ℂ → ℂ) (U : Set ℂ) :
    MapsTo f (deep f U 1) (tree f U) := by
  rintro y ⟨i,j,d⟩
  cases i with
  | zero => omega
  | succ i => exact ⟨i,d.parent⟩

/-- A continuous injective transport of the limiting tree into another
filled set, retaining the dynamics only on those limit points. -/
public structure Transfer (f g : ℂ → ℂ) (U V : Set ℂ) (u : ℂ → ℂ) : Prop where
  cont : ContinuousOn u (cluster f U)
  inj : InjOn u (cluster f U)
  maps : MapsTo u (cluster f U) (filled g V)
  equation : ∀ z ∈ cluster f U, g (u z) = u (f z)

public theorem Panel.transfer (s : Panel F J L c R) (e : Clear F J c R)
    (v : a ∈ ball c R) :
    ∃ u : ℂ → ℂ, Transfer (F c) (F a) (J c) (J a) u := by
  obtain ⟨G,B,h⟩ := s.track e
  let X := tree (F c) (J c)
  let u := motionExt X G a
  have d : ContinuousOn u (closure X) :=
    (motionExt_continuousOn_prod h.bounded).comp
      (f:=fun z ↦ (a,z)) (continuousOn_const.prodMk continuousOn_id)
      (fun _ m ↦ ⟨v,m⟩)
  have j : InjOn u (closure X) := (lambda_lemma_boundedMotion h.bounded).inj _ v
  have p (x) (m : x ∈ X) : u x = G a x := motionExt_eq_on h.bounded v m
  have t : MapsTo u (cluster (F c) (J c)) (filled (F a) (J a)) := by
    intro x m
    apply survivor (s.fiber _ v)
    intro n
    refine ((d _ ((cluster_sub _ _) m)).mono
      ((deep_sub _ _ n).trans subset_closure)).mem_closure (m n) ?_
    rintro z ⟨i,w,l⟩
    rw [p _ ⟨_,l⟩]
    exact ⟨i,w,(h.follows _ _ l).lands _ v⟩
  refine ⟨u,d.mono (cluster_sub _ _),j.mono (cluster_sub _ _),t,fun x m ↦ ?_⟩
  let S := deep (F c) (J c) 1
  have o := mem_ball_self (x:=c) s.pos
  have r := s.fiber _ o
  have _ : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (m 1)
  have b : Tendsto u (𝓝[S] x) (𝓝 (u x)) :=
    (d _ (cluster_sub _ _ m)).mono ((deep_sub _ _ 1).trans subset_closure)
  have l : Tendsto (F a ∘ u) (𝓝[S] x) (𝓝 (F a (u x))) := ((s.fiber _ v).analytic _ (t m 0)).continuousAt.tendsto.comp b
  have w : ContinuousWithinAt (F c) S x := (r.analytic _ (survivor r m 0)).continuousAt.continuousWithinAt (s:=S)
  have a₀ := deep_next (F c) (J c)
  have y : F c x ∈ closure X := w.mem_closure (m 1) a₀
  have k := (d _ y).tendsto.comp (w.tendsto_nhdsWithin (a₀.mono_right subset_closure))
  refine tendsto_nhds_unique l (k.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z i
  rw [comp_apply,comp_apply,p _ (a₀ i),p _ (deep_sub _ _ 1 i)]
  obtain ⟨n,j₀,b₀⟩ := i
  cases n with
  | zero => omega
  | succ n => exact (h.equation s e b₀ v).symm

end Trail
end
end MandelbrotArea.Periods.Parapuzzle
