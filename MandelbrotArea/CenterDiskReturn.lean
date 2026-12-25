module

public import MandelbrotArea.CenterDiskAccumulation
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
# Actual quadratic centers in the specified isolated return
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
public lemma return_analytic (n : ℕ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun z : ℂ × ℂ ↦ (quad z.1)^[n] z.2) p := by
  induction n with
  | zero => exact analyticAt_snd
  | succ n ih =>
    simp only [iterate_succ_apply',quad]
    exact (ih.fun_pow 2).fun_add analyticAt_fst

public theorem returns (p : 0 < R) (o : IsOpen U) (v : IsOpen V)
    (k : IsCompact (closure U))
    (s : ∀ t ∈ ball c R, QuadraticLike ((quad t)^[n]) (source n U V t) V) :
    Panel (fun t ↦ (quad t)^[n]) (source n U V) (fun _ ↦ V) c R := by
  obtain ⟨B,b⟩ := k.isBounded.exists_norm_le
  refine ⟨p,s,?_,fun _ _ _ _ ↦ return_analytic _ _,|B|,abs_nonneg _,
    fun _ _ x m ↦ (b x (subset_closure m.1)).trans (le_abs_self _)⟩
  intro t _ x m
  exact (continuous_snd.continuousAt.eventually (o.eventually_mem m.1)).and
    ((return_analytic n (t,x)).continuousAt.eventually (v.eventually_mem m.2))

/-- The near centers can be taken to be actual quadratic centers with
a periodic critical orbit confined to the designated return. -/
public theorem return_centers (p : 0 < R) (o : IsOpen U) (v : IsOpen V)
    (k : IsCompact (closure U)) (i : 0 < n)
    (s : ∀ t ∈ ball c R, QuadraticLike ((quad t)^[n]) (source n U V t) V)
    (j : ∀ t ∈ ball c R, ∃ H : ℂ ≃ₜ ℂ, Principal ((quad t)^[n]) (source n U V t) (f t) H)
    (l : a ∈ ball c R) (h : f a ∈ M) (e : a ∉ interior (f ⁻¹' M)) :
    a ∈ closure {t ∈ ball c R | (0:ℂ) ∈ little n U V t ∧ t ∈ centers ∧ f t ∈ centers} := by
  rw [← mem_compl_iff,← closure_compl] at e
  refine closure_mono ?_ ((returns p o v k s).accumulation j l h e)
  rintro t ⟨⟨m,b,z⟩,q⟩
  have y : (quad t)^[n*(b+1)] 0 = 0 := by rw [iterate_mul];exact z.2
  refine ⟨m,periodic z,⟨n*(b+1)-1,?_⟩,q⟩
  rw [← zero_start,Nat.sub_add_cancel (Nat.mul_pos i (Nat.succ_pos _))]
  exact y

end Trail
end
end MandelbrotArea.Periods.Parapuzzle
