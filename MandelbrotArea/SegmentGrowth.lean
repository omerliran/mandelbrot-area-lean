module

public import MandelbrotArea.SegmentEnergy
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# One-sided growth along a closed interval

Both bounds use the same exponent. The first is spent before a
mean-value point, the second after it. Tests are required only where
the quantity being controlled is positive.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

namespace Segment

open Renorm Renorm.RealBounds

variable {a c : ℝ} {r : ℝ} {n i j q : ℕ} {g : ℂ → ℂ}
variable {z : ℂ} {K η : ℝ}

variable {t : ℝ}

private lemma decline {f : ℝ → ℝ} (l : c < a) (d : ContinuousOn f (Icc c a))
    (p : 0 < f a) (h : ∀ u ∈ Ioo c a, 0 < f u → ∃ b, HasDerivAt f b u ∧ b ≤ 0)
    (x : t ∈ Icc c a) : f a ≤ f t := by
  let k := fun u : ℝ ↦ max c (min u a)
  have e (u) (hu : u ∈ Icc c a) : k u = u :=
    (congrArg (max c) (min_eq_left hu.2)).trans (max_eq_right hu.1)
  have f1 : Continuous (f ∘ k) := d.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const))
    (fun u ↦ ⟨le_max_left _ _,max_le l.le (min_le_right _ _)⟩)
  have s (u) (hu : u ∈ Ioo c a) : 0 < (f ∘ k) u →
      ∃ b, HasDerivAt (f ∘ k) b u ∧ b ≤ 0 := by
    have m : f ∘ k =ᶠ[𝓝 u] f := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv using congrArg f (e v (Ioo_subset_Icc_self hv))
    intro v
    obtain ⟨b,w,r⟩ := h u hu (m.eq_of_nhds ▸ v)
    exact ⟨b,w.congr_of_eventuallyEq m,r⟩
  have b : (f ∘ k) a = f a := congrArg f (e a (right_mem_Icc.mpr l.le))
  have z := high_decline f1 (b.trans_gt p) s x
  rwa [b,comp_apply,e t x] at z

public lemma growth {f : ℝ → ℝ} (l : c < a) (d : ContinuousOn f (Icc c a))
    (p : 0 < f a) (h : ∀ u ∈ Ioo c a, 0 < f u → ∃ b, HasDerivAt f b u ∧ b ≤ K*f u)
    (x : t ∈ Icc c a) : f a ≤ Real.exp (K*(a-t))*f t := by
  let g := fun u ↦ Real.exp (K*(a-u))
  have b : g a = 1 := by simp [g]
  have h1 (u) : 0 < g u := Real.exp_pos _
  have h2 (u) : HasDerivAt g (-K * g u) u := by
    apply (((hasDerivAt_id' u).const_sub a).const_mul K).exp.congr_deriv
    simp [g,mul_comm]
  have o : ContinuousOn (g * f) (Icc c a) :=
    (continuous_iff_continuousAt.mpr fun u ↦ (h2 u).continuousAt).continuousOn.mul d
  have r : (g*f) a = f a := by simp [b]
  rw [← r]
  refine decline l o (r.trans_gt p) ?_ x
  intro u hu e
  obtain ⟨v,y,z⟩ := h u hu (pos_of_mul_pos_right e (h1 _).le)
  exact ⟨_,(h2 u).mul y,by linarith [mul_le_mul_of_nonneg_left z (h1 u).le]⟩

/-- Only positive parts of the two logarithmic derivatives matter. -/
@[expose] public def Cost (q : ℕ) (t K : ℝ) :=
  2*rate q (q-1) t ≤ K ∧
    (0 < 1-v q (q-1) t → transfer q (q-1) t ≤ K*(1-v q (q-1) t))

variable (w : Row c q)
include w

public lemma square_growth (m : ∀ u ∈ Ioo c w.record.root, Cost q u K)
    (b : t ∈ Ioc c w.record.root) :
    D q (q-1) t^2 ≤ Real.exp (K*(t-c))* D q (q-1) c^2 := by
  have p := w.pos
  have s (u) (hu : u ∈ Icc c t) := (along w (t := u) ⟨hu.1,hu.2.trans b.2⟩).exists.choose_spec
  refine growth (f := fun u ↦ D q (q-1) u^2) b.1 ?_
    (sq_pos_of_ne_zero (D_ne (s _ (right_mem_Icc.mpr b.1.le)) (by omega))) ?_
    (left_mem_Icc.mpr b.1.le)
  · exact fun u hu ↦ ((analytic_D (s u hu) (i:=q-1) (by omega)).pow 2).continuousAt.continuousWithinAt
  · intro u hu _
    have r := (m _ ⟨hu.1,hu.2.trans_le b.2⟩).1
    refine ⟨_,(D_slope (s _ (Ioo_subset_Icc_self hu)) (i:=q-1) (by omega)).fun_pow 2,?_⟩
    norm_num
    linarith [mul_le_mul_of_nonneg_right r (sq_nonneg (D q (q-1) u))]

public lemma slope_growth (m : ∀ u ∈ Ioo c w.record.root, Cost q u K)
    (b : t ∈ Icc c w.record.root) :
    deriv (height q) w.record.root ≤
      Real.exp (K*(w.record.root-t)) * slope q (q-1) t := by
  have p := w.pos
  rw [← endpoint w.record.hit]
  refine growth w.record.leg.lt ?_ ?_ ?_ b
  · intro u hu
    obtain ⟨_,h⟩ := (along w hu).exists
    exact (analytic_slope h (by omega)).continuousAt.continuousWithinAt
  · rw [endpoint w.record.hit,w.record.hit.slope.deriv]
    exact w.record.hit.positive
  · intro u hu l
    obtain ⟨_,h⟩ := (along w (Ioo_subset_Icc_self hu)).exists
    have v := (m _ hu).2 (pos_of_mul_pos_right l (sq_nonneg _))
    refine ⟨_,second h (by omega),?_⟩
    unfold slope
    linarith [mul_le_mul_of_nonneg_left v (sq_nonneg (D q (q-1) u))]

end Segment

end
end MandelbrotArea.Rigidity
