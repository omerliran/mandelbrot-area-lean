module

public import MandelbrotArea.TraceTubeArea
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Valence under composition and the area inequality for polynomials
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

open MeasureTheory
open scoped ENNReal Classical
variable {S U : Set ℂ} {P : ℕ → Set ℂ} {Y : ℂ → ℝ≥0∞}

open Polynomial

public lemma serial (a : Valence f S n) (b : Valence g univ m) :
    Valence (g ∘ f) S (n*m) := by
  intro w I H
  have L : (I.image f).card ≤ m := by
    apply b w
    intro v k
    obtain ⟨x,l,rfl⟩ := Finset.mem_image.mp k
    exact ⟨mem_univ _,(H x l).2⟩
  apply le_trans _ (Nat.mul_le_mul_left n L)
  apply Finset.card_le_mul_card_image
  intro y _
  apply a y
  intro x k
  obtain ⟨l,r⟩ := Finset.mem_filter.mp k
  exact ⟨(H x l).1,r⟩

public lemma polynomial (A : Polynomial ℂ) (d : A.natDegree ≤ n)
    (g : ∀ z, f z = A.eval z) (e : ∀ w, A ≠ C w) : Valence f S n := by
  intro w I H
  let P := A - C w
  have b : P ≠ 0 := sub_ne_zero.mpr (e w)
  have r : P.natDegree ≤ n :=
    (natDegree_sub_le ..).trans (max_le d (by simp))
  have l : I ⊆ P.roots.toFinset := by
    intro z h
    rw [Multiset.mem_toFinset,mem_roots b,IsRoot,show P = A - C w from rfl,eval_sub,
      eval_C,← g,(H z h).2,sub_self]
  exact (Finset.card_le_card l).trans (P.roots.toFinset_card_le.trans (P.card_roots'.trans r))

public lemma polynomial_area (A : Polynomial ℂ) (d : A.natDegree ≤ n)
    (g : ∀ z, f z = A.eval z) (a : ∀ z, AnalyticAt ℂ f z)
    (b : MeasurableSet S) (u : MeasurableSet U) (k : MapsTo f S U) :
    (∫⁻ z in S, jac (deriv f z)) ≤ (n:ℝ≥0∞) * volume U := by
  by_cases h : ∀ w, A ≠ C w
  · exact area a (polynomial A d g h) b u k
  push Not at h
  obtain ⟨w,rfl⟩ := h
  have B : f = fun _ ↦ w := funext fun z ↦ (g z).trans (eval_C ..)
  rw [B]
  simp [jac]

public theorem in_phase (c : ℂ) (m : ℕ) : Valence ((quad c)^[m]) univ (2^m) := by
  induction m with
  | zero =>
    intro w I H
    have v : I ⊆ {w} := fun x l ↦ Finset.mem_singleton.mpr (H x l).2
    exact (Finset.card_le_card v).trans (by simp)
  | succ m ih =>
    have a : Valence (quad c) univ 2 := by
      intro w I H
      rcases I.eq_empty_or_nonempty with e|⟨x,l⟩
      · simp [e]
      refine (Finset.card_le_card (show I ⊆ {x,-x} from ?_)).trans Finset.card_le_two
      intro y k
      have q := (H y k).2.trans (H x l).2.symm
      rw [quad,quad,add_left_inj] at q
      simpa using sq_eq_sq_iff_eq_or_eq_neg.mp q
    rw [iterate_succ',pow_succ]
    exact serial ih a
end Tube

end
end MandelbrotArea.Periods.Backward
