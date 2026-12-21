module

public import MandelbrotArea.TraceWideOpen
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

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Open conditions hold uniformly on all untrapped orbits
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
namespace Wide
open Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

public lemma Single.unique (s : Single c z h) (l : i < depth h) (m : j < depth h)
    (a : ‖(quad c)^[i] z‖ ≤ (scale h)^4096)
    (b : ‖(quad c)^[j] z‖ ≤ (scale h)^4096) : i = j :=
  congrArg Fin.val ((s ⟨i,l⟩ ⟨j,m⟩).resolve_right
    (fun r ↦ r.elim (not_lt.mpr a) (not_lt.mpr b)))

public lemma single (u : 0 < h) (s : Free c z) (e : ‖c‖ ≤ 3) :
    Single c z h := by
  intro i j
  by_cases a : (scale h)^4096 < ‖(quad c)^[i.val] z‖
  · exact Or.inr (Or.inl a)
  by_cases b : (scale h)^4096 < ‖(quad c)^[j.val] z‖
  · exact Or.inr (Or.inr b)
  exact Or.inl (Fin.ext (unique_visit u s e i.isLt j.isLt (not_lt.mp a) (not_lt.mp b)))

public lemma margin (u : 0 < h) (v : Clear c z m ((scale h)^120)) :
    ∀ k : Fin m, (scale h)^128 < ‖(quad c)^[k.val] z‖ := by
  intro k
  apply lt_of_lt_of_le _ (v _ k.isLt)
  rw [scale,inv_pow,inv_pow]
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
    (pow_lt_pow_right₀ (one_lt_pow₀ (by norm_num) u.ne') (by decide))

/-- The scale cutoff is uniform in both variables. -/
public theorem free_good : ∀ᶠ h : ℕ in atTop, ∀ {c z : ℂ}, Free c z →
    ‖c‖ ≤ 3 → (c,z) ∈ Good h := by
  filter_upwards [prefix_loss,entry_loss,response_loss,eventually_gt_atTop 0] with h P A B u
  intro c z s e
  by_cases g : Confined c z (depth h)
  · refine Or.inr ⟨single u s e,?_⟩
    rcases stop u s e with v|⟨j,a,b,m,k,H,d⟩
    · exact ⟨none,margin u v,P s e g le_rfl v,B s e g le_rfl v,Or.inl rfl⟩
    have v : Clear c z m ((scale h)^120) := fun i l ↦
      (pow_le_pow_of_le_one (scale_pos h).le (scale_le h) b.le).trans (H _ l)
    have t := d.le.trans (pow_le_pow_of_le_one (scale_pos h).le (scale_le h)
      (Nat.le_succ j))
    exact ⟨some (⟨m,k⟩,⟨j,by omega⟩),margin u v,A s e g k.le a H t,B s e g k.le v,
      Or.inr d⟩
  exact Or.inl g
end Wide
end Tube

end
end MandelbrotArea.Periods.Backward
