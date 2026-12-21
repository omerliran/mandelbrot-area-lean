module

public import MandelbrotArea.TraceWideTimes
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
# Stopping inside a strict terminal cap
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

/-- Vacant half-open bands give strict terminal caps. The waiting
time is needed only when this orbit actually makes a small visit. -/
public theorem vacancy {T lo hi : ℕ} (p : 0 < t) (b : t ≤ 1)
    (u : ∀ i ≤ n, ‖(quad c)^[i] z‖ ≤ 2*t^lo → Quiet c n T (t^lo))
    (y : 0 < T) (d : n/T+1 < hi) :
    ∃ j : ℕ, lo ≤ j ∧ j < lo+hi ∧
      ∀ i ≤ n, ‖(quad c)^[i] z‖ < t^j → ‖(quad c)^[i] z‖ < t^(j+1) := by
  by_contra! q
  have G (j : ℕ) : ∃ i, j < hi →
      i ≤ n ∧ ‖(quad c)^[i] z‖ < t^(lo+j) ∧ t^(lo+j+1) ≤ ‖(quad c)^[i] z‖ := by
    by_cases l : j < hi
    · obtain ⟨i,h,a,k⟩ := q (lo+j) (by omega) (by omega)
      exact ⟨i,fun _ ↦ ⟨h,a,k⟩⟩
    exact ⟨0,fun g ↦ (l g).elim⟩
  choose I H using G
  have M : MapsTo (fun j ↦ I j/T) ↑(Finset.range hi) ↑(Finset.range (n/T+1)) := by
    intro j l
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (H j
      (Finset.mem_range.mp l)).1))
  obtain ⟨i,l,j,m,e,w⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [Finset.card_range,Finset.card_range]; exact d) M
  have U (j : ℕ) (a : j ∈ Finset.range hi) : ‖(quad c)^[I j] z‖ ≤ 2*t^lo :=
    ((H j (Finset.mem_range.mp a)).2.1.le.trans
      (pow_le_pow_of_le_one p.le b (by omega : lo ≤ lo+j))).trans
      (by linarith only [show 0 ≤ t^lo by positivity])
  obtain ⟨a,g,x⟩ := H i (Finset.mem_range.mp l)
  obtain ⟨f,k,v⟩ := H j (Finset.mem_range.mp m)
  have E := spacing (u _ a (U i l)) y a f (U i l) (U j m) w
  rw [E] at g x
  rcases lt_or_gt_of_ne e with o|o
  · exact x.not_gt (k.trans_le (pow_le_pow_of_le_one p.le b (by omega)))
  exact v.not_gt (g.trans_le (pow_le_pow_of_le_one p.le b (by omega)))

public theorem stop (u : 0 < h) (s : Free c z) (e : ‖c‖ ≤ 3) :
    Clear c z (depth h) ((scale h)^120) ∨
    ∃ j : ℕ, 64 ≤ j ∧ j < 120 ∧ ∃ m < depth h,
      Clear c z m ((scale h)^j) ∧ ‖(quad c)^[m] z‖ < (scale h)^(j+1) := by
  have p : 0 < 20*h := by omega
  have d := (Nat.div_lt_iff_lt_mul p).mpr (show depth h < 52*(20*h)
    by unfold depth; omega)
  obtain ⟨j,a,b,E⟩ := vacancy (lo:=64) (hi:=56) (t:=scale h) (c:=c) (z:=z)
    (n:=depth h) (scale_pos h) (scale_le h)
    (fun i _ w ↦ Loose.quiet s (pow_pos (scale_pos h) _) w e (small u le_rfl) _) p (by omega)
  by_cases y : ∃ i, i < depth h ∧ ‖(quad c)^[i] z‖ < (scale h)^j
  · obtain ⟨l,v⟩ := Nat.find_spec y
    refine Or.inr ⟨j,a,b,Nat.find y,l,?_,E _ l.le v⟩
    intro i w
    exact le_of_not_gt fun g ↦ Nat.find_min y w ⟨w.trans l,g⟩
  left
  intro i l
  exact (pow_le_pow_of_le_one (scale_pos h).le (scale_le h) b.le).trans
    (le_of_not_gt fun g ↦ y ⟨i,l,g⟩)
end Wide
end Tube

end
end MandelbrotArea.Periods.Backward
