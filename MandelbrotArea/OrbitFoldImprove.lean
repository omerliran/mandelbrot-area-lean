module

public import MandelbrotArea.OrbitFoldForced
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
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set

import all MandelbrotArea.Rate

/-!
# An improvement in the growth exponent from separation on tails
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace OrbitFold
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Finset (range)
variable {a b v u t r : ℝ} {N M₀ H₀ : ℕ} {f₀ : ℕ → ℝ}

/-- For any fixed lag one can discard a finite prefix, of arbitrary
length depending on the lag. Both δ and k are common to all lags. -/
@[expose] public def Tail (c : ℂ) (k : ℕ) (δ : ℝ) :=
  ∀ l : ℕ, 0 < l → ∀ᶠ i : ℕ in atTop, δ*‖critical i c‖^k ≤
    ‖critical i c+critical (i+l) c‖

public lemma Separated.tail (t : Separated c k δ) : Tail c k δ :=
  fun _ h ↦ Eventually.of_forall fun i ↦ t i _ (Nat.lt_add_of_pos_right h)

public lemma Tail.uniform (t : Tail c k δ) (p : ℕ) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ l : ℕ, 0 < l → l ≤ p →
      δ*‖critical i c‖^k ≤ ‖critical i c+critical (i+l) c‖ := by
  induction p with
  | zero => exact ⟨0,fun _ _ _ h u ↦ False.elim (not_le_of_gt h u)⟩
  | succ p ih =>
    obtain ⟨N,g⟩ := ih
    obtain ⟨M,f⟩ := eventually_atTop.1 (t (p+1) p.succ_pos)
    refine ⟨max N M,fun i b l u e ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le e with a|a
    · exact g i (le_trans (le_max_left _ _) b) l u (Nat.le_of_lt_succ a)
    exact a.symm ▸ f i (le_trans (le_max_right _ _) b)

public lemma improve (s : InfiniteReturns c) (d : 0 < δ) (z : Tail c k δ)
    (h : 1 < u) (w : 1 < v) (j : v*u^(k+1) ≤ a) (t : Ceiling c (a*u)) :
    Ceiling c (a*v) := by
  obtain ⟨B,e,f⟩ := t
  have b := zero_lt_one.trans_le e
  have V := zero_lt_one.trans w
  have T := sub_pos.mpr w
  let R := (v-1)*δ*(1/(2*B))^(k+1)/v
  have ctl : Control c k δ B a u v R :=
    ⟨s,d,e,f,h,w,j,by unfold R;positivity,(le_div_iff₀' V).mp le_rfl⟩
  by_contra E
  obtain ⟨p,_,W⟩ := ctl.forced E
  obtain ⟨N,D⟩ := z.uniform p
  obtain ⟨i,j,l,_,q,lp,lq,_,_,_,_,O⟩ := W N
  exact not_le_of_gt O (D (i+j) (by omega) l lp lq)
end OrbitFold
end
end MandelbrotArea.Periods
