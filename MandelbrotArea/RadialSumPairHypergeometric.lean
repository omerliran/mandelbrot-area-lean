module

public import MandelbrotArea.RadialSumPairRatio
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The normalized moment sequences cannot be hypergeometric terms
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair

open Susceptibility
open Lauricella (K)

namespace Means

open Bornology

open Polynomial
namespace Edge
variable {v : ℕ → ℝ} {P Q : ℝ[X]} {A B C D : ℝ}

public lemma compare {f g : ℕ → ℝ} (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i)
    (p : ∀ x : ℝ, 1 ≤ x → (|P.coeff m| * x-C)*x^m ≤ x * |P.eval x|)
    (q : ∀ x : ℝ, 1 ≤ x → x * |Q.eval x| ≤ (|Q.coeff m| * x+D)*x^m)
    (e : ∀ᶠ i : ℕ in atTop, P.eval (i:ℝ) * f i = Q.eval (i:ℝ) * g i) :
    ∀ᶠ i : ℕ in atTop, (|P.coeff m| * i-C)*f i ≤ (|Q.coeff m| * i+D)*g i := by
  filter_upwards [e,eventually_ge_atTop 1] with i l r
  have u : 1 ≤ (i:ℝ) := by exact_mod_cast r
  have z : 0 < (i:ℝ) := by linarith
  have w := congrArg abs l
  rw [abs_mul,abs_mul,abs_of_pos (hf i),abs_of_pos (hg i)] at w
  apply le_of_mul_le_mul_right _ (pow_pos z m)
  have x := mul_le_mul_of_nonneg_right (p i u) (hf i).le
  have y := mul_le_mul_of_nonneg_right (q i u) (hg i).le
  rw [mul_assoc (i:ℝ),w,← mul_assoc (i:ℝ)] at x
  exact le_trans (le_of_eq (by ring)) ((x.trans y).trans_eq (by ring))

public theorem no_ratio (h : Edge v) (q : Q ≠ 0) :
    ¬ ∀ᶠ i : ℕ in atTop, P.eval (i:ℝ) * v i = Q.eval (i:ℝ) * v (i+1) := by
  intro e
  let M := max P.natDegree Q.natDegree
  have x : P.natDegree ≤ M := le_max_left _ _
  have y : Q.natDegree ≤ M := le_max_right _ _
  have t : |P.coeff M| + |Q.coeff M| ≠ 0 := by
    by_cases l : P.natDegree ≤ Q.natDegree
    · rw [show M = Q.natDegree from max_eq_right l,coeff_natDegree]
      exact (add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr (leadingCoeff_ne_zero.mpr q))).ne'
    have p : P ≠ 0 := by intro z; simp [z] at l
    rw [show M = P.natDegree from max_eq_left (le_of_not_ge l),coeff_natDegree]
    exact (add_pos_of_pos_of_nonneg (abs_pos.mpr (leadingCoeff_ne_zero.mpr p)) (abs_nonneg _)).ne'
  obtain ⟨C,c,p⟩ := bound x
  obtain ⟨D,_,s⟩ := bound y
  have l := compare h.pos (fun i ↦ h.pos (i+1)) (fun i u ↦ (p i u).1) (fun i u ↦ (s i u).2) e
  have u := compare (fun i ↦ h.pos (i+1)) h.pos (fun i v ↦ (s i v).1) (fun i v ↦ (p i v).2)
  exact h.forbids (abs_nonneg _) (abs_nonneg _) c t l (u (e.mono (fun i t ↦ t.symm)))

end Edge

public theorem no_hypergeometric {u : ℕ → ℝ} (h : Edge (fun j ↦ u j / exponent ^ j))
    {P Q : ℝ[X]} (q : Q ≠ 0) :
    ¬ ∀ᶠ i : ℕ in atTop, P.eval (i:ℝ) * u i = Q.eval (i:ℝ) * u (i+1) := by
  intro e
  apply h.no_ratio (P:=P) (Q:=C exponent * Q) (mul_ne_zero (C_ne_zero.mpr exponent_pos.ne') q)
  filter_upwards [e] with i d
  rw [eval_mul,eval_C,← mul_div_assoc,d,pow_succ']
  have a := exponent_pos
  field_simp

public theorem full_not_hypergeometric {P Q : ℝ[X]} (q : Q ≠ 0) :
    ¬ ∀ᶠ i : ℕ in atTop, P.eval (i:ℝ) * full i = Q.eval (i:ℝ) * full (i+1) :=
  no_hypergeometric full_edge q

public theorem diagonal_not_hypergeometric {P Q : ℝ[X]} (q : Q ≠ 0) :
    ¬ ∀ᶠ i : ℕ in atTop, P.eval (i:ℝ) * (diagonal i:ℝ) =
      Q.eval (i:ℝ) * (diagonal (i+1):ℝ) :=
  no_hypergeometric diagonal_edge q

end Means

end TracePair

end
end MandelbrotArea.Periods.RadialSum
