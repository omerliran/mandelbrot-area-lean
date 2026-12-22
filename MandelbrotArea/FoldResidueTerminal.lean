module

public import MandelbrotArea.FoldResidueFocus
import Mathlib.Tactic.TFAE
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
# The last common period for a fixed lag of near-opposite returns
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace FoldResidue
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Finset (range)
variable {a b v u t r : ℝ} {N M₀ H₀ : ℕ} {f₀ : ℕ → ℝ}
open OrbitFold
variable {U V₀ U' V' : Set ℂ} {q' : ℕ}

@[expose] public def Peak (c : ℂ) (q : ℕ) (A : ℝ) :=
  ∀ i : ℕ, q ∣ i+1 → ‖critical i c‖ ≤ A

@[expose] public def Active (c : ℂ) (q l k : ℕ) (ε : ℝ) :=
  (∃ U V, Level c q U V) ∧ q ∣ l ∧ ∃ᶠ i in atTop, q ∣ i+1 ∧
    ‖critical i c+critical (i+l) c‖ < ε*‖critical i c‖^k

/-- For a fixed lag the possible periods of simultaneous central
returns are bounded. The maximum may depend on the lag. -/
public lemma terminal (s : InfiniteReturns c)
    (w : ∀ δ : ℝ, 0 < δ → ¬ Tail c k δ) (e : 0 < ε) (N : ℕ) :
    ∃ q l : ℕ, N ≤ q ∧ 0 < l ∧ Active c q l k ε ∧
      ∀ p > q, ¬Active c p l k ε := by
  obtain ⟨n,t,U,V,b⟩ := frequently_atTop.mp (infinite_iff.mp s) N
  obtain ⟨l,h,g,W⟩ := focus s b w e
  let Q (q : ℕ) := Active c q l k ε
  have B : Q n := ⟨⟨U,V,b⟩,g,W⟩
  have d := Nat.le_of_dvd h g
  refine ⟨Nat.findGreatest Q l,l,t.trans (Nat.le_findGreatest d B),h,
    Nat.findGreatest_spec d B,fun p v P ↦ ?_⟩
  exact v.not_ge (Nat.le_findGreatest (Nat.le_of_dvd h P.2.1) (show Q p from P))

public lemma Active.pass (g : Active c q l k ε) (a : 0 < ε)
    (r₀ : Peak c q A) (w : Level c p U V₀) (f : Fence c p r) (b : ε*A^k ≤ r) :
    Active c p l k ε := by
  have P : ∃ᶠ i in atTop, p ∣ l ∧ p ∣ i+1 ∧
      ‖critical i c+critical (i+l) c‖ < ε*‖critical i c‖^k := by
    refine g.2.2.mono ?_
    rintro i ⟨t,d⟩
    have L := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (norm_nonneg _) (r₀ i t) k) a.le
    obtain ⟨j,m⟩ := f _ _ (d.trans_le (L.trans b))
    rw [show i+l+1=i+1+l by omega,Nat.dvd_add_right j] at m
    exact ⟨m,j,d⟩
  exact ⟨⟨U,V₀,w⟩,P.exists.choose_spec.1,P.mono fun _ b ↦ b.2⟩
end FoldResidue
end
end MandelbrotArea.Periods
