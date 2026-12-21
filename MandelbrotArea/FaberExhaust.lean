module

public import MandelbrotArea.FaberBalance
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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Exhaustion by disks for the mixed energy
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w a b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
public lemma exhaust (q : ∀ n, ρ n < 1) (b : Tendsto ρ atTop (𝓝 1)) :
    (⋃ n, ball (0:ℂ) (ρ n)) = ball (0:ℂ) 1 := by
  apply Subset.antisymm (iUnion_subset fun n ↦ ball_subset_ball (q n).le)
  intro z e
  obtain ⟨n,t⟩ := (b.eventually (lt_mem_nhds (mem_ball_zero_iff.mp e))).exists
  exact mem_iUnion.mpr ⟨n,mem_ball_zero_iff.mpr t⟩

public lemma disk_integral (p : Monotone ρ) (q : ∀ n, ρ n < 1)
    (b : Tendsto ρ atTop (𝓝 1)) (h : IntegrableOn f (ball (0:ℂ) 1)) :
    Tendsto (fun n ↦ ∫ z in ball (0:ℂ) (ρ n), f z) atTop (𝓝 (∫ z in ball (0:ℂ) 1, f z)) := by
  rw [← exhaust q b] at h ⊢
  exact tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_ball)
    (fun _ _ e ↦ ball_subset_ball (p e)) h

public lemma main_limit (b : Tendsto ρ atTop (𝓝 1)) (d m : ℕ) :
    Tendsto (fun n ↦ mainTerm d m (ρ n)) atTop (𝓝 ((m:ℂ)*0^(d-m))) := by
  simpa [mainTerm] using! (tendsto_const_nhds (x := (m:ℂ)*0^(d-m))).div
    ((b.ofReal.pow 2).pow d) (by simp)

/-- The limit is obtained from an absolutely integrable exterior term, even
before establishing any energy bound on the holomorphic remainders. -/
public theorem Row.pair_limit (H : Row P d u) (K : Row Q m v) (l : m ≤ d)
    (p : Monotone ρ) (q : ∀ n, ρ n ∈ Ioo (1/2) 1) (b : Tendsto ρ atTop (𝓝 1)) :
    Tendsto (fun n ↦ pairing (ball (0:ℂ) (ρ n)) u v) atTop
      (𝓝 ((π:ℂ)*((m:ℂ)*0^(d-m)) - pairing MandelbrotArea.M P Q)) := by
  obtain ⟨F,E⟩ := transport H.entire K.entire
  have T := disk_integral p (fun n ↦ (q n).2) b F
  rw [E] at T
  have L := (T.add (tendsto_const_nhds (x:=2*π) |>.smul (main_limit b d m))).div_const (2:ℂ)
  rw [show (-(2*pairing MandelbrotArea.M P Q) + (2*π) • ((m:ℂ)*0^(d-m)))/2 =
    (π:ℂ)*((m:ℂ)*0^(d-m)) - pairing MandelbrotArea.M P Q by
      rw [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]; ring] at L
  apply L.congr'
  filter_upwards with n
  rw [← H.balance K l (q n).1.le (q n).2]
  ring
end
end MandelbrotArea.Faber
