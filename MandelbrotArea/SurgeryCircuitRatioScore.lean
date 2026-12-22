module

public import MandelbrotArea.SurgeryCircuitRatioReturn
public import MandelbrotArea.OrbitContact
public import MandelbrotArea.CubicVacancy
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

/-!
# Uniform scores from repeated returns at nearby roots
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace CircuitRatio
open Real (circleAverage)
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
public lemma score_bound (H : ↑components) (p : 0 < ρ) (v : 0 < k)
    (u : dist c (central H).val ≤ B * ρ)
    (h : ρ^2*π*(k:ℝ)*(Real.log (ρ*jac H)-1/2) ≤ ρ^2*π*(k:ℝ)*K) :
    score c H ≤ (B * Real.exp (K + 1/2))^2 := by
  have j := jac_pos H
  have l := le_of_mul_le_mul_left h (by positivity)
  have s := (Real.log_le_iff_le_exp (mul_pos p j)).mp (sub_le_iff_le_add.mp l)
  have b : 0 ≤ B := nonneg_of_mul_nonneg_left (dist_nonneg.trans u) p
  apply pow_le_pow_left₀ (mul_nonneg dist_nonneg j.le)
  exact (mul_le_mul_of_nonneg_right u j.le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left s b)

/-- A root of the first return polynomial, with no exact-period requirement.
The budget may grow in proportion to the number of circuits. -/
public theorem root_score (e : c ∉ centers) (h : critical n a = 0)
    (w : q+1 = (n+1)*m) (p : 0 < ρ) (y : dist c a + ρ ≤ R) (u : dist c a ≤ B * ρ)
    (l : 0 ≤ K) (d : (∫ z in ball c R, cost c n q z) ≤ ρ^2*π*(m:ℝ)*K) :
    ∃ H : ↑components, (central H).val = a ∧ score c H ≤ (B * Real.exp (K+1/2))^2 := by
  obtain ⟨H,rfl,v⟩ := LocalSize.hit h
  obtain ⟨j,r⟩ := v
  have f : q+1 = period H * (j*m) := by rw [w,← mul_assoc,← r]
  have b : 0 < j * m := Nat.pos_of_mul_pos_left (a:=period H) (by rw [← f]; exact Nat.succ_pos _)
  refine ⟨H,rfl,score_bound H p b u
    ((orbit_price H ⟨j,r⟩ f (fun z ↦ e ⟨n,z⟩) p y).trans (d.trans ?_))⟩
  have t : m ≤ j*m := Nat.le_mul_of_pos_left m (Nat.pos_of_mul_pos_right b)
  gcongr
end CircuitRatio

end
end MandelbrotArea.Periods.Surgery
