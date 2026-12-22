module

public import MandelbrotArea.SurgeryHybridMarked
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
# Recovering powers of the least-period multiplier from iterate data
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace Hybrid
open Real (circleAverage)
open NeutralCycle
open scoped ComplexConjugate
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- The multiplier coordinate on a component. -/
@[expose] public def coord (U : ↑components) := invFunOn (Dirichlet.g U) (ball 0 1)

public lemma coord_mem (b : x ∈ U.val) :
    coord U x ∈ ball (0:ℂ) 1 ∧ Dirichlet.g U (coord U x) = x := by
  rw [← Dirichlet.image] at b
  exact invFunOn_pos b

public lemma coord_an (U : ↑components) : AnalyticOnNhd ℂ (coord U) U.val := by
  intro x b
  rw [← Dirichlet.image] at b
  obtain ⟨w,h,rfl⟩ := b
  exact inverse_analytic isOpen_ball (inverseBranch _).injective h ((inverseBranch _).analytic _ h)

public lemma coord_value (b : x ∈ U.val) : Carries x (period U) (coord U x) := by
  obtain ⟨u,z⟩ := coord_mem b
  have y := standard U u
  rw [z] at y
  exact y

public lemma power_value (b : x ∈ U.val) (j : n = period U*k)
    (h : Carries x n w) (d : ‖w‖ < 1) : coord U x ^ k = w := by
  have p : 0 < k := Nat.pos_of_mul_pos_left (a:=period U) (by rw [← j]; exact h.positive d)
  rw [j] at h
  refine ((coord_value b).repeat k).unique ?_ h d
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp (coord_mem b).1) p.ne'

public lemma zero_mark (h : Carries c n 0) :
    ∃ H : ↑components, (central H).val = c ∧ period H ∣ n := by
  have v := h.positive (by simp)
  obtain ⟨x,e,j⟩ := h
  have k := Susceptibility.zero_cycle v ((Susceptibility.fixed_iff v).mpr e) j
  cases n with
  | zero => omega
  | succ n =>
    rw [zero_start] at k
    exact LocalSize.hit k
end Hybrid

end
end MandelbrotArea.Periods.Surgery
