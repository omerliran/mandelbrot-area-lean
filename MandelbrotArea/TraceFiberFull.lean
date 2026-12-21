module

public import MandelbrotArea.TraceFiberGate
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
# Packing at a full-depth stop on the support of the trace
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
namespace Fiber
open Loose Wide
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {P : ℕ → Set ℂ} {X Y : ℂ → ℝ≥0∞} {B : ℝ≥0∞}

public theorem free_gate : ∀ᶠ h : ℕ in atTop, ∀ {c z : ℂ}, Free c z →
    ‖c‖ ≤ 3 → (c,z) ∈ Gate h := by
  filter_upwards [prefix_loss,entry_loss,response_loss,suffix,eventually_gt_atTop 0]
    with h P A B D u
  intro c z s e
  by_cases G : Confined c z (2*depth h)
  · refine Or.inr (mem_iUnion.mpr ?_)
    have g := G.shorten (show depth h ≤ 2*depth h by omega)
    rcases Wide.stop u s e with v|⟨j,a,b,m,k,H,d⟩
    · exact ⟨none,⟨Wide.margin u v,P s e g le_rfl v,B s e g le_rfl v,Or.inl rfl⟩,
        Or.inr (D s e G v)⟩
    have v : Clear c z m ((scale h)^120) := fun i l ↦
      (pow_le_pow_of_le_one (scale_pos h).le (scale_le h) b.le).trans (H _ l)
    have t := d.le.trans (pow_le_pow_of_le_one (scale_pos h).le (scale_le h)
      (Nat.le_succ j))
    exact ⟨some (⟨m,k⟩,⟨j,by omega⟩),⟨Wide.margin u v,A s e g k.le a H t,B s e g k.le v,
      Or.inr d⟩,Or.inl (by simp)⟩
  exact Or.inl G

open Weak

public theorem full : ∀ᶠ h : ℕ in atTop, ∀ {μ : Space}, Limit μ →
    ∀ᵐ p ∂(μ : Measure (ℂ × ℂ)), ‖p.1‖ ≤ 3 → p ∈ Gate h := by
  filter_upwards [free_gate] with h G
  intro μ H
  filter_upwards [Loose.free_ae H] with p s e
  by_cases a : Confined p.1 p.2 (2*depth h)
  · apply G _ e
    apply s
    refine mem_interior_iff_mem_nhds.mpr ?_
    have K : ball (0:ℂ) 4 ×ˢ ball (0:ℂ) 4 ⊆ box :=
      prod_mono ball_subset_closedBall ball_subset_closedBall
    exact mem_of_superset ((isOpen_ball.prod isOpen_ball).mem_nhds
      (show p ∈ ball (0:ℂ) 4 ×ˢ ball (0:ℂ) 4 from
        ⟨mem_ball_zero_iff.mpr (by linarith),mem_ball_zero_iff.mpr
          (by linarith only [start a])⟩)) K
  exact Or.inl a


/-- A polynomial times 2^(384h), before squaring. -/
@[expose] public def price (h : ℕ) :=
  cost (depth h) (loss h 256) ((scale h)^128)

public lemma price_pos (h : ℕ) : 0 < price h :=
  cost_pos _ (loss_pos ..) (pow_pos (scale_pos _) _)

public theorem survivor (H : ∀ x ∈ S, ‖x‖ ≤ 3 ∧ (c,x) ∈ Pass h none) :
    Bound ((quad c)^[depth h]) S (fee c (depth h)) (ENNReal.ofReal (16*price h^2)) := by
  apply bound (loss_pos ..) (pow_pos (scale_pos h) 128)
    (pow_le_one₀ (scale_pos h).le (scale_le h))
  intro z l
  obtain ⟨k,a,b⟩ := H z l
  refine ⟨k,fun i v ↦ (a.1 ⟨i,v⟩).le,?_⟩
  intro i v
  exact ((b.resolve_left (not_not.mpr rfl)) ⟨i,Nat.lt_succ_of_le v⟩).le
end Fiber
end Tube

end
end MandelbrotArea.Periods.Backward
