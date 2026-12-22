module

public import MandelbrotArea.SurgeryHybridPower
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
# Multiplier transfer at a specified iterate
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
/-- A fixed point for a specified iterate with a specified multiplier.
This condition does not require a least period. -/
@[expose] public def Carries (c : ℂ) (n : ℕ) (w : ℂ) :=
  ∃ x : ℂ, point c x n = x ∧ mulAt c x n = w

public lemma Carries.mem (y : Carries c n w) (u : ‖w‖ < 1) : c ∈ attracting := by
  obtain ⟨x,v,t⟩ := y
  exact mem_iUnion.mpr ⟨n,x,(state c x n).1.trans v,(congrArg norm t).trans_lt u⟩

public lemma Carries.positive (y : Carries c n w) (u : ‖w‖ < 1) : 0 < n := by
  obtain ⟨x,_,v⟩ := y
  cases n with
  | zero => rw [← v,show mulAt c x 0 = 1 from rfl,norm_one] at u; exact (lt_irrefl _ u).elim
  | succ n => exact Nat.succ_pos _

public theorem Carries.unique (y : Carries c n w) (u : ‖w‖ < 1)
    (b : Carries c n z) (l : ‖z‖ < 1) : w = z := by
  have p := y.positive u
  obtain ⟨x,v,r⟩ := y
  obtain ⟨a,t,e⟩ := b
  have j : Attracts c x n := ⟨p,v,_,(state _ _ _).2,(congrArg norm r).trans_lt u⟩
  have q : Attracts c a n := ⟨p,t,_,(state _ _ _).2,(congrArg norm e).trans_lt l⟩
  cases n with
  | zero => omega
  | succ n => exact r.symm.trans ((same_multiplier j q).trans e)

public lemma Carries.repeat (y : Carries c n w) (k : ℕ) : Carries c (n*k) (w^k) := by
  obtain ⟨x,v,r⟩ := y
  exact ⟨x,(show IsPeriodicPt (quad c) n x from v).mul_const k,by rw [weight_pow v,r]⟩

public lemma standard (U : ↑components) (v : w ∈ ball (0:ℂ) 1) :
    Carries (Dirichlet.g U w) (period U) w := by
  let a := inverseBranch (central U)
  have e : index (central U)+1 = period U := by
    rw [index,central_spec,Nat.sub_add_cancel (period_pos U)]
  obtain ⟨p,h⟩ := a.multiplier v
  rw [← e]
  exact ⟨a.p w,p.fix,h⟩
end Hybrid

end
end MandelbrotArea.Periods.Surgery
