module

public import MandelbrotArea.SurgeryHybridBasin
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

import Ray.Misc.Complex

/-!
# Exact transfer of multipliers by conjugacy on the filled interior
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
/-- A dynamical conjugacy, conformal on the filled interior. The
preimage of the filled Julia set is the only required locus. -/
@[expose] public def ConformalOnFilled (c : ℂ) (n : ℕ) (w : ℂ) (h : ℂ ≃ₜ ℂ) :=
  DifferentiableOn ℂ h (interior (h ⁻¹' Julia.body w)) ∧
    ∀ z, h z ∈ Julia.body w → h ((quad c)^[n] z) = quad w (h z)

public lemma ConformalOnFilled.iter (d : ConformalOnFilled c n w h)
    (b : h z ∈ Julia.body w) (k : ℕ) :
    h ((quad c)^[n*k] z) = (quad w)^[k] (h z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have j : h ((quad c)^[n*k] z) ∈ Julia.body w := by
      rw [ih]
      exact Tip.bounded.advance b k
    rw [Nat.mul_succ,Nat.add_comm (n*k),iterate_add_apply,d.2 _ j,ih,iterate_succ_apply']

public theorem ConformalOnFilled.carry (d : ConformalOnFilled c n w h)
    (a : Carries w q u) (p : ‖u‖ < 1) : Carries c (n*q) u := by
  have j := a.positive p
  obtain ⟨x,y,v⟩ := a
  have b := basin (show Attracts w x q from
    ⟨j,y,_,(state w x q).2,(congrArg norm v).trans_lt p⟩)
  let z := h.symm x
  have e : h z = x := h.apply_symm_apply x
  have r : z ∈ interior (h ⁻¹' Julia.body w) := by rw [← h.preimage_interior,mem_preimage,e]; exact b
  have s : (quad c)^[n*q] z = z := by
    apply h.injective
    rw [d.iter (show z ∈ h ⁻¹' Julia.body w from interior_subset r),e]
    exact y
  have l : AnalyticAt ℂ (⇑h) z := d.1.analyticOnNhd isOpen_interior z r
  have t := h.injective.injOn.deriv_ne_zero isOpen_interior r l
  have k : (⇑h) ∘ (quad c)^[n*q] =ᶠ[𝓝 z] (quad w)^[q] ∘ (⇑h) := by
    filter_upwards [isOpen_interior.eventually_mem r] with a i
    exact d.iter (show a ∈ h ⁻¹' Julia.body w from interior_subset i) q
  have m : HasDerivAt (⇑h) (deriv (⇑h) z) ((quad c)^[n*q] z) := by
    rw [s]; exact l.differentiableAt.hasDerivAt
  have o : HasDerivAt ((quad w)^[q]) u (h z) := by
    rw [e,← v]; exact (state _ _ _).2
  have g := (m.comp z (state c z (n*q)).2).unique
    ((o.comp z l.differentiableAt.hasDerivAt).congr_of_eventuallyEq k)
  exact ⟨z,s,mul_left_cancel₀ t (g.trans (mul_comm _ _))⟩
end Hybrid

end
end MandelbrotArea.Periods.Surgery
