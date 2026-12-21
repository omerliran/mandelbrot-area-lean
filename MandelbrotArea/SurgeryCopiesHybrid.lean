module

public import MandelbrotArea.SurgeryCopiesPointwise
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
# Extracting the marks directly from a straightening
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal ComplexConjugate

namespace MandelbrotArea.Periods.Surgery
noncomputable section

namespace Copies

variable {c x y z w v a u : ℂ} {n i j m : ℕ}
  {r R t b s τ L C P B K ε δ k : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h H : ℂ ≃ₜ ℂ} {V : ↑components}
  {D : PlaneMap}

open Complex (I)

open Renorm

/-- Conjugacy is requested only on the little filled set. -/
@[expose] public def Straightens (c : ℂ) (n : ℕ) (w : ℂ) : Prop :=
  ∃ (U V : Set ℂ) (φ : ℂ ≃ₜ ℂ),
    QuadraticLike ((quad c)^[n+1]) U V ∧ 0 ∈ filled ((quad c)^[n+1]) U ∧ φ 0 = 0 ∧
    ∀ z ∈ filled ((quad c)^[n+1]) U, φ ((quad c)^[n+1] z) = quad w (φ z)

public lemma Straightens.mem (h : Straightens c n w) : c ∈ M := by
  obtain ⟨U,V,_,a,b,_⟩ := h
  exact HasReturn.mem (n:=n) ⟨U,V,a,b⟩

public lemma Straightens.center (h : Straightens c n 0) : c ∈ centers := by
  obtain ⟨_,_,φ,_,v,a,d⟩ := h
  have e := d 0 v
  rw [zero_start,a,quad,zero_pow (by decide : 2 ≠ 0),zero_add] at e
  exact ⟨n,φ.injective (e.trans a.symm)⟩

public lemma mark (e : c ∈ H '' ball (0:ℂ) (5/2))
    (u : ∀ w ∈ ball (0:ℂ) (1/4), Straightens (H w) n w) : Mark c H :=
  ⟨(u 0 (mem_ball_self (by norm_num))).center,fun _ b ↦ (u _ b).mem,e⟩

public lemma Mark.near (s : Mark c H) (e : diam (H '' ball (0:ℂ) 3) < ε) :
    dist (H 0) c < ε := by
  have b := ((isCompact_closedBall (0:ℂ) 3).image H.continuous).isBounded.subset
    (image_mono ball_subset_closedBall)
  exact (dist_le_diam_of_mem b (mem_image_of_mem H (mem_ball_self (by norm_num)))
    (image_mono (ball_subset_ball (by norm_num)) s.2.2)).trans_lt e
end Copies
end
end MandelbrotArea.Periods.Surgery
