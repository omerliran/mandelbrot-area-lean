module

public import MandelbrotArea.SurgeryMeanReturnPromise
public import MandelbrotArea.SurgeryRadialNearby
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
# Coverage from first order observations at arbitrarily small scales
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace MeanReturn
open Real (circleAverage)
open CircuitJet
open JetCut
open scoped Classical
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- The same aperture must work as the radii tend to zero. -/
@[expose] public def Scales (c : ℂ) (P : ℂ → ℝ → ℕ → Prop) :=
  ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε →
    ∃ (x : ℂ) (R : ℝ) (n : ℕ), 0 < R ∧ R < ε ∧ dist c x ≤ B*R ∧ P x R n

public theorem Scales.mono {P Q : ℂ → ℝ → ℕ → Prop} (h : Scales c P)
    (b : ∀ x R n, 0 < R → P x R n → Q x R n) : Scales c Q := by
  obtain ⟨B,v,t⟩ := h
  refine ⟨B,v,fun ε p ↦ ?_⟩
  obtain ⟨x,R,n,s,l,u,a⟩ := t ε p
  exact ⟨x,R,n,s,l,u,b x R n s a⟩

public theorem scores (e : c ∉ centers)
    (h : Scales c (fun x R n ↦ Signal x R n ∧ Budget x R n K)) :
    ∃ C : ℝ, 0 < C ∧ {H : ↑components | score c H ≤ C}.Infinite := by
  obtain ⟨B,v,t⟩ := h
  let C := ((B+1)*Real.exp (K+1/2))^2
  refine ⟨C,by unfold C; positivity,?_⟩
  intro g
  have b : c ∉ (fun H : ↑components ↦ (central H).val) '' {H | score c H ≤ C} := by
    rintro ⟨H,_,rfl⟩
    exact e (central H).property
  obtain ⟨ε,w,l⟩ := Metric.mem_nhds_iff.mp
    ((g.image (fun H ↦ (central H).val)).isClosed.isOpen_compl.mem_nhds b)
  obtain ⟨x,R,n,p,u,d,a,k⟩ := t (ε/(B+1)) (by positivity)
  obtain ⟨H,j,y⟩ := a.find_component p d k
  apply l _ ⟨H,y,rfl⟩
  rw [lt_div_iff₀ (by positivity)] at u
  rw [mem_ball]
  linarith [dist_triangle_right (central H).val c x]

public theorem coverage (e : c ∉ centers)
    (h : Scales c (fun x R n ↦ Signal x R n ∧ Budget x R n K)) : Ample c := by
  obtain ⟨_,p,m⟩ := scores e h
  exact infinite_scores p m
end MeanReturn

end
end MandelbrotArea.Periods.Surgery
