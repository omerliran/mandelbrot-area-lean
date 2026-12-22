module

public import MandelbrotArea.SurgeryCircuitRatioScore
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
# Coverage and the necessary divergence if it fails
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
/-- A local alternative for parameters failing the required area inequality. -/
public lemma score_escape (e : c ∉ centers) (h : ¬ Ample c) (p : 0 < L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ H : ↑components, dist c (central H).val < ε → L < score c H := by
  have f : {H : ↑components | score c H ≤ L}.Finite :=
    not_infinite.mp fun w ↦ h (infinite_scores p w)
  have b : c ∉ (fun H : ↑components ↦ (central H).val) '' {H | score c H ≤ L} := by
    rintro ⟨H,_,rfl⟩
    exact e (central H).property
  obtain ⟨ε,t,u⟩ := Metric.mem_nhds_iff.mp
    ((f.image (fun H ↦ (central H).val)).isClosed.isOpen_compl.mem_nhds b)
  exact ⟨ε,t,fun H v ↦ lt_of_not_ge fun y ↦
    u (mem_ball.mpr ((dist_comm ..).trans_lt v)) ⟨H,y,rfl⟩⟩

/-- Blowup of the logarithmic budget is necessary at every sufficiently
nearby center, uniformly over all positive multiples and observation radii. -/
public theorem blowup (e : c ∉ centers) (h : ¬ Ample c) (b : 0 < B) (l : 0 ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℂ, dist c a < ε → ∀ n q m : ℕ, critical n a = 0 →
      q+1 = (n+1)*m → ∀ ρ R : ℝ, 0 < ρ → dist c a + ρ ≤ R → dist c a ≤ B*ρ →
        ρ^2*π*(m:ℝ)*K < ∫ z in ball c R, cost c n q z := by
  obtain ⟨ε,t,u⟩ := score_escape e h (show 0 < (B * Real.exp (K+1/2))^2 by positivity)
  refine ⟨ε,t,fun a d n q m y w ρ R p j s ↦ lt_of_not_ge ?_⟩
  intro g
  obtain ⟨H,rfl,v⟩ := root_score e y w p j s l g
  exact (u H d).not_ge v

/-- Two returns measured in logarithmic disk mean suffice for coverage. -/
public theorem coverage (e : c ∉ centers) (b : 0 < B) (l : 0 ≤ K)
    (h : ∀ ε : ℝ, 0 < ε → ∃ a : ℂ, dist c a < ε ∧ ∃ n q m : ℕ, critical n a = 0 ∧
      q+1 = (n+1)*m ∧ ∃ ρ R : ℝ, 0 < ρ ∧ dist c a + ρ ≤ R ∧ dist c a ≤ B*ρ ∧
        (∫ z in ball c R, cost c n q z) ≤ ρ^2*π*(m:ℝ)*K) : Ample c := by
  by_contra y
  obtain ⟨ε,t,u⟩ := blowup e y b l
  obtain ⟨a,d,n,q,m,w,f,ρ,R,p,j,s,g⟩ := h ε t
  exact (u a d n q m w f ρ R p j s).not_ge g
end CircuitRatio

end
end MandelbrotArea.Periods.Surgery
