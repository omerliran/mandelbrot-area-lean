module

public import MandelbrotArea.SurgeryHybridInverse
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
# A continuous section is the canonical parameterization of a full component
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
public lemma contain (a : ContinuousOn f (ball 0 1)) (v : f 0 ∈ V.val)
    (b : ∀ w ∈ ball (0:ℂ) 1, Carries (f w) n w) :
    MapsTo f (ball 0 1) V.val := by
  have q : IsPreconnected (f '' ball 0 1) :=
    (convex_ball (0:ℂ) 1).isPreconnected.image _ a
  have d : f '' ball 0 1 ⊆ attracting := by
    rintro _ ⟨w,u,rfl⟩
    exact (b w u).mem (mem_ball_zero_iff.mp u)
  have e : V.val = connectedComponentIn attracting (f 0) := by
    obtain ⟨z,_,t⟩ := V.property
    rw [← t] at v ⊢
    exact connectedComponentIn_eq v
  rw [e]
  exact mapsTo_iff_image_subset.mpr (q.subset_connectedComponentIn
    ⟨0,mem_ball_self one_pos,rfl⟩ d)

/-- A continuous parameterization by the multiplier at a possibly
nonminimal iterate is the full canonical chart and has the exact period. -/
public theorem rigidity (a : ContinuousOn f (ball 0 1))
    (b : ∀ w ∈ ball (0:ℂ) 1, Carries (f w) n w) :
    ∃ V : ↑components, period V = n ∧ (central V).val = f 0 ∧
      EqOn f (Dirichlet.g V) (ball 0 1) := by
  have q := b 0 (mem_ball_self one_pos)
  have p := q.positive (by simp)
  obtain ⟨V,e,k,l⟩ := zero_mark q
  have j : 0 < k := Nat.pos_of_mul_pos_left (a:=period V) (by rw [← l]; exact p)
  have t : f 0 ∈ V.val := e ▸ Dirichlet.center_in V
  have d := contain a t b
  have i : k = 1 := power_section j ((coord_an V).continuousOn.comp a d) (fun z hz ↦
    power_value (d hz) l (b z hz) (mem_ball_zero_iff.mp hz))
  rw [i,mul_one] at l
  refine ⟨V,l.symm,e,?_⟩
  intro z hz
  obtain ⟨x,m,g⟩ := b z hz
  exact inner_value V l.symm (d hz) m g hz
end Hybrid

end
end MandelbrotArea.Periods.Surgery
