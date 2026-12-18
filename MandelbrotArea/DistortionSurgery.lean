module

public import MandelbrotArea.DistortionCoverage
public import MandelbrotArea.SurgeryTransfer
public import MandelbrotArea.Synthesis
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# The precise parameter realization needed from dynamical packing
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

open Renorm Renorm.Contraction Renorm.Contraction.Carve
open Surgery

variable {τ C δ : ℝ}

/-- An implicit realization of the recorded charges, only at small scales.
The constants and the choice of threshold may depend on the parameter. -/
@[expose] public def Realizes (c : ℂ) (τ C : ℝ) : Prop :=
  ∃ L r B A δ : ℝ, limit C ≤ L ∧ 0 < r ∧ r ≤ 1 ∧ 0 ≤ B ∧ 0 ≤ A ∧ 0 < δ ∧
    ∀ R, 0 < R → R ≤ δ → ∀ p : Run c R τ L, ∃ V : ↑components,
      p.i ≤ period V ∧ p.realized V r B A

public theorem of_realizes (b : Available τ C) (w : InfiniteReturns c)
    (q : Realizes c τ C) : Ample c := by
  obtain ⟨L,r,B,A,δ,l,p,u,e,d,v,t⟩ := q
  exact uniform p u (b.charts w l e d v t)

/-- If coverage fails, no choices of the five constants give deformations
on all the small scales with the stated costs. -/
public theorem obstruction (b : Available τ C) (w : InfiniteReturns c) (h : ¬ Ample c)
    (l : limit C ≤ L) (hr : 0 < r) (hr' : r ≤ 1)
    (e : 0 ≤ B) (d : 0 ≤ A) (v : 0 < δ) (m : ℕ) :
    ∃ R, 0 < R ∧ R ≤ δ ∧ ∃ p : Run c R τ L,
      m ≤ p.i ∧ (∀ j ∈ p.cuts.indices, m ≤ j) ∧ p.cuts.cost c R τ ≤ 512*(C+1048576) ∧
      ∀ V : ↑components, p.i ≤ period V → ¬ p.realized V r B A := by
  have f : Set.Finite {V : ↑components | Chart c V r (16*π*B + A*(512*(C+1048576)))} :=
    not_infinite.mp (fun t ↦ h (uniform hr hr' t))
  obtain ⟨k,q⟩ := (f.eventually_all (p := fun V n ↦ period V < n)).mpr
    (fun V _ ↦ eventually_gt_atTop (period V)) |>.exists
  obtain ⟨R,a,s,p,i,j,y⟩ := b.2.2 c w L l δ v (max m k)
  refine ⟨R,a,s,p,(le_max_left ..).trans i,fun n t ↦ (le_max_left ..).trans (j n t),y,
    fun V lt z ↦ ?_⟩
  exact (q V (Run.chart z b.2.1 e d)).not_ge ((le_max_right ..).trans (i.trans lt))

/-- This is a conditional reduction. Neither nullity outside InfiniteReturns
nor the realization hypothesis is used in the analytic comparison. -/
public theorem gap (reduce : volume (exceptional \ {z | InfiniteReturns z}) = 0)
    (realize : ∀ τ C, Available τ C → ∀ᵐ z ∂volume, InfiniteReturns z → Realizes z τ C) :
    Tendsto gridGap atTop (𝓝 0) := by
  obtain ⟨τ,C,b⟩ := available
  apply gap_from_centers _ reduce
  filter_upwards [realize τ C b] with z e w
  exact of_realizes b w (e w)

end
end MandelbrotArea.Periods.Distortion
