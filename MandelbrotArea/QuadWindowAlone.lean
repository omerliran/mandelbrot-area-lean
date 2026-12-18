module

public import MandelbrotArea.QuadWindowSlope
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

/-!
# Separation from all shorter and equal-period centers
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {b' : ℕ → ℂ}
namespace Lift
variable {f g k : ℂ → ℂ} {S : Set ℂ}
open Punctures Prefix
variable {η α ρ : ℝ}
namespace Window
variable {H H' : ↑components}
public lemma unique (e : period H = n+1) (r : 0 < R)
    (h : Disk (model n) (central H).val R g univ)
    (m : x ∈ ball (central H).val (R/(2*jac H))) (l : i ≤ n)
    (q : critical i x = 0) : x = (central H).val ∧ i = n := by
  obtain ⟨z,y,rfl⟩ := covered e r h m
  have b : z = 0 := by
    by_contra d
    have o := regular_point (n:=n) (c:=g z) (by
      rw [relation,h.right z y]
      exact mul_ne_zero two_ne_zero d) l
    exact o q
  rw [b,h.origin] at q ⊢
  exact ⟨rfl,l.eq_or_lt.resolve_right (fun t ↦ (hit e).earlier _ t q)⟩

public lemma window (e : period H = n+1) (r : 0 < R)
    (h : Disk (model n) (central H).val R g univ) :
    Shape.Window H (R/(16*jac H)) := by
  rw [Shape.Window,e,Nat.add_sub_cancel,
    show 8*(R/(16*jac H)) = R/(2*jac H) by ring]
  have p := jac_pos H
  refine ⟨mem_ball_self (by positivity),?_,(hit e).hit,fun _ m y ↦ (unique e r h m le_rfl y).1⟩
  intro x m i k q
  exact k.ne (unique e r h m k.le q).2

public lemma separated (e : period H = n+1) (r : 0 < R)
    (h : Disk (model n) (central H).val R g univ)
    (b : period H' ≤ n+1) (u : H' ≠ H) :
    R ≤ 2*dist (central H').val (central H).val*jac H := by
  have t : R/(2*jac H) ≤ dist (central H').val (central H).val := by
    by_contra! m
    have v := (unique e r h (mem_ball.mpr m) (show period H'-1 ≤ n by omega)
      (central_hit H').hit).1
    apply u
    have y := congrArg componentOf (show central H' = central H from Subtype.ext v)
    rwa [central_spec,central_spec] at y
  rw [div_le_iff₀ (mul_pos two_pos (jac_pos H))] at t
  linarith only [t]

end Window

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
