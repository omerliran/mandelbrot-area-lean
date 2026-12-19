module

public import MandelbrotArea.QuadTaylorConverge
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
# Passing the sampled loss to the limit at both ends of a return
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {f g h : ℂ → ℂ} {b' : ℕ → ℂ}
namespace Flight
open Punctures
variable {d₀ : ℝ} {p : ℕ} {ϕ ψ : ℂ → ℝ}
namespace Jet
variable {b₁ b₂ : Fin (N+1) → ℂ} {q₁ q₂ : ℝ} {α β : ℂ}
namespace Packet
variable {P : ℕ → Packet K X B N} {s θ : ℂ} {zs ys ws : ℕ → ℂ}
public structure Spot (p : Packet K X B N) (z y w : ℂ) (D δ : ℝ) : Prop where
  image : ‖y-(1+p.S*z^2)‖ ≤ D/p.R*‖p.S‖*‖z‖^2
  slope : ‖w-2*(p.S*z)‖ ≤ 2*(D/p.R)*‖p.S*z‖
  cost : deficit (p.Q z) (w^2*p.Q y) < δ

namespace Limit
variable (limP : Limit P s a v b₁)
include limP

public theorem transfer (h : Tendsto zs atTop (𝓝 z)) (i : 1 < ‖z‖) (j : 1 < ‖1+s*z^2‖)
    (u : ∀ᶠ m in atTop, Spot (P m) (zs m) (ys m) (ws m) D δ) :
    deficit (series a v b₁ z) (send s (series a v b₁) z) ≤ δ := by
  have t := tendsto_const_nhds.div_atTop (a:=D) limP.height
  have e := (t.mul limP.quad.norm).mul (h.norm.pow 2)
  rw [zero_mul,zero_mul] at e
  have f := (t.const_mul 2).mul (limP.quad.mul h).norm
  rw [mul_zero,zero_mul] at f
  have y := squeeze ((limP.quad.mul (h.pow 2)).const_add 1) e
    (u.mono fun _ l ↦ l.image)
  have w := squeeze ((limP.quad.mul h).const_mul 2) f (u.mono fun _ l ↦ l.slope)
  have b := limP.evaluate h i
  have c := (w.pow 2).mul (limP.evaluate y j)
  exact le_of_tendsto ((b.norm.add (c.sub b).norm).sub c.norm)
    (u.mono fun _ l ↦ l.cost.le)

public lemma find (g : 0 < r) (x₀ : r ≤ ‖x‖) (d : 4*X < r^2*π*δ) :
    ∃ (zs ys ws : ℕ → ℂ) (D : ℝ), ∀ᶠ m in atTop, zs m ∈ ball x r ∧
      Spot (P m) (zs m) (ys m) (ws m) D δ := by
  let D := 3*(K*(‖x‖+r)^2)
  obtain ⟨n,t⟩ := eventually_atTop.mp (limP.height.eventually_gt_atTop (K*(‖x‖+r)^2))
  have e (m) (u : n ≤ m) : ∃ z y w : ℂ, z ∈ ball x r ∧ Spot (P m) z y w D δ := by
    have l := (P m).height
    obtain ⟨z,k,y,w,b,f,p⟩ := Flight.sample (P m).budget (P m).scale (P m).time
      (P m).param l (P m).depth (t m u)
      (ε:=D/(P m).R) (by rw [div_mul_cancel₀ _ (one_pos.trans_le l).ne']) g x₀ d
    exact ⟨z,y,w,k,b,f,p⟩
  choose! zs ys ws f using e
  exact ⟨zs,ys,ws,D,(eventually_ge_atTop n).mono f⟩

end Limit

end Packet

end Jet

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
