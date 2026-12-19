module

public import MandelbrotArea.QuadTaylorForbidden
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
# Normalized finite Taylor data and extraction of their limit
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
public structure Packet (K X B : ℝ) (N : ℕ) where
  c : ℂ
  n : ℕ
  R : ℝ
  F : ℂ → ℂ
  a : ℂ
  v : ℂ
  b : Fin (N+1) → ℂ
  param : ‖c‖ ≤ 2
  time : 0 < n
  scale : Scale c n ‖critical n c‖ K
  depth : Contacts.Deep c n (1000*R)
  height : 1 ≤ R
  budget : Budget c 0 F X
  first : ‖a‖ ≤ B
  second : ‖v‖ ≤ B
  unit : ‖b‖ = 1
  error : ∀ z ∈ zone 1 R, ‖critical n c^2*F (critical n c*z) - series a v b z‖ ≤
    B/R*‖z‖^(N+1)

namespace Packet
variable {P : ℕ → Packet K X B N} {s : ℂ}

@[expose] public def S (p : Packet K X B N) := model p.n p.c

@[expose] public def Q (p : Packet K X B N) (z : ℂ) :=
  critical p.n p.c^2 * p.F (critical p.n p.c*z)

public structure Limit (P : ℕ → Packet K X B N) (s a v : ℂ) (b : Fin (N+1) → ℂ) : Prop where
  height : Tendsto (fun m ↦ (P m).R) atTop atTop
  quad : Tendsto (fun m ↦ (P m).S) atTop (𝓝 s)
  first : Tendsto (fun m ↦ (P m).a) atTop (𝓝 a)
  second : Tendsto (fun m ↦ (P m).v) atTop (𝓝 v)
  coeff : Tendsto (fun m ↦ (P m).b) atTop (𝓝 b)

public theorem extract (h : Tendsto (fun m ↦ (P m).R) atTop atTop) :
    ∃ (P' : ℕ → Packet K X B N) (s a v : ℂ) (b : Fin (N+1) → ℂ),
      Limit P' s a v b ∧ s ≠ 0 ∧ b ≠ 0 := by
  let x := fun i ↦ ((P i).S,(P i).a,(P i).v,(P i).b)
  have d := (isCompact_closedBall (0:ℂ) K).prod ((isCompact_closedBall (0:ℂ) B).prod
    ((isCompact_closedBall (0:ℂ) B).prod (isCompact_sphere (0:Fin (N+1) → ℂ) 1)))
  obtain ⟨⟨s,a,v,b⟩,_,φ,o,e⟩ := d.tendsto_subseq (x:=x) (fun i ↦
    ⟨mem_closedBall_zero_iff.mpr (P i).scale.upper,mem_closedBall_zero_iff.mpr (P i).first,
      mem_closedBall_zero_iff.mpr (P i).second,mem_sphere_zero_iff_norm.mpr (P i).unit⟩)
  have t : Limit (P ∘ φ) s a v b := ⟨h.comp o.tendsto_atTop,e.fst_nhds,e.snd_nhds.fst_nhds,
    e.snd_nhds.snd_nhds.fst_nhds,e.snd_nhds.snd_nhds.snd_nhds⟩
  refine ⟨_,_,_,_,_,t,?_,?_⟩
  · have j : 1 ≤ K*‖s‖ := ge_of_tendsto (t.quad.norm.const_mul K)
      (Eventually.of_forall fun i ↦ (P (φ i)).scale.lower)
    intro y
    rw [y,norm_zero,mul_zero] at j
    norm_num at j
  have j : 1 ≤ ‖b‖ := ge_of_tendsto t.coeff.norm
    (Eventually.of_forall fun i ↦ (P (φ i)).unit.ge)
  intro y
  rw [y,norm_zero] at j
  norm_num at j

end Packet

end Jet

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
