module

public import MandelbrotArea.QuadTaylorSpot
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
# Every limit of the normalized packets must admit small-loss disks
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
public lemma both (e : s ≠ 0) (g : r+1+2/‖s‖ < ‖x‖) (w : z ∈ closedBall x r) :
    1 < ‖z‖ ∧ 1 < ‖1+s*z^2‖ := by
  have u := norm_pos_iff.mpr e
  have t : 1 + 2/‖s‖ < ‖z‖ := by
    rw [mem_closedBall,dist_comm,dist_eq_norm] at w
    linarith only [w,g,norm_sub_norm_le x z]
  have b : 1 < ‖z‖ := by linarith only [t,show 0 < 2/‖s‖ by positivity]
  have y := (div_lt_iff₀ u).mp (show 2/‖s‖ < ‖z‖ by linarith only [t])
  have h := norm_sub_norm_le (s*z^2) (-1)
  rw [norm_mul,norm_pow,norm_neg,norm_one,sub_neg_eq_add,add_comm] at h
  have v := mul_le_mul_of_nonneg_left (show ‖z‖ ≤ ‖z‖^2 by nlinarith only [b]) u.le
  exact ⟨b,by linarith only [h,y,v]⟩

public theorem Limit.traces (l : Limit P s a v b₁) (e : s ≠ 0) : Traces s (series a v b₁) := by
  intro δ h
  obtain ⟨r,g⟩ := exists_gt (max 1 (4*X/(π*δ)))
  have i := (max_lt_iff.mp g).1
  have j := (max_lt_iff.mp g).2
  have d : 4*X < r^2*π*δ := by
    rw [mul_assoc,← div_lt_iff₀ (by positivity : 0 < π*δ)]
    nlinarith only [i,j]
  have p := one_pos.trans i
  refine ⟨r,p,?_⟩
  intro θ o
  have k : Tendsto (fun m : ℕ ↦ ‖(m:ℂ)*θ‖) atTop atTop := by
    simp only [norm_mul,Complex.norm_natCast]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr o)
  filter_upwards [k.eventually_gt_atTop (r+1+2/‖s‖)] with m a₀
  have b : r ≤ ‖(m:ℂ)*θ‖ := by linarith only [a₀,show 0 ≤ 2/‖s‖ by positivity]
  obtain ⟨zs,ys,ws,D,f⟩ := l.find p b d
  obtain ⟨z,y,φ,u,t⟩ := (isCompact_closedBall ((m:ℂ)*θ) r).tendsto_subseq' (x:=zs)
    (f.mono fun _ w ↦ ball_subset_closedBall w.1).frequently
  have q := both e a₀ y
  refine ⟨z,y,(l.subseq u.tendsto_atTop).transfer
    (ys:=ys ∘ φ) (ws:=ws ∘ φ) (D:=D) t q.1 q.2 ?_⟩
  exact u.tendsto_atTop.eventually (f.mono fun _ w ↦ w.2)

public theorem bounded (K X B : ℝ) (N : ℕ) :
    ∃ D : ℝ, ∀ p : Packet K X B N, p.R < D := by
  by_contra! h
  choose P t using fun i : ℕ ↦ h i
  have d : Tendsto (fun m ↦ (P m).R) atTop atTop :=
    tendsto_atTop_mono t tendsto_natCast_atTop_atTop
  obtain ⟨_,s,a,v,_,l,o,b⟩ := extract d
  exact forbidden a v s o b (l.traces o)

end Packet

end Jet

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
