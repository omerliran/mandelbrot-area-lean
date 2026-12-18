module

public import MandelbrotArea.QuadTrackTurn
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
# A patch of one component of the prescribed period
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
@[expose] public def factorCap : ℝ := 4096*512^16

public lemma choose_radius (a : 1 ≤ A) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ factorCap*(4*(1-ρ)*A) < 1 := by
  have f : 0 < factorCap := by unfold factorCap; positivity
  have u := one_pos.trans_le a
  obtain ⟨d,t,v⟩ := exists_between (show 0 < min 1 (1/(4*factorCap*A)) by positivity)
  obtain ⟨b,h⟩ := lt_min_iff.mp v
  refine ⟨1-d,by linarith only [b],by linarith only [t],?_⟩
  rw [lt_div_iff₀ (by positivity)] at h
  linarith only [h]

public lemma along (h : Branch c n ρ g) (p : ‖dyn c (n+1)‖ ≤ A)
    (k : factorCap*(4*(1-ρ)*A) < 1) (v : w ∈ ball (0:ℂ) ρ)
    (e : ‖1+w‖ ≤ 4*(1-ρ)) : LocalCubic.Laps.Small (g w) n 1 := by
  have f : dyn (g w) (n+1) = (1+w)*dyn c (n+1) := by
    have a := h.equation w v
    rw [model,model] at a
    rw [dyn_succ,dyn_succ]
    linear_combination 2*a
  unfold LocalCubic.Laps.Small
  rw [Nat.cast_one,one_pow,mul_one,Nat.mul_one,f,norm_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul e p (norm_nonneg _) ((norm_nonneg _).trans e)) (by positivity)) k

public theorem patch (s : c ∉ attracting) (h : Branch c n ρ g) (t : 0 < ρ) (v : ρ < 1)
    (p : ‖dyn c (n+1)‖ ≤ A) (k : factorCap*(4*(1-ρ)*A) < 1) :
    ∃ (f : ℂ → ℂ) (a : ℂ) (H : ↑components), AnalyticOnNhd ℂ f disk ∧ InjOn f disk ∧
      ‖a‖ = ρ ∧ f a = c ∧ period H = n+1 ∧
      ∀ z ∈ ball (0:ℂ) (1/2), dist (f z) (central H).val * jac H ≤ 2 := by
  obtain ⟨an,inj,m⟩ := normalize h t
  let a := -(ρ:ℂ)
  have b : ‖a‖ = ρ := by unfold a; rw [norm_neg,Complex.norm_real,
    Real.norm_of_nonneg t.le]
  have l := b.trans_lt v
  let f := (fun z ↦ g ((ρ:ℂ)*z)) ∘ mobius a
  obtain ⟨r,u⟩ := turn an inj (mem_ball_zero_iff.mpr l)
  have y : f a = c := by simp only [f,comp_apply,mobius_self,mul_zero,h.origin]
  have z₀ : (0:ℂ) ∈ ball (0:ℂ) (1/2) := mem_ball_self (by norm_num)
  have i : IsPreconnected (f '' ball 0 (1/2)) :=
    (convex_ball _ _).isPreconnected.image f (r.continuousOn.mono half_disk)
  have j (x) (pₓ : x ∈ f '' ball 0 (1/2)) :
      ∃ H : ↑components, x ∈ H.val ∧ period H = n+1 ∧ dist x (central H).val * jac H ≤ 2 := by
    obtain ⟨z,e,rfl⟩ := pₓ
    have d := m (mapsTo_mobius l (half_disk e))
    exact component s (h.deep _ d) (along (w:=(ρ:ℂ)*mobius a z) (g:=g) h p k d (target t v (mem_ball_zero_iff.mp e)))
      (h.regular _ d n le_rfl)
  obtain ⟨H,o,G⟩ := common i ⟨f 0,0,z₀,rfl⟩ j
  exact ⟨f,a,H,r,u,b,y,o,fun z w ↦ G _ ⟨z,w,rfl⟩⟩

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
