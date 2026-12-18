module

public import MandelbrotArea.SurgeryYoungerNumber
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# An early precritical point controls all simultaneous centers of the marked period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Younger

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}


public theorem count (L : ℝ) (a : 0 < K) (o : 0 ≤ η) (j : η < 1) :
    ∃ q : ℕ, ∀ {c z R n m C D r} {I : Finset (↑components)},
      Window c R C n m → Punctures.Core c R r D L → 0 < r →
      Earlier c m z → dist z c ≤ K*dist (critical (n+1) c) c →
      (∃ x ∈ closedBall c r, critical n x = 0) →
      (∀ G ∈ I, period G = n+1) →
      (∀ G ∈ I, dist c (central G).val ≤ η*r) → I.card ≤ q := by
  obtain ⟨q,h⟩ := number a (one_pos.trans_le (scale_one L)) o j
  refine ⟨q,?_⟩
  rintro c z R n m C D r I U₀ T p ⟨i,b,e⟩ y ⟨x,k,t⟩ u v
  obtain ⟨g,w,l⟩ := moving U₀.earlier (b.trans_le U₀.short).le e U₀.pos
  obtain ⟨F,f,mul,nz,zero⟩ := U₀.factor b w
  apply h (f:=fun x ↦ F x ^ 2) p (fun x e ↦ (f x (T.inside e)).pow _) _ _ _ v
  · intro x e
    have l := (sign T k (sphere_subset_closedBall e) f (zero _ t) nz).1
    rw [norm_pow,scale]
    exact pow_le_pow_left₀ (norm_nonneg _) l _
  · have p := mem_ball_self (x:=c) U₀.pos
    have t := w.ne U₀.earlier (b.trans_le U₀.short) c p
    have d := mul c p
    rw [← l,dist_eq_norm,dist_eq_norm,d,norm_mul] at y
    rw [← mul_assoc] at y
    exact one_le_of_le_mul_right₀ (norm_pos_iff.mpr (sub_ne_zero.mpr t)) y
  intro G l
  have e : critical n (central G).val = 0 := by
    have w := (central_hit G).hit
    rw [u _ l,Nat.add_sub_cancel] at w
    exact w
  rw [zero _ e,zero_pow (by decide : (2 : ℕ) ≠ 0)]

end Younger

end
end MandelbrotArea.Periods.Surgery
