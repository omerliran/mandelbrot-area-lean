module

public import MandelbrotArea.RimReturnGapSignMany
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# A third moving value prevents two nearby signs
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

namespace SignCross
open Rescaling Rescaling.Span Coupled
variable {θ σ μ δ B₀ : ℝ} {W X Y Z : ℂ → ℂ}

public structure Reference (c : ℂ) (R : ℝ) (f g : ℂ → ℂ) (T : ℝ) : Prop where
  exists_mark : ∃ Z, AnalyticOnNhd ℂ Z (ball c R) ∧ (∀ t ∈ ball c R, Z t ≠ 0) ∧
    (∀ t ∈ ball c R, f t ≠ Z t) ∧ (∀ t ∈ ball c R, g t ≠ Z t) ∧
    ‖g c‖ ≤ T*‖Z c‖ ∧ ‖Z c‖ ≤ T*‖g c‖

@[expose] public def separation (B T : ℝ) :=
  8*(Punctures.cost 2 (Punctures.cost B T))^2

public lemma separation_one (B : ℝ) (t : 1 ≤ T) : 1 ≤ separation B T :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (cost_one (cost_one t B) _))

public theorem distance (H : Core c R r D B) (t : 1 ≤ T)
    (p : a ∈ closedBall c r) (q : x ∈ closedBall c r)
    (u : AnalyticOnNhd ℂ f (ball c R)) (v : AnalyticOnNhd ℂ g (ball c R))
    (F : ∀ z ∈ ball c R, f z ≠ 0) (G : ∀ z ∈ ball c R, g z ≠ 0)
    (y : Reference c R f g T) (e : f a = -g a) (j : f x = g x) :
    D ≤ separation B T * dist x a := by
  obtain ⟨Z,w,b,m,n,S,L⟩ := y.exists_mark
  have o := mem_closedBall_self (x:=c) (dist_nonneg.trans (mem_closedBall.mp p))
  have V := carry H o p t v w G b n
  have U : ‖f a‖ ≤ Punctures.cost B T * ‖Z a‖ := by rw [e,norm_neg];exact V.upper S
  have d := H.pos
  have A := H.sub p
  have k := cost_one t B
  have K := cost_one k 2
  let C := Punctures.cost 2 (Punctures.cost B T)
  have P : 1 ≤ C^2 := one_le_pow₀ K
  have M : Core a D (D/2) (D/2) 2 := ⟨half_pos d,by linarith,by linarith⟩
  have O := mem_closedBall_self (x:=a) (half_pos d).le
  let φ := fun z ↦ f z / g z
  have N : AnalyticOnNhd ℂ φ (ball a (D/2)) :=
    (u.div v G).mono ((ball_subset_ball (half_le_self d.le)).trans A)
  have Q : φ a = -1 := by unfold φ;rw [e,neg_div,div_self (G _ (H.inside p))]
  have Q' : φ x = 1 := by unfold φ;rw [j,div_self (G _ (H.inside q))]
  have J (z) (b₀ : z ∈ ball a (D/2)) : ‖φ z‖ ≤ C^2*‖φ a‖ := by
    have r₀ := ball_subset_closedBall b₀
    have E := (carry M O r₀ k (u.mono A) (w.mono A) (fun _ t ↦ F _ (A t))
      (fun _ t ↦ b _ (A t)) (fun _ t ↦ m _ (A t))).upper U
    have I := (carry M O r₀ k (v.mono A) (w.mono A) (fun _ t ↦ G _ (A t))
      (fun _ t ↦ b _ (A t)) (fun _ t ↦ n _ (A t))).lower (V.lower L)
    rw [Q,norm_neg,norm_one,mul_one]
    unfold φ
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (G _ (A (M.inside r₀)))),pow_two,mul_assoc]
    exact E.trans (mul_le_mul_of_nonneg_left I (zero_le_one.trans K))
  by_contra! h
  have W := phase_change (half_pos d) P N J (z:=x) (by
    rw [mem_ball,lt_div_iff₀ (by positivity)]
    unfold separation at h
    unfold C
    linarith only [h])
  rw [Q,Q',dist_eq_norm,sub_neg_eq_add,one_add_one_eq_two,Complex.norm_two,norm_neg,norm_one] at W
  norm_num at W

end SignCross

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
