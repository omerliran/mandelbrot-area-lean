module

public import MandelbrotArea.SurgeryOneBranchFactor
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# Transfer one bounded ratio to every complementary branch
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace OneBranch

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity


public theorem spread (q : ℕ) (p : 0 < δ) (t : δ ≤ 1) (b : 1 ≤ B) (k : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c H m}, c ∉ attracting → Phase c H m δ →
      Shield c H m B → Pick c H m δ K q →
      ∀ j < m, ∀ g, Pull c ((1+δ)*dist c (central H).val) j g →
      ∀ x ∈ closedBall c ((1+δ/2)*dist c (central H).val),
        dist (critical (period H) x) x ≤ C*dist (g x) x := by
  obtain ⟨T,o,y⟩ := sign_top q (20/δ+10) b
  have z := one_le_mul_of_one_le_of_one_le k b
  let L := 4/δ+2
  refine ⟨T^2*Punctures.cost L (K*B),one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ o) (Punctures.cost_one z L),?_⟩
  rintro c H m s U₀ v ⟨i,a,f,h,e,n⟩ j u g w x l
  let d := dist c (central H).val
  have D : 0 < d := center_dist_pos s _
  have q₀ : Punctures.Core c ((1+δ)*d) ((1+δ/2)*d) (δ*d/2) L := by
    refine ⟨by positivity,by linarith only,?_⟩
    unfold L
    field_simp
    linarith only
  have m₀ := mem_closedBall_self (x:=c) (by positivity : 0 ≤ (1+δ/2)*d)
  have r := q₀.inside m₀
  obtain ⟨F,h₀,f₀⟩ := U₀.stage.factor s p t a h n
  have A : ‖F c‖^2 ≤ B := by
    have b₀ := v (f c) ⟨i,a,h.ends c r⟩
    rw [dist_eq_norm,f₀ _ r,norm_mul,norm_pow,dist_eq_norm] at b₀
    exact le_of_mul_le_mul_right b₀ (norm_pos_iff.mpr (U₀.stage.nz a h r))
  have X := y h₀ (by unfold d at D; positivity)
    (by unfold d at D; linarith only [mul_pos p D])
    (by unfold d at D; field_simp; linarith only) l A
  have E : dist (f c) c ≤ K*B*dist (g c) c := by
    rw [mul_assoc]
    exact e.trans (mul_le_mul_of_nonneg_left (v _ ⟨j,u,w.ends _ r⟩) (zero_le_one.trans k))
  have J : Schottky.clear c ((1+δ)*d) (m-1+1) :=
    fun _ t _ l ↦ U₀.initial _ t _ (by have := U₀.short; omega)
  have S := Span.compare_roots J q₀ (by omega : i ≤ m-1) (by omega : j ≤ m-1)
    h w m₀ l z E
  rw [dist_eq_norm (critical _ _),f₀ _ (q₀.inside l),norm_mul,norm_pow,← dist_eq_norm,
    mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) X _) S dist_nonneg (sq_nonneg _)

end OneBranch

end
end MandelbrotArea.Periods.Surgery
