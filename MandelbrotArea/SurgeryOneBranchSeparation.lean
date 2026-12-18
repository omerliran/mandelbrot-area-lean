module

public import MandelbrotArea.SurgeryOneBranchBunch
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
# All early precritical points stay uniformly away from the return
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


public theorem separation (p : 0 < δ) (b : 0 < C) (k : 1 ≤ K) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c H m}, c ∉ attracting → Stage c H m δ →
      Bound c H m δ K C → ∀ z, Earlier c m z →
        dist (critical (period H) c) c ≤ L*dist (critical (period H) c) z := by
  let U := 4/δ+2
  have q : 1 ≤ 2*K := by linarith only [k]
  let T := Punctures.cost U (2*K)
  obtain ⟨M,v,w⟩ := central_floor (half_pos p) (1+C*T)
  refine ⟨2*M,by linarith only [v],?_⟩
  rintro c H m s U₀ ⟨i,a,f,h,e,y⟩ z ⟨j,u,E⟩
  rcases le_or_gt (dist (critical (period H) c) c) (2*dist (critical (period H) c) z)
      with l|l
  · linarith only [l,mul_le_mul_of_nonneg_right v
      (dist_nonneg (x:=critical (period H) c) (y:=z))]
  let d := dist c (central H).val
  have D : 0 < d := center_dist_pos s _
  have q₀ : Punctures.Core c ((1+δ)*d) ((1+δ/2)*d) (δ*d/2) U := by
    refine ⟨by positivity,by linarith only,?_⟩
    unfold U
    field_simp
    linarith only
  have m₀ := mem_closedBall_self (x:=c) (by positivity : 0 ≤ (1+δ/2)*d)
  have J : Schottky.clear c ((1+δ)*d) (m-1+1) :=
    fun _ t _ l ↦ U₀.initial _ t _ (by have := U₀.short; omega)
  obtain ⟨g,G,g₀⟩ := moving J (by omega : j ≤ m-1+1) E (by positivity)
  have d₀ : dist (critical (period H) c) c ≤ 2*dist z c := by
    linarith only [l,dist_triangle (critical (period H) c) z c]
  have B : dist (f c) c ≤ 2*K*dist (g c) c := by
    rw [g₀]
    linarith only [e,mul_le_mul_of_nonneg_left d₀ (zero_le_one.trans k)]
  have Y (x) (r : x ∈ closedBall c ((1+δ/2)*d)) :
      dist (critical (period H) x) x ≤ C*T*dist (g x) x := by
    have S := Span.compare_roots J q₀ (by omega : i ≤ m-1) (by omega : j ≤ m-1)
      h G m₀ r q B
    rw [mul_assoc]
    exact (y _ r).trans (mul_le_mul_of_nonneg_left S b.le)
  obtain ⟨F,A,B,Q,V,_,L⟩ := U₀.profile s p u G Y
  have n := w D (dist_comm _ _) A B Q V
  have P := mul_le_mul_of_nonneg_right n (norm_nonneg (g c-c))
  rw [one_mul,mul_assoc,← norm_mul,L,g₀,← dist_eq_norm,← dist_eq_norm,dist_comm z
    (critical _ _)] at P
  linarith only [d₀,P]

end OneBranch

end
end MandelbrotArea.Periods.Surgery
