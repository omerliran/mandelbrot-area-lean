module

public import MandelbrotArea.RimReturnGapSignTravel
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
# A uniform center derivative bound for an opposite-sign meeting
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

public theorem price_core (b : 1 ≤ A) (t : 1 ≤ B) :
    ∃ M : ℝ, 0 < M ∧ ∀ {c a : ℂ} {n k i : ℕ} {L R r D η : ℝ} {Y : ℂ → ℂ},
      Guided c n (k+1) L η → Mark c (Y c) (k+1) L A → Apart c R i Y →
      clear c R (k+1) → Pull c R (k+1) Y → c ∉ attracting →
      0 < D → r+D ≤ R → r ≤ B*D → dist a c + D ≤ r → i < k+1 →
      critical i a = -(quad a)^[i] (Y a) →
      FirstHit a (k+1) ∧ D * ‖centerDerivative a (k+1)‖ ≤ M := by
  obtain ⟨K,x,W⟩ := transported b t
  let C := 2*angle*Punctures.cost (2*B) (4*A)
  have P := one_pos.trans_le (cost_one (by linarith only [b] : 1 ≤ 4*A) (2*B))
  have Q := angle_pos
  have y : 0 < C := by unfold C; positivity
  refine ⟨angle*(C*K),by positivity,?_⟩
  intro c a n k i L R r D η Y h m d v g s q u E F l e
  have H : Core c R r D (2*B) := ⟨q,by linarith only [u],by linarith only [E]⟩
  have p : a ∈ closedBall c r := mem_closedBall.mpr (by linarith only [F,q])
  have V := W h m d v g s q u E F l e
  have U := dynamic h m b d v g H p l e
  have J := Coupled.shift g l.le
  rw [show k+1-i=k-i+1 by omega] at J V
  obtain ⟨G,T⟩ := parameter v J H p (by omega : i+(k-i+1)=k+1) d e
  refine ⟨G,T.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ Q.le
  apply le_of_mul_le_mul_right _ (dist_pos.mpr (diagonal_free d (H.inside p)))
  unfold C
  linarith only [mul_le_mul_of_nonneg_right U
    (sq_nonneg ‖mulAt a ((quad a)^[i] (Y a)) (k-i+1)‖),mul_le_mul_of_nonneg_left V y.le]

public theorem price (b : 1 ≤ A) (p : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {c a : ℂ} {n k i : ℕ} {L R η : ℝ} {Y : ℂ → ℂ},
      Guided c n k L η → Mark c (Y c) k L A → Apart c R i Y →
      clear c R k → Pull c R k Y → c ∉ attracting →
      0 < R → (1+δ)*dist a c ≤ R → i < k → critical i a = -(quad a)^[i] (Y a) →
      FirstHit a k ∧ R * ‖centerDerivative a k‖ ≤ M := by
  let B := 2*(1+δ)/δ
  have t : 1 ≤ B := by unfold B; rw [le_div_iff₀ p];linarith only [p]
  have B₀ := one_pos.trans_le t
  obtain ⟨M,o,F⟩ := price_core b t
  refine ⟨B*M,by positivity,?_⟩
  intro c a n k i L R η Y h m d v g s y z l e
  cases k with
  | zero => omega
  | succ k =>
    let D := R/B
    have q : 0 < D := div_pos y B₀
    have J : R = B*D := by unfold D; rw [mul_div_cancel₀ _ B₀.ne']
    have G : dist a c + D ≤ R-D := by
      have T : 2*(1+δ)*D=δ*R := by
        rw [J]
        unfold B
        field_simp
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+δ)
      linarith only [T,z]
    obtain ⟨U,V⟩ := F h m d v g s q (sub_add_cancel _ _).le (by linarith only [J,q]) G l e
    refine ⟨U,?_⟩
    rw [J,mul_assoc]
    exact mul_le_mul_of_nonneg_left V B₀.le

end SignCross

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
