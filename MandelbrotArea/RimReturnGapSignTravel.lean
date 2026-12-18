module

public import MandelbrotArea.RimReturnGapSignOrigin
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
# Transport of a scale-free estimate to a first sign meeting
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

public theorem transported (b : 1 ≤ A) (t : 1 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c a : ℂ} {n k i : ℕ} {L R r D η : ℝ} {Y : ℂ → ℂ},
      Guided c n (k+1) L η → Mark c (Y c) (k+1) L A → Apart c R i Y →
      clear c R (k+1) → Pull c R (k+1) Y → c ∉ attracting →
      0 < D → r+D ≤ R → r ≤ B*D → dist a c + D ≤ r → i < k+1 →
      critical i a = -(quad a)^[i] (Y a) →
      (‖mulAt a ((quad a)^[i] (Y a)) (k+1-i)‖ * ‖(quad a)^[i] (Y a)‖)^2 ≤
        K * dist (Y a) a := by
  let C := 16*(Punctures.cost (2*B) (4*A) * thickness B)
  let M := 4*(Punctures.cost (2*B) 1*A)^2
  have P := one_pos.trans_le (cost_one (by linarith only [b] : 1 ≤ 4*A) (2*B))
  have Q := one_pos.trans_le (cost_one le_rfl (2*B))
  have Z := thickness_pos t
  have A₀ := one_pos.trans_le b
  have C₀ : 0 < C := by unfold C;positivity
  have M₀ : 0 < M := by unfold M;positivity
  have J : 1 < C*M+1 := lt_add_of_pos_left _ (mul_pos C₀ M₀)
  refine ⟨Real.exp (2*Real.log (C*M+1)*B)*M,by positivity,?_⟩
  intro c a n k i L R r D η Y h m d v g s q u E F l e
  have H : Core c R r D (2*B) := ⟨q,by linarith only [u],by linarith only [E]⟩
  have p : a ∈ ball c r := mem_ball.mpr (by linarith only [F,q])
  have o : 0 < r := by linarith only [q,F,dist_nonneg (x:=a) (y:=c)]
  have y : dist c a ≤ B*(r-dist c a) := by
    rw [dist_comm]
    exact ((show dist a c ≤ r by linarith only [F,q]).trans E).trans
      (mul_le_mul_of_nonneg_left (by linarith only [F]) (zero_le_one.trans t))
  have w := Coupled.shift g l.le
  have V := quotient_origin h m d v g H (ball_subset_closedBall p) l e
  have W (x) (z : x ∈ ball c r) :
      1 ≤ C * ‖quotient Y (fun x ↦ (quad x)^[i] (Y x)) (k+1-i) x‖ := by
    have G := w
    rw [show k+1-i=k-i+1 by omega] at G ⊢
    exact quotient_floor h m b d v g s q u t E z (Nat.sub_le _ _) G
  have U := (quotient_ana d g w).mono (ball_subset_ball (by linarith only [u,q] : r ≤ R))
  have N := harnack o C₀ J U W
    ((mul_le_mul_of_nonneg_left V C₀.le).trans (le_add_of_nonneg_right zero_le_one)) p y
  have X := N.trans (mul_le_mul_of_nonneg_left V (Real.exp_pos _).le)
  rw [quotient_norm,div_le_iff₀ (dist_pos.mpr (diagonal_free d
    (H.inside (ball_subset_closedBall p))))] at X
  exact X

end SignCross

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
