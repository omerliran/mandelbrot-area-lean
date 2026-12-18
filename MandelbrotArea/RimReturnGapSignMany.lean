module

public import MandelbrotArea.RimReturnGapSignChain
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
# A fixed gain forces many opposite signs for one analytic branch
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

public theorem many (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ A)
    (t : 1 ≤ B) (m : ℕ) :
    ∀ᶠ k in atTop, ∀ {n : ℕ} {L R r D η : ℝ} {Y : ℂ → ℂ} {a : ℂ},
      Guided c n k L η → Mark c (Y c) k L A → clear c R k → Pull c R k Y →
      0 < D → r + D ≤ R → r ≤ B*D → dist a c + D ≤ r → critical k a = 0 →
      ∃ I : Finset ℕ, I.card = m ∧ ∀ i ∈ I, i < k ∧ Sign c r Y i := by
  have U := one_pos.trans_le t
  let δ := 1 / (B*(m+1:ℝ))
  have p : 0 < δ := by unfold δ; positivity
  have q : 0 < 1/B := by positivity
  filter_upwards [diagonal s f b q,descent s.exceptional_mem.2 f b p] with k G F
  intro n L R r D η Y a h y v g o l u z e
  have A₀ : 0 < r := by linarith only [z,o,dist_nonneg (x:=a) (y:=c)]
  have R₀ : 0 < R := by linarith only [A₀,o,l]
  have W (x) (m : x ∈ closedBall c r) : Y x ≠ x := by
    apply G h y v g R₀
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    have P : dist x c / B ≤ D := (div_le_iff₀' U).mpr ((mem_closedBall.mp m).trans u)
    linarith only [mem_closedBall.mp m,P,l]
  let d := D / (m+1:ℝ)
  have d₀ : 0 < d := by unfold d; positivity
  have J : (m+1:ℝ)*d = D := by unfold d;rw [mul_div_cancel₀ _ (by positivity)]
  have T : a ∈ ball c R := mem_ball.mpr (by linarith only [z,o,l])
  apply chain W d₀ _ m (le_refl k) (by linarith only [z,J,d₀]) (e.trans (g.ends _ T).symm)
  intro x i b₁ u₁ e₁
  have X : ball c (dist x c+d) ⊆ ball c R := ball_subset_ball (by linarith only [u₁,l,o])
  apply F h y (fun _ v₀ ↦ v _ (X v₀)) ⟨g.ana.mono X,fun _ v₀ ↦ g.ends _ (X v₀)⟩
    (by positivity) _ b₁ e₁
  rw [add_mul,one_mul]
  apply add_le_add_right
  rw [show d=δ*(B*D) by unfold d δ;field_simp]
  exact mul_le_mul_of_nonneg_left (by linarith only [u₁,d₀,u]) p.le

end SignCross

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
