module

public import MandelbrotArea.RimReturnSweep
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
# An index restriction forces simultaneous derivative growth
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

/-- Every pair of stops in the prescribed band. -/
@[expose] public def Steep (c : ℂ) (S : Set ℂ) (n : ℕ) (R L K : ℝ) :=
  ∀ {k j F G b E}, Stop c S n k b F → Stop c S n j E G →
    R ≤ E → E ≤ b → b ≤ L → k < j → K * ‖dyn c k‖ ≤ ‖dyn c j‖

public lemma Steep.rising (p : Steep c S n R L K) (k : 2 ≤ K) (q : R ≤ d) (l : e ≤ L) :
    Rising c S n d e := by
  intro i j F G b E x y t u v w
  exact (mul_le_mul_of_nonneg_right k (norm_nonneg _)).trans
    (p x y (q.trans t) u (v.trans l) w)

/-- If the inner stop has at most twice the depth of the outer
one, all intermediate stops gain an arbitrary fixed factor. -/
public theorem Missing.steep (a : Missing c) (h : 0 ≤ r) (w : r < 1)
    (b : 0 < K) (l : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R τ S n i d g j e f}, Contraction.First c R τ n S → R < δ →
      Stop c S n i d g → R ≤ d → R ≤ d*r → d ≤ L*R →
      Stop c S n j e f → R ≤ e → j ≤ 2*i →
      Steep c S n e (d*r) K := by
  obtain ⟨δ,y,H⟩ := a.window h w b l l
  refine ⟨δ,y,?_⟩
  intro R τ S n i d g j e f u x m p t z M q v k k₁ F G b₀ E X Y t₀ u₀ v₀ w₀
  have r₀ := q.trans t₀
  have r₁ := r₀.trans u₀
  have i₀ : i ≤ k := (X.order m u r₁ p).mpr
    ((X.position u r₁).trans_le (v₀.trans
      (mul_le_of_le_one_right (u.pos.trans_le p).le w.le)))
  have j₀ : k₁ ≤ j := (M.order Y u q r₀).mpr ((M.position u q).trans_le t₀)
  exact H u x m p t z Y r₀ ((Y.position u r₀).le.trans (u₀.trans v₀)) w₀
    (by omega) ((X.position u r₁).le.trans (v₀.trans
      ((mul_le_of_le_one_right (u.pos.trans_le p).le w.le).trans z)))

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
