module

public import MandelbrotArea.RimReturnSteep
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
# A bound for simultaneous gains across separated bands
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

variable {U V W X Y : ℝ}

private lemma bound_gain {x y : ℝ} (p : 0 < R) (u : A < B)
    (k : 0 < K) (w : D*R-C*R ≤ 8*(L*R)^2*y)
    (x₀ : K*y ≤ x) (h : (B*R-A*R)*x ≤ 2*U) :
    K*(B-A)*(D-C) ≤ 16*L^2*U := by
  have z := sub_pos.mpr u
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
  linarith only [mul_le_mul_of_nonneg_left w (show 0 ≤ K*(B-A)*R by positivity),
    mul_le_mul_of_nonneg_left x₀ (show 0 ≤ 8*(L*R)^2*((B-A)*R) by positivity),
    mul_le_mul_of_nonneg_left h (show 0 ≤ 8*(L*R)^2 by positivity)]

/-- If every derivative rises by a factor K between successive
indices, the product of the two gaps is bounded by a constant over K.
The single separation condition on the middle stop is needed. -/
public theorem Steep.bound (s : InfiniteReturns c) (a : Contraction.First c R τ n S)
    (t : τ ≤ 1/8) (h : Steep c S n (A*R) (D*R) K)
    (k : 2 ≤ K) (o : 1 < A) (u : A < B) (v : B < C) (w : C < D)
    (m : Stop c S n i (C*R) g) (f₀ : B*R < ‖critical i c‖) :
    K*(B-A)*(D-C) ≤ 16*D^2*(10*D^2/((1-1/A)^2*τ)) := by
  have p := a.pos
  have z := zero_lt_one.trans o
  have r : 0 ≤ 1/A := by positivity
  have y : 1/A < 1 := (div_lt_one z).mpr o
  have E : R ≤ A*R := le_mul_of_one_le_left p.le o.le
  have F : A*R ≤ B*R := mul_le_mul_of_nonneg_right u.le p.le
  have G : B*R ≤ C*R := mul_le_mul_of_nonneg_right v.le p.le
  have J : C*R ≤ D*R := mul_le_mul_of_nonneg_right w.le p.le
  have H : R ≤ A*R*(1/A) := by field_simp;exact le_rfl
  obtain ⟨i₀,g₀,m₀⟩ := stop a E
  obtain ⟨i₁,g₁,m₁⟩ := stop a (E.trans F)
  obtain ⟨i₂,g₂,m₂⟩ := stop a (E.trans (F.trans (G.trans J)))
  have T := (sweep s a t r y (G.trans J) H E F
    (h.rising k le_rfl (G.trans J)) m₁ m₀).2
  have Q := (sweep s a t r y le_rfl (H.trans (mul_le_mul_of_nonneg_right (F.trans G) r))
    (E.trans (F.trans G)) J (h.rising k (F.trans G) le_rfl) m₂ m).1
  have e : i < i₁ := lt_of_not_ge fun b ↦ f₀.not_ge
    ((m.order m₁ a (E.trans (F.trans G)) (E.trans F)).mp b).le
  have P := h m m₁ F G J e
  refine bound_gain p u (by linarith only [k] : 0 < K) ?_ P T
  linarith only [Q,mul_nonneg (sq_nonneg (D*R)) (norm_nonneg (dyn c i₂))]

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
