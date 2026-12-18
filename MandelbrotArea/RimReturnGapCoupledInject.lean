module

public import MandelbrotArea.RimReturnGapCoupledSafety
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
# Univalent prefixes of marked branches up to the separated level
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

namespace Coupled
open Rescaling Rescaling.Span
variable {θ σ μ δ B₀ : ℝ} {X Y Z : ℂ → ℂ}

public theorem Shield.inj (h : Shield c x y j R) (b : 1 ≤ B)
    (z : ∀ i < j, ‖(quad c)^[i] x‖ ≤ B*‖(quad c)^[i] y‖ ∧
      ‖(quad c)^[i] y‖ ≤ B*‖(quad c)^[i] x‖) :
    InjOn ((quad c)^[j]) (ball x (R / penalty B)) := by
  have q := h.pos
  have C : Core x R (R/2) (R/2) 2 := ⟨half_pos q,by linarith,by linarith⟩
  have w := mem_closedBall_self (x:=x) (half_pos q).le
  have m := one_le_mul_of_one_le_of_one_le (cost_one b 2) b
  rw [Span.penalty,show (8:ℝ)*(Punctures.cost 2 B * B) =
    2*(4*(Punctures.cost 2 B * B)) by ring,div_mul_eq_div_div]
  apply inject_of_moduli (half_pos q) m (fun _ l ↦ h.omits _ l _ (mem_ball_self q))
  intro i l a v
  obtain ⟨t,g⟩ := z i l
  have n : (quad c)^[i] y ≠ 0 := by
    intro s
    rw [s,norm_zero,mul_zero] at t
    exact (norm_pos_iff.mpr (h.omits _ l _ (mem_ball_self q))).not_ge t
  have J := carry (f:=(quad c)^[i]) (g:=fun _ ↦ (quad c)^[i] y) C w
    (ball_subset_closedBall v) b ((iterate_entire c i).mono (subset_univ _))
    analyticOnNhd_const (h.omits i l) (fun _ _ ↦ n) (h.misses i l.le)
  rw [mul_assoc]
  exact (J.upper t).trans
    (mul_le_mul_of_nonneg_left g (zero_le_one.trans (cost_one b 2)))

public theorem Apart.ratio (h : Apart c R j Y) (l : j ≤ k)
    (v : clear c R k) (g : Pull c R k Y) (m : Matched c (Y c) k L η)
    (p : 0 < η) (q : η < 1) (H : Core c R r D B) (a₀ : a ∈ closedBall c r)
    (w : Pull c R k X) (e : X a = a) :
    ∀ i < j, ‖(quad c)^[i] (X c)‖ ≤ factor B η * (9*stretch (1-η))*‖(quad c)^[i] (Y c)‖ ∧
      ‖(quad c)^[i] (Y c)‖ ≤ factor B η * (9*stretch (1-η))*‖(quad c)^[i] (X c)‖ := by
  intro i b
  obtain ⟨W,V⟩ := h.contact l v g m p q H a₀ w e i b
  obtain ⟨P,Q⟩ := m.values i (b.trans_le l)
  constructor
  · rw [mul_assoc]
    exact V.trans (mul_le_mul_of_nonneg_left P (zero_le_one.trans (factor_one B p q)))
  rw [mul_comm (factor B η),mul_assoc]
  exact Q.trans (mul_le_mul_of_nonneg_left W (by linarith only [stretch_one p q]))

public theorem univalence (B : ℝ) (s : 0 < η) (t : η < 1) :
    ∃ α : ℝ, 0 < α ∧ ∀ {c a : ℂ} {R D r L : ℝ} {j k n : ℕ} {X Y : ℂ → ℂ},
    0 < D → 0 < r → r + 6*D ≤ R → r ≤ D*B → clear c R k →
    Pull c R k X → a ∈ closedBall c r → X a = a → Pull c R k Y →
    Guided c n k L η → j ≤ k → Apart c R j Y → Matched c (Y c) k L η →
    InjOn ((quad c)^[j]) (ball (X c) (α*L^2)) := by
  obtain ⟨σ,u,P⟩ := protect B
  have w : 1 ≤ factor (2*B) η * (9*stretch (1-η)) :=
    one_le_mul_of_one_le_of_one_le (factor_one _ s t) (by linarith only [stretch_one s t])
  refine ⟨_,div_pos u (one_pos.trans_le (penalty_one w)),?_⟩
  intro c a R D r L j k n X Y p o l m h x v e y H J d M
  have A := P p o l m h x v e y H J d
  have F : Core c R r D (2*B) := ⟨p,by linarith,by linarith⟩
  rw [div_mul_eq_mul_div]
  exact A.inj w (d.ratio J h y M s t F v x e)

end Coupled

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
