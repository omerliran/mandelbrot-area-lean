module

public import MandelbrotArea.RimReturnGapSpan
public import MandelbrotArea.RescaleClearance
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
# A parameter gain forces a much earlier isolated precritical root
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

open Rescaling

/-- An unconditionally testable property of the precritical roots.
It permits different depths for the competing roots. -/
@[expose] public def Leap (c : ℂ) (q : ℕ) (T : ℝ) :=
  ∃ y, (quad c)^[q] y = 0 ∧
    ∀ i ≤ q, ∀ x, (quad c)^[i] x = 0 → x ≠ y →
      T*dist y c < dist x c

public lemma leap (h : Rescaling.Branch c n q B d) (a : T ≤ B^2) :
    Leap c q T := by
  obtain ⟨y,e,t⟩ := h.zero
  have b : 1 ≤ B := by linarith only [h.large]
  have p := one_pos.trans_le b
  have j : y ∈ ball c (B*d) := mem_ball.mpr
    (((le_mul_of_one_le_left dist_nonneg b).trans_lt t).trans_le
      (le_mul_of_one_le_left h.positive.le b))
  refine ⟨y,e,?_⟩
  intro i l x u v
  have J : B*d ≤ dist x c := by
    by_contra! q
    rcases l.eq_or_lt with rfl|r
    · exact v (h.univalent (mem_ball.mpr q) j (u.trans e.symm))
    exact h.early_free r (mem_ball.mpr q) u
  apply lt_of_lt_of_le _ J
  linarith only [mul_lt_mul_of_pos_left t p,mul_le_mul_of_nonneg_right a
    (dist_nonneg (x:=y) (y:=c))]

public theorem earlier_leap (s : c ∈ exceptional) (h : TwoMinima c n K i j l)
    (p : 1 ≤ K) (t : 46*T ≤ 10^126*K^2)
    (r : n/2 + m*(Rescaling.gap i j + 1) < i) :
    ∃ q : ℕ, 0 < q ∧ n/2 + m*(q+1) < n ∧
      10^126*K^2 * ‖critical q c‖ ≤ 2 ∧ Leap c q T ∧
      ∀ x < q, T < ‖critical x c‖ * ‖dyn c q‖ := by
  have W := h.step.scale
  have U := h.step.lt.trans h.step.stop
  have L : T ≤ (10^126*K^2)^2 := by
    have u : 1 ≤ 10^126*K^2 := by linarith only [one_le_pow₀ p (n:=2)]
    exact le_trans (by linarith only [u,t]) (le_self_pow₀ u (by decide : (2:ℕ) ≠ 0))
  refine ⟨Rescaling.gap i j,Nat.zero_lt_of_lt h.shorter,r.trans U,
    h.step.small.trans (critical_bound s.1 _),leap W L,?_⟩
  intro x y
  have N : NoShort c n := fun _ _ b ↦ s.2 (mem_iUnion.mpr ⟨_,b⟩)
  linarith only [W.separation N y,t]

/-- The earlier precritical separation holds against *all* other
roots of the same depth as well as all strictly earlier roots. -/
public theorem leaps (s : c ∈ exceptional) (e : ¬Ample c)
    (w : 0 < A) (p : 0 < ε) (B T : ℝ) (m : ℕ) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → ε ≤ Contacts.gain c n → Shielded c n B →
      ∃ q : ℕ, 0 < q ∧ n/2 + m*(q+1) < n ∧ T * ‖critical q c‖ ≤ 1 ∧
        Leap c q T ∧ ∀ x < q, T < ‖critical x c‖ * ‖dyn c q‖ := by
  obtain ⟨K,u,b,h⟩ := distant s e w p B m (46*T)
  have r : 46*T ≤ 10^126*K^2 := by
    linarith only [b,u,le_self_pow₀ u (by decide : (2:ℕ) ≠ 0)]
  filter_upwards [h] with n v
  intro d g y
  obtain ⟨i,j,l,Q,t⟩ := v d g y
  obtain ⟨q,i,j,a,f,z⟩ := earlier_leap s Q u r t
  exact ⟨q,i,j,by linarith only [a,
    mul_le_mul_of_nonneg_right r (norm_nonneg (critical q c))],f,z⟩

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
