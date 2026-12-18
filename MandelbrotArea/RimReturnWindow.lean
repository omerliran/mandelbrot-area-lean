module

public import MandelbrotArea.RimReturnStopped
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
# Short windows preceding an inner stopping depth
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

/-- For stops at depths i and j, every previous critical orbit point
in the last i steps leading up to P_j is seen on the first disk. -/
public theorem Stop.window (u : Stop c S n i d g) (w : Stop c S n j e f)
    (a : Contraction.First c R τ n S) (p : R ≤ d) (q : R ≤ e) (v : i ≤ j)
    (t : j ≤ i+k) :
    (quad c)^[i+k-j] (g (critical j c / (d:ℂ))) = critical k c := by
  change (quad c)^[i+k-j] (branch d g (critical j c)) = _
  rw [u.value w a p q v,← iterate_add_apply,show i+k-j+(j-i) = k by omega,
    critical_eq]

/-- A uniform derivative quotient for all sufficiently short windows,
including windows with many closer intermediate visits. -/
public theorem Missing.window (u : Missing c) (h : 0 ≤ r) (w : r < 1)
    (b : 0 < K) (l : 0 < L) (o : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R τ S n i d g j e f k}, Contraction.First c R τ n S → R < δ →
      Stop c S n i d g → R ≤ d → R ≤ d*r → d ≤ L*R →
      Stop c S n j e f → R ≤ e → ‖critical j c‖ ≤ d*r →
      k < j → j ≤ i+k → ‖critical k c‖ ≤ C*R →
      K*‖dyn c k‖ ≤ ‖dyn c j‖ := by
  obtain ⟨δ,y,H⟩ := u.stopped h w b l o one_pos
  refine ⟨δ,y,?_⟩
  intro R τ S n i d g j e f k a x m p t z M q v f₀ y₀ u₀
  have p₀ := a.pos.trans_le p
  have a₀ : i ≤ j := (M.order m a q p).mpr (v.trans_lt (mul_lt_of_lt_one_right p₀ w))
  have e₀ := m.window M a p q a₀ y₀
  have v₀ : ‖critical j c / (d:ℂ)‖ ≤ r := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p₀.le,div_le_iff₀' p₀]
    exact v
  have D := (H a x m p t z (by omega : i+k-j < i) v₀ (by rw [e₀];exact u₀)).1
  rw [e₀,show i-(i+k-j)=j-k by omega,critical_eq] at D
  have Y : dyn c (j-k+k) = mulAt c ((quad c)^[k] c) (j-k) * dyn c k :=
    NeutralCycle.weight_add c c (j-k) k
  rw [Nat.sub_add_cancel f₀.le] at Y
  rw [Y,norm_mul]
  exact mul_le_mul_of_nonneg_right D (norm_nonneg _)

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
