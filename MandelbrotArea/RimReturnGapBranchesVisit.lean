module

public import MandelbrotArea.RimReturnGapBranchesSquare
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# A time fraction test for actual terminal inverse branches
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
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

namespace Sweep
open Extension ContactsAtScale
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

namespace Branches
open Packet
variable {l₀ a₁ a₂ : ℕ}

public theorem terminal (b : 1 ≤ B) (t : 1 ≤ T) (q : ℕ) (p : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {k n m : ℕ} {R : ℝ},
      InfiniteReturns c → Shielded c k B → n ≤ k → ‖critical n c‖ ≤ T*‖critical k c‖ →
      ‖dyn c (n+1)‖ ≤ θ → ε*‖critical k c‖ ≤ R → m ≤ n →
      Backward.Inverse c (critical n c) (critical (n-m) c) m R → q*(m+1) < n+1 := by
  obtain ⟨α,a,h,H⟩ := base b
  let β := min 1 (ε/2)
  have m₀ : 0 < β := by unfold β;positivity
  have u : β < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self p)
  obtain ⟨θ,d,F⟩ := inverse q
    (one_le_pow₀ (show 1 ≤ T/α from (one_le_div a).mpr (h.trans t)) (n:=2)) m₀
  refine ⟨θ,d,?_⟩
  intro c k n m R s P l e v y o W
  have A := H s.exceptional_mem.2 P
  have K := A.pos
  have z := norm_pos_iff.mpr (s.no_center k)
  have b₀ : β*(α*‖critical k c‖) < R :=
    lt_of_lt_of_le (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left z.le h) m₀.le) (mul_lt_mul_of_pos_right u z)) y
  have R₀ := (mul_pos m₀ K).trans b₀
  have V := W.shrink (show 0 < β*(α*‖critical k c‖)/R by positivity)
    ((div_lt_one R₀).mpr b₀)
  rw [mul_div_cancel₀ _ R₀.ne'] at V
  have x : β*(α*‖critical k c‖) ≤ ‖critical n c‖ :=
    (mul_le_of_le_one_left K.le (show β ≤ 1 from min_le_left _ _)).trans (A.earlier n l)
  apply F A s (Nat.succ_pos n) (Nat.succ_le_succ l) v _ (Nat.succ_le_succ o)
  · rw [Nat.succ_sub_succ,critical_eq,iterate_succ_apply',← critical_eq]
    apply final_step V (by positivity) (by positivity) x
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (A.earlier n l) (by positivity)
  rw [square_distance,← mul_pow,← mul_assoc,div_mul_cancel₀ _ a.ne']
  exact pow_le_pow_left₀ (norm_nonneg _) e 2

public theorem encounter (b : 1 ≤ B) (t : 1 ≤ T) (q₀ : 0 < q) (p : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {k n : ℕ} {R : ℝ},
      InfiniteReturns c → Shielded c k B → n ≤ k → ‖critical n c‖ ≤ T*‖critical k c‖ →
      ‖dyn c (n+1)‖ ≤ θ → ε*‖critical k c‖ ≤ R →
      ∃ m < n, q*(m+1) < n+1 ∧ ∃ g v, ContactsAtScale.Hit c n m R g v := by
  obtain ⟨θ,d,F⟩ := terminal b t q p
  refine ⟨θ,d,?_⟩
  intro c k n R s P l e v y
  have Z := norm_pos_iff.mpr (s.no_center k)
  by_cases G : Backward.Inverse c (critical n c) (critical (n-n) c) n R
  · have H := F s P l e v y le_rfl G
    exact False.elim (H.not_ge (Nat.le_mul_of_pos_left _ q₀))
  obtain ⟨m,o,g,w,A⟩ := ContactsAtScale.first ((mul_pos p Z).trans_le y) le_rfl G
  exact ⟨m,o,F s P l e v y o.le ⟨g,A.chart,A.base⟩,g,w,A⟩

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
