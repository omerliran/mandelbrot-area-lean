module

public import MandelbrotArea.RimReturnGapPowerEarlier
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
# A uniform cubic law for actual inverse branches at shielded positions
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

namespace Power
variable {u₀ b₁ γ : ℝ}

public theorem inverse (t : 1 ≤ T) (p : 0 < α) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {k m n : ℕ} {L : ℝ},
      Base c k L → InfiniteReturns c → 0 < m → n ≤ k+1 →
      dist (critical n c) c ≤ T*L^2 → m ≤ n →
      Backward.Inverse c (critical n c) (critical (n-m) c) m (α*L^2) →
      θ*(m:ℝ)^3 < (n:ℝ)^3*‖dyn c n‖ := by
  let ρ := min (1/2) (α/8)
  have o : 0 < ρ := by unfold ρ;positivity
  have b : 2*ρ ≤ 1 := by linarith only [show ρ ≤ 1/2 from min_le_left _ _]
  have z : 8*ρ ≤ α := by linarith only [show ρ ≤ α/8 from min_le_right _ _]
  obtain ⟨N,Y⟩ := Packet.count (show 1 ≤ T+2 by linarith only [t]) (show 0 < 2*ρ by positivity) b
  let K := (2*(N:ℝ)+1)*(64*(T+2))
  have u : 1 ≤ K := by
    unfold K
    linarith only [t,show 0 ≤ (N:ℝ)*(T+2) by positivity]
  refine ⟨ρ/(10^12*K),by positivity,?_⟩
  rintro c k m n L B S r h d l ⟨g,G,E⟩
  by_contra! w
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at w
  obtain ⟨a,H⟩ := select B.pos S G r ⟨l,0,origin,E⟩ h u t o b
    (mul_le_mul_of_nonneg_right z (sq_nonneg L)) d rfl (by linarith only [w])
  obtain ⟨i,j,X⟩ := H.exit (H.controlled (N:=N) B (@Y)) le_rfl
  exact H.exclude X

public theorem terminal (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {k n m : ℕ} {R : ℝ},
      InfiniteReturns c → Shielded c k B → n ≤ k → ‖critical n c‖ ≤ T*‖critical k c‖ →
      ε*‖critical k c‖ ≤ R → m ≤ n →
      Backward.Inverse c (critical n c) (critical (n-m) c) m R →
      θ*((m:ℝ)+1)^3 < ((n:ℝ)+1)^3*‖dyn c (n+1)‖ := by
  obtain ⟨α,a,h,H⟩ := base b
  let β := min 1 (ε/2)
  have m₀ : 0 < β := by unfold β;positivity
  have u : β < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self p)
  obtain ⟨θ,d,F⟩ := inverse
    (one_le_pow₀ (show 1 ≤ T/α from (one_le_div a).mpr (h.trans t)) (n:=2)) m₀
  refine ⟨θ,d,?_⟩
  intro c k n m R s P l e y o W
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
  rw [← Nat.cast_add_one,← Nat.cast_add_one]
  apply F A s (Nat.succ_pos m) (Nat.succ_le_succ l) _ (Nat.succ_le_succ o)
  · rw [Nat.succ_sub_succ,critical_eq,iterate_succ_apply',← critical_eq]
    apply final_step V (by positivity) (by positivity) x
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (A.earlier n l) (by positivity)
  rw [square_distance,← mul_pow,← mul_assoc,div_mul_cancel₀ _ a.ne']
  exact pow_le_pow_left₀ (norm_nonneg _) e 2

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
