module

public import MandelbrotArea.RimReturnGapPowerFlatCount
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
# A linear dependence on the inverse radius in the cubic alternative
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

namespace Flat
open MandelbrotArea.Periods.Surgery.WideFlat
variable {N : ℕ}

public theorem inverse (t : 1 ≤ T) (p : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {m n : ℕ} {L R : ℝ},
      InfiniteReturns c → 0 < L → 0 < R → R ≤ L^2 → 0 < m → m ≤ n →
      dist (critical n c) c ≤ T*L^2 →
      Backward.Inverse c (critical n c) (critical (n-m) c) m R →
      (n:ℝ)^3*‖dyn c n‖*L^2 ≤ θ*R*(m:ℝ)^3 →
      Return c (critical n c) m (R/4) ε := by
  obtain ⟨N,Y⟩ := controlled p
  let K := (2*(N:ℝ)+1)*(64*(T+2))
  have u : 1 ≤ K := by
    unfold K
    linarith only [t,show 0 ≤ (N:ℝ)*(T+2) by positivity]
  refine ⟨1/(8*10^12*K),by positivity,?_⟩
  rintro c m n L R S r h d l v z ⟨g,G,E⟩ w
  let ρ := R/(8*L^2)
  have o : 0 < ρ := by unfold ρ; positivity
  have a : 8*ρ*L^2 = R := by unfold ρ;field_simp
  have b : 2*ρ ≤ 1 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos r)
    linarith only [a,d,h]
  have X : 10^12*K*(n:ℝ)^3*‖dyn c n‖ ≤ ρ*(m:ℝ)^3 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos r)
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at w
    linarith only [w,congrArg (fun t : ℝ ↦ t*(m:ℝ)^3) a]
  obtain ⟨j,M⟩ := select r S G l ⟨v,0,origin,E⟩ (Nat.le_succ n) u t o b a.le z rfl X
  by_contra f
  rw [show R/4 = 2*ρ*L^2 by linarith only [a]] at f
  obtain ⟨i,h,H⟩ := M.exit (Y M f) le_rfl
  exact M.exclude H

public lemma through (h : Backward.Inverse c (critical n c) (critical (n-m) c) m R)
    (l : m ≤ n) (q : j ≤ m) :
    Backward.Inverse c (critical n c) (critical (n-j) c) j R := by
  obtain ⟨g,G,E⟩ := h
  exact ⟨_,Backward.through G q,by rw [comp_apply,E,critical_eq,← iterate_add_apply,
    show m-j+(n-m)=n-j by omega,← critical_eq]⟩

public theorem terminal (p : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {n m : ℕ} {α R : ℝ},
      InfiniteReturns c → 0 < α → α ≤ 1 → 2*α*‖critical n c‖ ≤ R → m ≤ n →
      Backward.Inverse c (critical n c) (critical (n-m) c) m R →
      ((n:ℝ)+1)^3*‖dyn c (n+1)‖ ≤ θ*α*((m:ℝ)+1)^3 →
      Return c (critical (n+1) c) (m+1) (α*‖critical n c‖^2/4) ε := by
  obtain ⟨θ,h,F⟩ := inverse (le_refl (1:ℝ)) p
  refine ⟨θ,h,?_⟩
  intro c n m α R s o d y l W w
  have z := norm_pos_iff.mpr (s.no_center n)
  have b₀ := mul_pos o z
  have r : α*‖critical n c‖ < R := by linarith only [y,b₀]
  have R₀ := b₀.trans r
  have V := W.shrink (div_pos b₀ R₀) ((div_lt_one R₀).mpr r)
  rw [mul_div_cancel₀ _ R₀.ne'] at V
  apply F s z (by positivity) (mul_le_of_le_one_left (sq_nonneg _) d)
    (Nat.succ_pos m) (Nat.succ_le_succ l) (by rw [one_mul,square_distance])
  · rw [Nat.succ_sub_succ,critical_eq,iterate_succ_apply',← critical_eq]
    exact final_step V (by positivity) b₀ (mul_le_of_le_one_left z.le d) (by rw [sq,mul_assoc])
  rw [Nat.cast_add_one,Nat.cast_add_one]
  linarith only [mul_le_mul_of_nonneg_right w (sq_nonneg ‖critical n c‖)]

end Flat

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
