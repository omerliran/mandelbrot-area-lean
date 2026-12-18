module

public import MandelbrotArea.RimReturnGapPowerDiaRows
public import MandelbrotArea.RimReturnGapPowerDiaCumulative
public import MandelbrotArea.LocalCubicWindow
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
# Weak derivatives and cumulative changes force long rows with comparable derivatives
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

namespace Diameter
open Contact
variable {N : ℕ}

public theorem weak_rows (b : 1 ≤ B) (m : ℕ) :
    ∃ A θ : ℝ, 1 ≤ A ∧ 0 < θ ∧ ∀ {c : ℂ} {n : ℕ}, InfiniteReturns c → Shielded c n B →
      4096*(m:ℝ)^3*‖dyn c (n+1)‖ < 1 →
      ∃ j ≤ n, ‖critical j c‖ < 16*‖critical n c‖ ∧
        (∀ i < j, 16*‖critical n c‖ ≤ ‖critical i c‖) ∧
        LocalCubic.share (j+1) (n+1)^3 ≤ 4096*‖dyn c (n+1)‖ ∧
        ∃ I : Finset ℕ, I.card = m ∧ Row c n n j A θ I := by
  obtain ⟨A,θ,a,d,H⟩ := rows b (by norm_num : (1:ℝ) ≤ 16) (le_refl 1) m
  refine ⟨A,θ,a,d,?_⟩
  intro c n s h v
  obtain ⟨j,l,u,w,y⟩ := LocalCubic.initial (no_short s _)
  refine ⟨j,l,u,w,y,H s h u.le le_rfl (by rw [one_mul]) ?_⟩
  by_contra! e
  have W : 1 ≤ LocalCubic.share (j+1) (n+1)*(m:ℝ) := by
    unfold LocalCubic.share
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul,mul_comm]
    exact_mod_cast (show n+1 ≤ m*(j+1) from e)
  have G := one_le_pow₀ W (n:=3)
  rw [mul_pow] at G
  linarith only [G,v,mul_le_mul_of_nonneg_right y (show 0 ≤ (m:ℝ)^3 by positivity)]

public theorem gain_rows (b : 1 ≤ B) (x : 0 < τ) (p : 0 < k) (q m : ℕ) :
    ∃ A θ : ℝ, 1 ≤ A ∧ 0 < θ ∧
      ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ n in atTop, Shielded c n B →
        (1+τ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) →
        ∃ j < n, q*(m*(j+1)) ≤ n ∧
          ∃ I : Finset ℕ, I.card = m ∧ Row c n n j A θ I := by
  obtain ⟨C,ε,v,_,G⟩ := Subperiod.short ((q+1)*m+1) b x p
  obtain ⟨A,θ,a,d,H⟩ := rows b v (le_refl 1) m
  refine ⟨A,θ,a,d,?_⟩
  intro c s f
  filter_upwards [G s.exceptional_mem.2 f] with n J
  intro h t
  obtain ⟨j,l,u,w,_⟩ := J h t
  rw [Nat.succ_mul,Nat.mul_assoc,Nat.succ_mul] at l
  exact ⟨j,u,by omega,H s h w le_rfl (by rw [one_mul]) (by omega)⟩

public theorem row_coverage (s : InfiniteReturns c) (b : 1 ≤ B)
    (x : 0 < τ) (p : 0 < k) (q m : ℕ)
    (h : ∀ A θ : ℝ, 1 ≤ A → 0 < θ →
      ∃ᶠ n in atTop, Shielded c n B ∧
        (1+τ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) ∧
        ∀ j < n, q*(m*(j+1)) ≤ n →
          ∀ I : Finset ℕ, I.card = m → ¬Row c n n j A θ I) : Ample c := by
  by_contra u
  obtain ⟨A,θ,a,d,H⟩ := gain_rows b x p q m
  obtain ⟨n,⟨v,w,t⟩,Y⟩ := ((h A θ a d).and_eventually (H s u)).exists
  obtain ⟨j,r,g,I,l,U⟩ := Y v w
  exact t j r g I l U

end Diameter

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
