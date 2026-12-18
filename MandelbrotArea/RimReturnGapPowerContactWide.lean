module

public import MandelbrotArea.RimReturnGapPowerContactCubic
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
# A cubic lower bound from one contact or a disk extending past zero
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

namespace Contact
variable {N : ℕ} {l₁ : ℕ}

public theorem cubic (d : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c v : ℂ} {n m : ℕ} {α R : ℝ} {g : ℂ → ℂ},
      InfiniteReturns c → 0 < α → α ≤ 1 → α*‖critical n c‖ ≤ R →
      Hit c n m R g v → δ ≤ 1-‖v‖ →
      θ*α*((m:ℝ)+1)^3 < ((n:ℝ)+1)^3*‖dyn c (n+1)‖ := by
  obtain ⟨θ,p,Y⟩ := uniform d
  refine ⟨θ,p,?_⟩
  intro c v n m α R g s y a r h x
  exact Y s y a r ⟨h.prior.le,h.chart,h.base,Or.inl ⟨v,h,x⟩⟩

public theorem wide (e : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {n m : ℕ} {R : ℝ},
      InfiniteReturns c → (1+ε)*‖critical n c‖ ≤ R → m ≤ n →
      Backward.Inverse c (critical n c) (critical (n-m) c) m R →
      θ*((m:ℝ)+1)^3 < ((n:ℝ)+1)^3*‖dyn c (n+1)‖ := by
  let δ := ε/(1+ε)
  have p : 0 < δ := by unfold δ; positivity
  obtain ⟨θ,h,F⟩ := uniform p
  refine ⟨θ,h,?_⟩
  rintro c n m R s v l ⟨g,G,b⟩
  have u : 1-δ = 1/(1+ε) := by unfold δ;field_simp;ring
  have a : ‖critical n c‖ ≤ (1-δ)*R := by
    rw [u,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [v]
  have w := F s one_pos le_rfl (by linarith only [v,mul_nonneg e.le (norm_nonneg (critical n c))] :
    1*‖critical n c‖ ≤ R) ⟨l,G,b,Or.inr a⟩
  simpa only [mul_one] using w

public theorem encounter (e : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {n : ℕ} {R : ℝ},
      InfiniteReturns c → (1+ε)*‖critical n c‖ ≤ R → ‖dyn c (n+1)‖ ≤ θ →
      ∃ m < n, θ*((m:ℝ)+1)^3 < ((n:ℝ)+1)^3*‖dyn c (n+1)‖ ∧
        ∃ g v, Hit c n m R g v := by
  obtain ⟨θ,h,F⟩ := wide e
  refine ⟨θ,h,?_⟩
  intro c n R s y w
  have z := norm_pos_iff.mpr (s.no_center n)
  have p := (mul_pos (show 0 < 1+ε by positivity) z).trans_le y
  by_cases G : Backward.Inverse c (critical n c) (critical (n-n) c) n R
  · have H := F s y le_rfl G
    exact False.elim (H.not_ge (by rw [mul_comm θ];gcongr))
  obtain ⟨m,o,g,v,A⟩ := ContactsAtScale.first p le_rfl G
  exact ⟨m,o,F s y o.le ⟨g,A.chart,A.base⟩,g,v,A⟩

end Contact

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
