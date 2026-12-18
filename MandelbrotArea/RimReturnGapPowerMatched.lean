module

public import MandelbrotArea.RimReturnGapPowerTerminal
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
# Cubic time bounds for actual encounters and slope matches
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

public theorem encounter (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {k n : ℕ} {R : ℝ},
      InfiniteReturns c → Shielded c k B → n ≤ k → ‖critical n c‖ ≤ T*‖critical k c‖ →
      ‖dyn c (n+1)‖ ≤ θ → ε*‖critical k c‖ ≤ R →
      ∃ m < n, θ*((m:ℝ)+1)^3 < ((n:ℝ)+1)^3*‖dyn c (n+1)‖ ∧
        ∃ g v, ContactsAtScale.Hit c n m R g v := by
  obtain ⟨θ,d,F⟩ := terminal b t p
  refine ⟨θ,d,?_⟩
  intro c k n R s P l e v y
  have Z := norm_pos_iff.mpr (s.no_center k)
  by_cases G : Backward.Inverse c (critical n c) (critical (n-n) c) n R
  · have H := F s P l e y le_rfl G
    exact False.elim (H.not_ge (by rw [mul_comm θ];gcongr))
  obtain ⟨m,o,g,w,A⟩ := ContactsAtScale.first ((mul_pos p Z).trans_le y) le_rfl G
  exact ⟨m,o,F s P l e y o.le ⟨g,A.chart,A.base⟩,g,w,A⟩

public theorem matched (b : 1 ≤ B) (e : 0 < ε) :
    ∃ T η θ : ℝ, 1 ≤ T ∧ 0 < η ∧ 0 < θ ∧
      ∀ {c : ℂ} {n : ℕ}, InfiniteReturns c → Shielded c n B → ‖dyn c (n+1)‖ ≤ θ →
        ∃ m i : ℕ, θ*((m:ℝ)+1)^3 < ((n:ℝ)+1)^3*‖dyn c (n+1)‖ ∧ Local c n m i T η ε := by
  obtain ⟨T,η,t,y,X⟩ := Branches.matched b e
  obtain ⟨d,p,H⟩ := X 1 Nat.one_pos
  obtain ⟨a,q,Y⟩ := terminal b (le_refl (1:ℝ)) y
  refine ⟨T,η,min d a,t,y,lt_min p q,?_⟩
  intro c n S P u
  obtain ⟨m,i,_,F⟩ := H S P (u.trans (min_le_left _ _))
  obtain ⟨R,g,v,A,z,_⟩ := F.lift
  have W := Y S P le_rfl (by rw [one_mul]) z A.prior.le ⟨g,A.chart,A.base⟩
  exact ⟨m,i,lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) W,F⟩

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
