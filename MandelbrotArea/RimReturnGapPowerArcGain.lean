module

public import MandelbrotArea.RimReturnGapPowerArcTerminal
public import MandelbrotArea.SurgeryWideFlatInitial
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
# At each late failed gain a short initial visit or a chain crossing the target scale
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

namespace Arc
open MandelbrotArea.Periods.Surgery.WideFlat
variable {N : ℕ}

public theorem gain (s : c ∈ exceptional) (u : ¬Ample c) (p : 0 < ε)
    (a : 0 < A) (v : 0 < q) (g : 0 < α) (l : α ≤ 1)
    (d : 0 < δ) (t : 4*δ ≤ α/100000000/32) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → ε ≤ Contacts.gain c n →
      LocalCubic.Target.Initial c n q α ∨ Cross c n (n/q) (α/100000000/32) δ := by
  obtain ⟨θ,o,H⟩ := chain (show α/100000000/32 ≤ 1 by linarith only [l]) d t
  filter_upwards [Surgery.WideFlat.alternative s u p a v
    (show 0 < min 1 (θ/5) by positivity) g l] with n h
  intro y z
  rcases h y z with V|⟨k,r,b,D⟩
  · exact Or.inl V
  right
  have Z := norm_pos_iff.mpr (LocalSize.no_zero s.2 n)
  apply H Z r (Nat.le_of_lt_succ b) (square_distance c n)
  rw [critical_eq,iterate_succ_apply',← critical_eq]
  exact (D.square Z g l (min_le_left _ _)).mono
    (by linarith only [min_le_right (1:ℝ) (θ/5)]) le_rfl

public theorem coverage (s : c ∈ exceptional) (p : 0 < ε)
    (a : 0 < A) (v : 0 < q) (g : 0 < α) (l : α ≤ 1)
    (d : 0 < δ) (t : 4*δ ≤ α/100000000/32)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ ε ≤ Contacts.gain c n ∧
      ¬LocalCubic.Target.Initial c n q α ∧ ¬Cross c n (n/q) (α/100000000/32) δ) : Ample c := by
  by_contra u
  obtain ⟨n,⟨w,r,b,k⟩,J⟩ := (h.and_eventually (gain s u p a v g l d t)).exists
  exact k ((J w r).resolve_left b)

end Arc

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
