module

public import MandelbrotArea.RimReturnGapNearShift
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
# Exact periods at or below the first doubling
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

namespace NearlyNeutral
variable {N : ℕ}

/-- An additive progression from every marked center. The center
at each step can differ, and the time j of the progression is shared. -/
@[expose] public def Advances (c : ℂ) (j i : ℕ) (δ : ℝ) : Prop :=
  ∀ (x : ℂ), critical i x = 0 → ∀ m : ℕ, 0 < m → ∀ l : ℕ,
    m*j ≤ l+1 → (1+δ)*dist c x ≤ proximity c l →
      ∃ G : ↑components, l+1 < Periods.period G ∧ Periods.period G ∣ i+m*j+1 ∧
        dist c (central G).val < (1+δ)*dist c x ∧
        (i+m*j ≤ 2*(l+1) → Periods.period G = i+m*j+1)

public lemma Advances.at_gain (h : Advances c j i δ) (s : c ∉ attracting)
    (e : 0 < Contacts.gain c i) (p : 0 < m) (u : m*j ≤ l+1)
    (b : (1+δ)*proximity c i ≤ proximity c l) :
    ∃ G : ↑components, l+1 < Periods.period G ∧ Periods.period G ∣ i+m*j+1 ∧
      dist c (central G).val < (1+δ)*proximity c i ∧
      (i+m*j ≤ 2*(l+1) → Periods.period G = i+m*j+1) := by
  have E := (central_hit (Contacts.closest c i)).hit
  rw [(gap_at_gain s e).1,Nat.add_sub_cancel] at E
  exact h _ E _ p _ u b

public lemma advances (s : c ∉ attracting)
    (h : ∀ x : ℂ, 0 < dist x c → critical i x = 0 → ∀ m : ℕ, 0 < m →
      clear c ((1+δ)*dist x c) (m*j) →
        ∃ y ∈ ball c ((1+δ)*dist x c), critical (i+m*j) y = 0) :
    Advances c j i δ := by
  intro x e m p l u b
  have d : 0 < dist x c := dist_pos.mpr (fun z ↦ LocalSize.no_zero s _ (z ▸ e))
  rw [dist_comm c x] at b
  obtain ⟨y,z,w⟩ := h x d e m p (fun _ g _ t ↦
    gap_clear _ _ _ (ball_subset_ball b g) _ (t.trans_le u))
  have F := ball_subset_ball b z
  obtain ⟨G,rfl,a⟩ := LocalSize.hit w
  have W : dist c (central G).val < (1+δ)*dist c x := by
    rw [dist_comm c x,dist_comm c]
    exact mem_ball.mp z
  have D : l+1 < Periods.period G := by
    by_contra! v
    exact (mem_ball.mp F).not_ge (by rw [dist_comm];exact (closest_spec c l).2 G v)
  refine ⟨G,D,a,W,?_⟩
  intro v
  have M := exact_hit (gap_clear _ _) F w v
  have N := Nat.le_of_dvd (Nat.succ_pos _) a
  by_contra E
  exact M.earlier (Periods.period G-1) (by omega) (central_hit G).hit

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
