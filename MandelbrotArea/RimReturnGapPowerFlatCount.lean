module

public import MandelbrotArea.RimReturnGapPowerMatched
public import MandelbrotArea.SurgeryWideFlatOmitted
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
# Packing positions on an actual inverse by the absence of near identities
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

public lemma window (M : Record c x g k m n L R K T ρ)
    (u : Record.Near c g m n i K L) (v : Record.Near c g m n j K L) (l : i ≤ j) :
    Window c (critical i c) x (j-i) (2*ρ*L^2) := by
  have f : (quad c)^[j-i] (critical i c) = critical j c := by
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l,← critical_eq]
  have d := congrArg norm (dyn_add c i (j-i))
  rw [Nat.sub_add_cancel l,norm_mul] at d
  have r := M.pos
  have y := M.scale
  have a := u.late
  have b := v.early
  have o := norm_pos_iff.mpr (no_short M.returns i).nonzero
  refine ⟨by positivity,by rw [f];linarith only [M.tight v.near],?_,?_,?_⟩
  · rw [f]
    exact v.site.recenter M.chart (by positivity)
      (by linarith only [M.margin v.near,show 0 ≤ ρ*L^2 by positivity]) l (by omega)
  · apply le_of_mul_le_mul_right _ o
    linarith only [d,M.lower v,M.upper u]
  apply le_of_mul_le_mul_right _ o
  linarith only [d,M.lower u,M.upper v]

public theorem controlled (p : 0 < ε) :
    ∃ N : ℕ, ∀ {c x : ℂ} {k m n : ℕ} {L R K T ρ : ℝ} {g : ℂ → ℂ},
      Record c x g k m n L R K T ρ → ¬Return c x m (2*ρ*L^2) ε →
        Record.Controlled c g m n K L N := by
  obtain ⟨N,h⟩ := Sweep.compact p
  refine ⟨N,?_⟩
  intro c x k m n L R K T ρ g M f I b U
  obtain ⟨a,t,A⟩ := Finset.exists_min_image I id b
  have z (i : I) := window M (U a t) (U _ i.property) (A _ i.property)
  have w := M.scale
  have u := M.pos
  by_contra! B
  obtain ⟨i,j,d,H⟩ := h (ι:=↑I) (f:=fun i ↦ (quad c)^[i.val-a]) (R:=2*ρ*L^2/1000000)
    (by simpa using B) (by positivity) (show 0 < 2*ρ*L^2 by positivity)
    (fun _ ↦ iterate_entire _ _) (fun i _ q ↦ (z i).bounded q)
  apply f
  have J (i j : I) : j.val-i.val < m := by
    have y := (U _ j.property).early
    have e := (U _ i.property).late
    have o := M.depth
    omega
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun v ↦ d (Subtype.ext v)) with l|l
  · exact ⟨_,Nat.sub_pos_of_lt l,J i j,(z i).transfer (A _ i.property) l H⟩
  exact ⟨_,Nat.sub_pos_of_lt l,J j i,(z j).transfer (A _ j.property) l
    (fun _ e ↦ by rw [dist_comm];exact H _ e)⟩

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
