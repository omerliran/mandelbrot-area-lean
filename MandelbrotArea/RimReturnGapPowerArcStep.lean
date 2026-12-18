module

public import MandelbrotArea.RimReturnGapPowerArcCenter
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
# Propagating a near identity on a disk avoiding the early critical values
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

@[expose] public def Clear (c z : ℂ) (q : ℕ) (L α : ℝ) : Prop :=
  ∀ i < q, 2048*α*L^2 ≤ dist (critical i c) z

public lemma expand (p : 0 < L) (a : 0 < α) (b : 1024*α ≤ 1)
    (w : Clear c z q L α) (d : Disk c z q L α θ) (t : 2*θ ≤ α) :
    Disk c z q L (64*α) 4 := by
  have G := d.center a
  have H : Backward.Inverse c ((quad c)^[q] z) z q (1024*α*L^2) := by
    apply land (by positivity) rfl
    intro i l
    linarith only [G,w i l,dist_triangle (critical i c) ((quad c)^[q] z) z,
      mul_le_mul_of_nonneg_right t (sq_nonneg L),mul_pos a (sq_pos_of_pos p)]
  intro i j
  have m := mem_closedBall.mp j
  have D := (Rotor.range H (d.slope p a t) (z:=i)
    (by linarith only [m,mul_pos a (sq_pos_of_pos p)])).1
  linarith only [m,D,G,mul_le_mul_of_nonneg_right t (sq_nonneg L),
    mul_le_mul_of_nonneg_right b (sq_nonneg L),sq_nonneg L,
    dist_triangle ((quad c)^[q] i) ((quad c)^[q] z) i,
    dist_triangle_right ((quad c)^[q] z) i z]

public theorem step (a : 0 < α) (b : 1024*α ≤ 1) (e : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ ε ∧
      ∀ {c z w : ℂ} {q : ℕ} {L : ℝ}, 0 < L → Clear c z q L α →
        dist z w ≤ α*L^2 → Disk c z q L α θ → Disk c w q L α ε := by
  obtain ⟨ν,t,K⟩ := Extension.double e
  let θ := min ε (min (α/2) ν)
  have f : 0 < θ := by unfold θ; positivity
  have i : 2*θ ≤ α := by
    linarith only [show θ ≤ α/2 from (min_le_right _ _).trans (min_le_left _ _)]
  have u : θ ≤ ν := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨θ,f,min_le_left _ _,?_⟩
  intro c z w q L p W D d
  have P := expand p a b W d i
  intro v m
  rw [dist_eq_norm]
  apply K (x:=z) (R:=α*L^2) (by positivity) (by positivity)
    ((iterate_entire c q).sub analyticOnNhd_id)
  · intro y l
    rw [← mul_assoc] at l
    simpa only [Pi.sub_apply,id_eq,← dist_eq_norm] using P y l
  · intro i l
    simpa only [Pi.sub_apply,id_eq,← dist_eq_norm] using d.mono u le_rfl i l
  rw [mem_closedBall]
  linarith only [mem_closedBall.mp m,D,dist_triangle_right v z w]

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
