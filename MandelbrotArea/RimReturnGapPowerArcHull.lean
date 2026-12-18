module

public import MandelbrotArea.RimReturnGapPowerArcStep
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
# The earlier critical orbit obstructs a connected enclosure of the critical value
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

public theorem around (a : 0 < α) (b : 1024*α ≤ 1) (v : 4*α ≤ β)
    (m : ℕ) (e : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ ε ∧ ∀ {c x z : ℂ} {q : ℕ} {L : ℝ} {U : Set ℂ},
      0 < L → (∀ y ∈ U, β/2*L^2 ≤ dist y x → Clear c y q L α) →
      Circuit.linked U (α*L^2) x m z → Disk c x q L β θ → Disk c z q L α ε := by
  induction m generalizing ε with
  | zero =>
    refine ⟨ε,e,le_rfl,?_⟩
    intro c x z q L U _ _ H D
    rw [show z=x from H]
    exact D.mono le_rfl (by linarith only [v,a])
  | succ m ih =>
    obtain ⟨d,p,i,B⟩ := step a b e
    obtain ⟨θ,t,l,I⟩ := ih p
    refine ⟨θ,t,l.trans i,?_⟩
    intro c x z q L U h F H D
    rcases H with r|⟨y,Y,E,G⟩
    · exact (I h F r D).mono i le_rfl
    rcases le_total (β/2*L^2) (dist y x) with o|o
    · exact B h (F y Y o) E (I h F G D)
    intro w j
    apply D.mono (l.trans i) le_rfl w
    rw [mem_closedBall]
    linarith only [o,mem_closedBall.mp j,E,dist_triangle w z x,dist_triangle z y x,
      dist_comm y z,mul_le_mul_of_nonneg_right v (sq_nonneg L)]

public lemma not_solid (a : 0 < α) (l : 0 < L) (o : 0 < q)
    (A : ∀ z ∈ S, Disk c z q L α (α/4096)) : c ∉ solid S := by
  intro H
  apply center (mul_pos (Real.sqrt_pos_of_pos a) l) o (c:=c)
  intro y g
  rw [mul_pow,Real.sq_sqrt a.le] at g
  rw [mul_pow,Real.sq_sqrt a.le,mul_div_right_comm,dist_eq_norm]
  have f : Differentiable ℂ (fun w ↦ (quad c)^[q] w-w) :=
    fun w ↦ ((state c w q).2.sub (hasDerivAt_id w)).differentiableAt
  apply Circuit.translated H g f (by positivity)
  intro z t w b
  exact (dist_eq_norm _ _).symm.trans_le (A z t w b)

public theorem hull (T : ℝ) (a : 0 < α) (b : 1024*α ≤ 1) (v : 4*α ≤ β) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c x : ℂ} {q : ℕ} {L : ℝ} {U : Set ℂ},
      0 < L → 0 < q → Disk c x q L β θ → IsPreconnected U → x ∈ U →
      U ⊆ closedBall x (T*L^2) →
      (∀ y ∈ U, β/2*L^2 ≤ dist y x → Clear c y q L α) → c ∉ solid U := by
  obtain ⟨m,B⟩ := Circuit.reach (T/α)
  obtain ⟨θ,p,_,W⟩ := around a b v m (show 0 < α/4096 by positivity)
  refine ⟨θ,p,?_⟩
  intro c x q L U h o D u j r F
  apply not_solid a h o
  intro z g
  apply W h F _ D
  apply B u j g (by positivity)
  intro y e
  rw [mem_closedBall,← mul_assoc,div_mul_cancel₀ _ a.ne']
  exact mem_closedBall.mp (r e)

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
