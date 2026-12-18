module

public import MandelbrotArea.RimReturnGapPowerArcGain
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
# Free connected sets in the terminal coordinate omit all short precritical points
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

public lemma regular (a : 0 < α) (l : 0 < L)
    (D : Disk c x q L α (α/8)) (o : i < q) : (quad c)^[i] x ≠ 0 := by
  have h : AnalyticOnNhd ℂ (fun z ↦ (quad c)^[q] z-z) univ :=
    (iterate_entire c q).sub analyticOnNhd_id
  have b := slope h (mul_pos a (sq_pos_of_pos l)) (K:=α/8*L^2)
    (x:=x) (fun z e ↦ by rw [← dist_eq_norm];exact D _ e)
  have v : mulAt c x q ≠ 0 := by
    intro e
    rw [show deriv (fun z ↦ (quad c)^[q] z-z) x = mulAt c x q-1 from
      ((state c x q).2.sub (hasDerivAt_id x)).deriv,e,zero_sub,norm_neg,norm_one] at b
    linarith only [b,mul_pos a (sq_pos_of_pos l)]
  intro t
  apply earlier_nonzero v (i+1) o
  rw [mulAt_step,point,t]
  simp

public theorem critical_hull (T : ℝ) (a : 0 < α) (b : 1024*α ≤ 1) (v : 4*α ≤ β) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c x : ℂ} {q : ℕ} {L : ℝ} {U : Set ℂ},
      0 < L → Disk c x q L β θ → IsPreconnected U → x ∈ U →
      U ⊆ closedBall x (T*L^2) →
      (∀ y ∈ U, β/2*L^2 ≤ dist y x → Clear c y q L α) →
      ∀ z ∈ solid U, ∀ i < q, (quad c)^[i] z ≠ 0 := by
  obtain ⟨m,B⟩ := Circuit.reach (T/α)
  obtain ⟨θ,p,_,W⟩ := around a b v m (show 0 < α/8 by positivity)
  refine ⟨θ,p,?_⟩
  intro c x q L U h D u j r F z t i l
  apply regular a h _ l
  intro y g
  rw [dist_eq_norm]
  have f : Differentiable ℂ (fun w ↦ (quad c)^[q] w-w) :=
    fun w ↦ ((state c w q).2.sub (hasDerivAt_id w)).differentiableAt
  apply Circuit.translated t g f (by positivity)
  intro w o y b
  rw [← dist_eq_norm]
  apply W h F _ D y b
  apply B u j o (by positivity)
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
