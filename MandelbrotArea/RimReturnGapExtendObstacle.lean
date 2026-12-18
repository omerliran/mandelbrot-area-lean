module

public import MandelbrotArea.RimReturnGapExtendAttached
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
# One exceptional value suffices on a small connected preimage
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

namespace Extension
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

public lemma obstacle (h : Guided c n k L η) (o : Free c x q L δ)
    (p : 0 < R) (v : R ≤ δ*L^2/4096) (u : q ≤ k+1)
    (e : Attached c x z q L δ)
    (w : ¬Backward.Inverse c ((quad c)^[q] z) z q R) :
    ∃ i < q, dist ((quad c)^[q-i] x) c ≤ L^2/128 ∧
      dist (critical i c) ((quad c)^[q] z) < R := by
  have P := h.pos
  by_contra! A
  have Z : ∀ j ≤ q, Backward.Inverse c ((quad c)^[q] z) ((quad c)^[q-j] z) j R := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      exact Backward.trivial_inverse _ p
    | succ j ih =>
      intro l
      obtain ⟨g,F,t⟩ := ih (by omega)
      apply Backward.advance F
      · rw [t,show q-j=q-(j+1)+1 by omega,iterate_succ_apply']
      intro B
      obtain ⟨a,r,E⟩ := B
      have d := mem_ball.mp (coord_at F r).1
      rw [E,← critical_eq] at d
      have b : dist (critical j c) x ≤ δ*L^2/1024 := by
        linarith only [d,e.value,v,p,dist_triangle (critical j c) ((quad c)^[q] z) x]
      have J : j < q := by omega
      have y : δ < ‖dyn c j‖ := by
        by_contra! Y
        linarith only [o _ J Y,b,p,v]
      have m : j ≤ k := by omega
      have U : dist ((quad c)^[q-j] z) c < L^2/128 := by
        by_contra! Y
        have T := (Rotor.clear h).injective m
        have H := (Rescaling.crossing F ⟨a,r,E⟩ (show 0 < L^2/128 by positivity)
          (T.mono (ball_subset_ball (by linarith only [sq_nonneg L])))
          (by rwa [t])).2
        linarith only [mul_lt_mul_of_pos_right y (sq_pos_of_pos P),H,p,v]
      exact d.not_ge (A j J (e.transfer h m J y b U))
  apply w
  simpa only [Nat.sub_self,iterate_zero_apply] using Z q le_rfl

public theorem one (h : Guided c n k L η) (o : Free c x q L δ) (u : q ≤ k+1) :
    ∃ y : ℂ, ∀ {z : ℂ} {R : ℝ}, Attached c x z q L δ →
      0 < R → R ≤ δ*L^2/4096 → R ≤ dist y ((quad c)^[q] z) →
        Backward.Inverse c ((quad c)^[q] z) z q R := by
  by_cases b : ∃ i < q, dist ((quad c)^[q-i] x) c ≤ L^2/128
  · obtain ⟨i,t,A⟩ := b
    refine ⟨critical i c,?_⟩
    intro z R e p v D
    by_contra W
    obtain ⟨j,l,B,G⟩ := obstacle h o p v u e W
    rw [unique h u t l A B] at D
    exact D.not_gt G
  refine ⟨c,?_⟩
  intro z R e p v _
  by_contra W
  obtain ⟨j,l,B,_⟩ := obstacle h o p v u e W
  exact b ⟨j,l,B⟩

end Extension

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
