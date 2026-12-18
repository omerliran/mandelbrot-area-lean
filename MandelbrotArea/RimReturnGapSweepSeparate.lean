module

public import MandelbrotArea.RimReturnGapSweepCompact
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
# Strong returns have separated profiles on the central disk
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

public lemma profile (h : Base c k L) (p : 0 < i) (v : i ≤ k)
    (a : dist (critical i c) c ≤ T*L^2) (b : z ∈ closedBall c (L^2/64)) :
    dist ((quad c)^[i] z) c ≤ 2*(T*L^2) := by
  have X := mem_closedBall.mp b
  have G := (physical_growth ((iterate_entire c i).mono (subset_univ _))
    (h.clear.injective v) (z:=z)
    (by linarith only [X,sq_pos_of_pos h.pos])).1
  rw [(state c c i).2.deriv,← critical_eq] at G
  change _ ≤ 2*dist z c*‖dyn c i‖ at G
  linarith only [G,a,dist_triangle ((quad c)^[i] z) (critical i c) c,
    mul_le_mul_of_nonneg_right X (norm_nonneg (dyn c i)),Extension.omitted h p v,dist_nonneg (x:=critical i c) (y:=c)]

public theorem separate (s : 1 ≤ T) (t : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {k i j : ℕ} {L : ℝ},
      Base c k L → InfiniteReturns c → 0 < i → i < j → j ≤ k →
      dist (critical i c) c ≤ T*L^2 → δ ≤ ‖dyn c i‖ →
        ¬ (∀ z ∈ closedBall c (2*(L^2/4096)),
          dist ((quad c)^[i] z) ((quad c)^[j] z) ≤ θ*L^2) := by
  let α := min 1 (δ/1024)
  have p : 0 < α := by unfold α; positivity
  have v : α ≤ δ/1024 := min_le_right _ _
  obtain ⟨θ,a,F⟩ := no_disk s p (min_le_left _ _)
  refine ⟨θ,a,?_⟩
  intro c k i j L H S I J K x e W
  have P := H.pos
  have X : L^2 ≤ dist (critical i c) c := by
    rw [← Nat.sub_add_cancel I,square_distance]
    exact pow_le_pow_left₀ P.le (H.earlier _ (by omega)) 2
  apply F H S (Nat.sub_pos_of_lt J) (by omega) X x
  intro y d
  have G : y ∈ ball ((quad c)^[i] c) ((L^2/4096)*‖deriv ((quad c)^[i]) c‖/4) := by
    rw [mem_ball,← critical_eq,(state c c i).2.deriv]
    change _ < L^2/4096*‖dyn c i‖/4
    linarith only [mem_closedBall.mp d,
      mul_le_mul_of_nonneg_right v (sq_nonneg L),
      mul_le_mul_of_nonneg_right e (sq_nonneg L),mul_pos t (sq_pos_of_pos P)]
  obtain ⟨z,r,rfl⟩ := koebe_quarter' ((iterate_entire c i).mono (subset_univ _))
    ((H.clear.injective (J.le.trans K)).mono
      (ball_subset_ball (by linarith only [sq_nonneg L]))) G
  rw [← iterate_add_apply,Nat.sub_add_cancel J.le,dist_comm]
  exact W z (mem_closedBall.mpr (by linarith only [mem_ball.mp r,sq_nonneg L]))

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
