module

public import MandelbrotArea.RimReturnGapSweepSeparate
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
# A uniform bound on the number of strong returns at a shielded scale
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

public theorem strong_before (s : 1 ≤ T) (t : 0 < δ) :
    ∃ M : ℕ, ∀ {c : ℂ} {k : ℕ} {L : ℝ} {I : Finset ℕ},
      Base c k L → InfiniteReturns c →
      (∀ i ∈ I, i < k ∧ ‖critical i c‖ ≤ T*L ∧ δ ≤ ‖dyn c (i+1)‖) → I.card ≤ M := by
  obtain ⟨θ,p,W⟩ := separate (one_le_pow₀ s (n:=2)) t
  obtain ⟨M,V⟩ := compact (show 0 < θ/T^2 by positivity)
  refine ⟨M,?_⟩
  intro c k L I H S E
  have P := H.pos
  have U (i : I) : dist (critical (i.val+1) c) c ≤ T^2*L^2 := by
    rw [square_distance,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (E i i.property).2.1 2
  by_contra! G
  let f := fun i : I ↦ (quad c)^[i.val+1]
  obtain ⟨i,j,o,A⟩ := V (f:=f) (x:=c) (c:=c) (R:=L^2/4096) (h:=T^2*L^2)
    (by simpa only [Fintype.card_coe] using G) (by positivity) (by positivity)
    (fun i ↦ iterate_entire _ _) (fun i z l ↦ profile H (Nat.succ_pos _) (E i i.property).1
      (U i) (mem_closedBall.mpr (by linarith only [mem_closedBall.mp l])))
  have F (i j : I) (l : i.val < j.val) :
      ¬ (∀ z ∈ closedBall c (2*(L^2/4096)), dist (f i z) (f j z) ≤ θ/T^2*(T^2*L^2)) := by
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    exact W H S (Nat.succ_pos _) (Nat.succ_lt_succ l) (E j j.property).1
      (U i) (E i i.property).2.2
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e ↦ o (Subtype.ext e)) with l|l
  · exact F i j l A
  exact F j i l (fun z r ↦ by rw [dist_comm];exact A z r)

public theorem strong (s : 1 ≤ T) (t : 0 < δ) :
    ∃ M : ℕ, ∀ {c : ℂ} {k : ℕ} {L : ℝ} {I : Finset ℕ},
      Base c k L → InfiniteReturns c →
      (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ T*L ∧ δ ≤ ‖dyn c (i+1)‖) → I.card ≤ M := by
  obtain ⟨M,V⟩ := strong_before s t
  refine ⟨M+1,?_⟩
  intro c k L I H S E
  have G : (I.erase k).card ≤ M := by
    refine V H S ?_
    intro i v
    obtain ⟨a,b⟩ := Finset.mem_erase.mp v
    exact ⟨lt_of_le_of_ne (E _ b).1 a,(E _ b).2⟩
  by_cases K : k ∈ I
  · rw [Finset.card_erase_of_mem K] at G
    omega
  rw [Finset.erase_eq_of_notMem K] at G
  omega

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
