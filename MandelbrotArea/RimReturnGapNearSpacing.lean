module

public import MandelbrotArea.RimReturnGapNearConcentration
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
# An analytic zero count with a fixed upper bound independent of separation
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

public lemma separated {ι : Type} [DecidableEq ι] {S : Finset ι} {Z : ι → ℂ}
    (r : 0 < R) (o : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Z i ≠ Z j) :
    ∃ d : ℝ, 0 < d ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d*R ≤ dist (Z i) (Z j) := by
  let V := (S ×ˢ S).filter (fun a ↦ a.1 ≠ a.2)
  by_cases h : V.Nonempty
  · obtain ⟨⟨i,j⟩,p,u⟩ := Finset.exists_min_image V (fun a ↦ dist (Z a.1) (Z a.2)) h
    obtain ⟨m,b⟩ := Finset.mem_filter.mp p
    obtain ⟨e,f⟩ := Finset.mem_product.mp m
    refine ⟨dist (Z i) (Z j)/R,div_pos (dist_pos.mpr (o i e j f b)) r,?_⟩
    intro x l y w a
    rw [div_mul_cancel₀ _ r.ne']
    exact u (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨l,w⟩,a⟩)
  exact ⟨1,one_pos,fun i p j u h₀ ↦
    (h ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨p,u⟩,h₀⟩⟩).elim⟩

public theorem few (t : 1 ≤ T) (a : 0 < α) (v : α ≤ 1) :
    ∃ N : ℕ, ∀ {c x : ℂ} {q k : ℕ} {L : ℝ}, Base c k L → InfiniteReturns c →
      0 < q → q ≤ k+1 → L^2 ≤ dist x c → dist x c ≤ T*L^2 →
      Disk c x q L α 4 →
      ∀ {ι : Type} [DecidableEq ι] {S : Finset ι} {Z : ι → ℂ},
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Z i ≠ Z j) →
      (∀ i ∈ S, dist (Z i) x ≤ α*L^2/32 ∧ (quad c)^[q] (Z i) = Z i) →
      S.card ≤ N := by
  obtain ⟨θ,y,F⟩ := no_disk t a v
  obtain ⟨N,H⟩ := many_small y
  refine ⟨N,?_⟩
  intro c x q k L B s p j m u g ι _ S Z W D
  have r := B.pos
  obtain ⟨d,e,U⟩ := separated (show 0 < α*L^2 by positivity) W
  obtain ⟨δ,z,K⟩ := H S.card d e
  by_contra! i
  apply F B s p j m u
  intro w h
  rw [dist_eq_norm]
  let f := fun y ↦ (quad c)^[q] y-y
  refine K (X:=Z) (f:=f) (x:=x) (R:=α*L^2) (by positivity) (by positivity)
    i le_rfl ((iterate_entire c q).sub analyticOnNhd_id) ?_ (fun j h ↦ (D j h).1) U ?_ ?_
  · intro w h
    unfold f
    rw [← dist_eq_norm]
    exact g w h
  · intro j b
    unfold f
    rw [(D j b).2,sub_self,norm_zero]
    positivity
  linarith only [mem_closedBall.mp h]

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
