module

public import MandelbrotArea.RimReturnExteriorReach
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
# Bounding the connected component of a round disk in a union of inverse images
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

namespace Exterior
open Expansion Envelope Rescaling.Span
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

public lemma outside_band (s : IsPreconnected S) (x₀ : x ∈ S) (r₀ : ‖x‖ < r)
    (y₀ : y ∈ S) (t : 2*r ≤ ‖y‖) (v : IsOpen U) (w : S ⊆ U) :
    ∃ D : Set ℂ, IsPreconnected D ∧ D ⊆ U ∧ y ∈ D ∧
      (∀ z ∈ D, r ≤ ‖z‖) ∧ ∃ z ∈ D, ‖z‖ < 3*r/2 := by
  let V := {z ∈ U | r < ‖z‖}
  let D := connectedComponentIn V y
  have p := (norm_nonneg _).trans_lt r₀
  have o : IsOpen V := v.inter (isOpen_lt continuous_const continuous_norm)
  have a : y ∈ D := mem_connectedComponentIn ⟨w y₀,by linarith only [p,t]⟩
  have k : IsPreconnected D := isPreconnected_connectedComponentIn
  have m : D ⊆ V := connectedComponentIn_subset _ _
  refine ⟨D,k,fun _ h ↦ (m h).1,a,fun _ h ↦ (m h).2.le,?_⟩
  by_contra! e
  have z : closure D ⊆ {q : ℂ | 3*r/2 ≤ ‖q‖} :=
    closure_minimal (fun q h ↦ e q h) (isClosed_le continuous_const continuous_norm)
  have u : closure D ∩ S ⊆ D := by
    intro q d
    have b : 3*r/2 ≤ ‖q‖ := z d.1
    have g : q ∈ V := ⟨w d.2,by linarith only [b,p]⟩
    have i := k.subset_closure (subset_insert q D) (insert_subset d.1 subset_closure)
    exact i.subset_connectedComponentIn (mem_insert_of_mem q a) (insert_subset g m)
      (mem_insert q _)
  have j := s.subset_of_closure_inter_subset o.connectedComponentIn ⟨y,y₀,a⟩ u
  exact r₀.not_ge (m (j x₀)).2.le

public theorem Extended.band (a : Extended c r) (p : 0 < r) (s : IsPreconnected S)
    (x₀ : x ∈ S) (r₀ : x ∈ ball 0 r) (w : S ⊆ reach c r n) :
    S ⊆ ball 0 (2*r) := by
  induction n using Nat.strong_induction_on generalizing x S with
  | h n ih =>
    intro y y₀
    rw [mem_ball_zero_iff]
    by_contra! t
    obtain ⟨D,d,b,m,o,z,z₀,z₁⟩ := outside_band s x₀ (mem_ball_zero_iff.mp r₀)
      y₀ t (reach_open c r n) w
    obtain ⟨j,l,u,h₀,x',q,w₀,b₀⟩ := first_visit p ⟨y,m⟩ o b
    have E := d.image ((quad c)^[j]) (iterate_entire c j).continuous.continuousOn
    have F := ih (n-j) (by omega) E (mem_image_of_mem _ q) w₀ b₀
    have V := a.thin p d l (h₀ x' q) q (fun _ k ↦ F (mem_image_of_mem _ k)) m z₀
    linarith only [t,z₁,V,p]

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
