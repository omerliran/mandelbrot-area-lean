module

public import MandelbrotArea.RimReturnTurns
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
# Synchronized passages and all later small images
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

/-- After the last marked visit to an annulus, any trace that approaches
zero has very small diameter. A different point may witness the approach. -/
public theorem Missing.final_visits (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < A) (u : A < B) (C : ℝ) (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R m S x j}, 0 < R → R < δ → IsPreconnected S →
      MapsTo ((quad c)^[m]) S (closedBall 0 R) → x ∈ S →
      (∀ i, j < i → i < m → A*R < ‖(quad c)^[i] x‖ → B*R ≤ ‖(quad c)^[i] x‖) →
      ∀ i, j ≤ i → i < m → (∃ y ∈ S, ‖(quad c)^[i] y‖ ≤ C*R) →
        Narrow ((quad c)^[i] '' S) (ε*R) := by
  obtain ⟨δ,z,h⟩ := a.crosses s t u (show 0 < ε^2/16 by positivity) C
  refine ⟨δ,z,?_⟩
  intro R m S x j o f d e v k i y b W
  obtain ⟨w,l,q⟩ := W
  apply quadratic (c:=c) (by positivity)
    (d.image _ (Envelope.entire c i).continuous.continuousOn)
  rw [← image_comp,← iterate_succ',show (ε * R)^2 / 16 = ε^2/16 * R^2 by ring]
  by_contra g
  have J : MapsTo ((quad c)^[m-(i+1)]) ((quad c)^[i+1] '' S) (closedBall 0 R) := by
    rintro _ ⟨z,l,rfl⟩
    rw [← iterate_add_apply,Nat.sub_add_cancel b]
    exact e l
  have K : dist ((quad c)^[i+1] w) c ≤ (C*R)^2 := by
    rw [iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) q _
  obtain ⟨n,L,r,Z⟩ := h o f
    (d.image _ (Envelope.entire c (i+1)).continuous.continuousOn) J
    ⟨_,mem_image_of_mem _ l,K⟩ g _ (mem_image_of_mem _ v)
  rw [← iterate_add_apply] at r Z
  exact Z.not_ge (k _ (by omega) (by omega) r)

public theorem Missing.last_mark (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < A) (u : A < B) (p : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R m S}, 0 < R → R < δ → IsPreconnected S →
      MapsTo ((quad c)^[m]) S (closedBall 0 R) → c ∈ S → ¬Narrow S (κ*R^2) →
      ∀ x ∈ S, ∃ j < m, A*R < ‖(quad c)^[j] x‖ ∧ ‖(quad c)^[j] x‖ < B*R ∧
        ∀ i, j < i → i < m → A*R < ‖(quad c)^[i] x‖ → B*R ≤ ‖(quad c)^[i] x‖ := by
  classical
  obtain ⟨δ,z,h⟩ := a.crosses s t u p 1
  refine ⟨δ,z,?_⟩
  intro R m S o d k b e y x l
  obtain ⟨n,v,q⟩ := h o d k b ⟨c,e,by rw [dist_self];positivity⟩ y x l
  let P (i : ℕ) := i < m ∧ A*R < ‖(quad c)^[i] x‖ ∧ ‖(quad c)^[i] x‖ < B*R
  let j := Nat.findGreatest P m
  have J : P j := Nat.findGreatest_spec v.le ⟨v,q⟩
  exact ⟨j,J.1,J.2.1,J.2.2,fun i t u a ↦
    le_of_not_gt (fun z ↦ Nat.findGreatest_is_greatest t u.le ⟨u,a,z⟩)⟩

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
