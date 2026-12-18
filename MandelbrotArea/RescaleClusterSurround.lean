module

public import MandelbrotArea.RescaleClusterPhase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# A chain reaches a prescribed radius or surrounds the starting parameter
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace ClusterPath
open Ramified.Landing.FullPull.Gap
variable {C L : ℝ} {S V W : Set ℂ}

public theorem surrounds (p : 0 < ε) (q : 0 ≤ r) (v : r+ε ≤ d) (l : d ≤ R)
    (u : dist c a = d) (h : ∀ z ∈ U, d-r ≤ dist z c)
    (t : ∀ S : Set ℂ, IsCompact S → IsPreconnected S → c ∈ S →
      S ⊆ closedBall c (R+d) → (∀ x ∈ S, ∀ z ∈ U, ε/2 ≤ dist x z) → a ∉ solid S) :
    Crosses U a r R ε ∨
      ball c (d-r-ε/2) ⊆ solid (island U (closedBall a r) (ε/2)) := by
  refine or_iff_not_imp_left.mpr fun f ↦ trap u h ?_
  have g (x) (w : Joins U (closedBall a r) (2*(ε/2)) x) : dist x a ≤ R-ε := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at w
    exact ((stop p (v.trans l) w).resolve_left f).1
  by_contra e
  obtain ⟨S,k,m,z,o,i,w⟩ := enclose (half_pos p) q (by linarith only [v,p]) u h g e
  exact t S k m z (o.trans (closedBall_subset_closedBall (by linarith only [p]))) i w

public theorem exit_path (p : 0 < ε) (q : 0 ≤ r) (v : r+ε ≤ d) (l : d ≤ R)
    (u : dist c a = d) (h : ∀ z ∈ U, d-r ≤ dist z c)
    (t : ∀ S : Set ℂ, IsCompact S → IsPreconnected S → c ∈ S →
      S ⊆ closedBall c (R+d) → (∀ x ∈ S, ∀ z ∈ U, ε/2 ≤ dist x z) → a ∉ solid S)
    (j : IsPreconnected V) (o : c ∈ V) (w : x ∈ V) (i : R ≤ dist x a)
    (a₁ : ∀ y ∈ V, r+ε ≤ dist y a) (a₂ : ∀ y ∈ V, ∀ z ∈ U, ε ≤ dist y z) :
    Crosses U a r R ε := by
  by_contra f
  have M := (surrounds p q v l u h t).resolve_left f
  have g (x) (w : Joins U (closedBall a r) (2*(ε/2)) x) : dist x a ≤ R-ε := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at w
    exact ((stop p (v.trans l) w).resolve_left f).1
  let K := island U (closedBall a r) (ε/2)
  have e : x ∉ solid K := by
    intro b
    have B := b (fun z ↦ z-a) (differentiable_id.sub (differentiable_const _))
      (R-ε+ε/2) (by linarith only [l,q,v,p]) fun _ w ↦ by
        rw [← dist_eq_norm]
        exact mem_closedBall.mp (bounded g w)
    rw [← dist_eq_norm] at B
    linarith only [B,p,i]
  obtain ⟨y,Y,F⟩ := attach j w e ⟨c,o,M (mem_ball_self (by linarith only [p,v]))⟩
  have G := Envelope.rim (S:=K) isClosed_closure F
  obtain ⟨z,⟨b,h,k⟩,u⟩ := Metric.mem_closure_iff.mp G _ (half_pos p)
  cases h with
  | start m => linarith only [u,k,a₁ y Y,mem_closedBall.mp m,dist_triangle y z a,dist_triangle z b a]
  | next _ m _ => linarith only [u,k,a₂ y Y b m,dist_triangle y z b]

end ClusterPath

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
