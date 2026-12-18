module

public import MandelbrotArea.RescaleCircuitStep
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
# Uniform control over connected sets at bounded relative distance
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

namespace Circuit
open Span.Branch Powers
variable {C L : ℝ} {S : Set ℂ}

/-- Points reachable in at most the specified number of steps. -/
@[expose] public def linked (S : Set ℂ) (D : ℝ) (c : ℂ) : ℕ → ℂ → Prop
  | 0,x => x = c
  | j+1,x => linked S D c j x ∨ ∃ y ∈ S, dist y x ≤ D ∧ linked S D c j y

public lemma reach (L : ℝ) :
    ∃ m : ℕ, ∀ {S : Set ℂ} {c x : ℂ} {D : ℝ}, IsPreconnected S →
      c ∈ S → x ∈ S → 0 < D → S ⊆ closedBall c (L*D) → linked S D c m x := by
  obtain ⟨m,t⟩ := capacity L zero_lt_one
  refine ⟨2*m+1,?_⟩
  intro S c x D k a b d u
  have h : Growth.Crossing S (1*D) c x := by
    intro P e f
    have v (y : ℂ) (w : y ∈ S) : ∀ᶠ z in 𝓝[S] y, (P y → P z) ∧ (P z → P y) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y d),self_mem_nhdsWithin]
        with z g r
      exact ⟨f y w z r (by rw [one_mul,dist_comm]; exact (mem_ball.mp g).le),
        f z r y w (by rw [one_mul]; exact (mem_ball.mp g).le)⟩
    exact k.induction₂' (fun y z ↦ P y → P z) v
      (fun _ _ _ _ _ _ s t ↦ t ∘ s) a b e
  apply Growth.propagate (P:=linked S D c) t d (fun z i ↦ mem_closedBall.mp (u i)) h rfl
  · exact fun i z p ↦ Or.inl p
  intro i y w z _ q p
  exact Or.inr ⟨y,w,by rwa [one_mul] at q,p⟩

public theorem chain (l : 1 ≤ L) (b : 1 ≤ A) (m : ℕ) :
    ∃ T : ℝ, A ≤ T ∧ ∀ Q : ℝ, 1 ≤ Q → ∃ B : ℝ, Q ≤ B ∧
      ∀ {a c z : ℂ} {n : ℕ} {D : ℝ} {S : Set ℂ}, c ∉ attracting → 0 < D →
      S ⊆ closedBall c (L*D) → (∀ x ∈ S, clear x (8*D) (n+1)) →
      Mark c z n A B → linked S D c m a → ∃ u, Mark a u n T Q := by
  induction m with
  | zero =>
    refine ⟨A,le_rfl,fun Q _ ↦ ⟨Q,le_rfl,?_⟩⟩
    intro a c z n D S _ _ _ _ b e
    exact ⟨z,(show a = c from e).symm ▸ b⟩
  | succ m ih =>
    obtain ⟨T,t,k⟩ := ih
    obtain ⟨V,v,w⟩ := step l (b.trans t)
    refine ⟨V,t.trans v,?_⟩
    intro Q q
    obtain ⟨U,u,j⟩ := w Q q
    obtain ⟨B,h,i⟩ := k U (q.trans u)
    refine ⟨B,u.trans h,?_⟩
    intro a c z n D S s p r f e m
    rcases m with d|⟨y,o,y',d⟩
    · obtain ⟨x,g⟩ := i s p r f e d
      exact ⟨x,g.nonzero,g.ends,g.derivative.trans v,
        g.last.trans (mul_le_mul_of_nonneg_right v g.nonzero.le),
        fun j l ↦ (mul_le_mul_of_nonneg_right u g.nonzero.le).trans (g.earlier j l)⟩
    obtain ⟨x,g⟩ := i s p r f e d
    exact j s p (mem_closedBall.mp (r o)) (f _ o) g _ (mem_closedBall.mpr (by rwa [dist_comm]))

end Circuit

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
