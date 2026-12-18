module

public import MandelbrotArea.LocalCubicRateEnclosure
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
# Coverage from delayed visits on a neighborhood of a surrounding set
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Rate
variable {θ : ℝ} {g : ℂ → ℂ}

open Rescaling Rescaling.Span Schottky Punctures Punctures.Contacts
variable {a : ℂ} {L K : ℝ} {S : Set ℂ}

open Susceptibility Preimages Contraction.Carve

public theorem excluded (s : c ∉ attracting) (f : ¬Ample c) (l : 1 ≤ L) (q₀ : 0 < q) (b : 1 ≤ A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {D : ℝ} {S : Set ℂ},
      0 < D → D < δ → S ⊆ closedBall c (L*D) → IsPreconnected S →
      IsCompact S → c ∈ S → (∀ y ∈ S, clear y (3*D) (n+1)) → (∀ y ∈ S, ∀ z ∈ ball y (2*D), Delayed z n q) → ‖dyn c (n+1)‖ ≤ A →
      ∀ x ∈ solid S, ∀ i ≤ n, critical i x ≠ 0 := by
  classical
  obtain ⟨M,u,F⟩ := enclosure l q₀ b
  obtain ⟨N,h⟩ := eventually_atTop.1 (late_center f u)
  have t : 0 < L := by linarith only [l]
  refine ⟨proximity c N/L,div_pos (proximity_pos s N) t,?_⟩
  intro n D S p d z g m y R H J x o i v e
  have W : ∃ q : ℕ, ∃ a ∈ solid S, critical q a = 0 := ⟨i,x,o,e⟩
  obtain ⟨a,j,r⟩ := Nat.find_spec W
  have Q := (Nat.find_min' W (show ∃ a ∈ solid S, critical i a = 0 from
    ⟨x,o,e⟩)).trans v
  have X (w) (t : w ∈ solid S) (j) (J : j < Nat.find W) : critical j w ≠ 0 :=
    fun e ↦ Nat.find_min W J ⟨w,t,e⟩
  have V := F s p z g m y R H J j Q r X
  have A : N ≤ Nat.find W := by
    by_contra! k
    have T := Circuit.centered p z l j
    exact gap_clear c N a (mem_ball.mpr (T.trans_lt ((lt_div_iff₀' t).mp d)))
      _ (k.trans (Nat.lt_succ_self N)) r
  exact (h _ A le_rfl ⟨r,X _ j⟩).not_ge V

public theorem coverage (s : c ∉ attracting) (l : 1 ≤ L) (q₀ : 0 < q) (b : 1 ≤ A)
    (h : ∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (D : ℝ) (S : Set ℂ),
      0 < D ∧ D < δ ∧ S ⊆ closedBall c (L*D) ∧ IsPreconnected S ∧
      IsCompact S ∧ c ∈ S ∧ (∀ y ∈ S, clear y (3*D) (n+1)) ∧ (∀ y ∈ S, ∀ z ∈ ball y (2*D), Delayed z n q) ∧
      ‖dyn c (n+1)‖ ≤ A ∧
      ∃ x ∈ solid S, ∃ i ≤ n, critical i x = 0) : Ample c := by
  by_contra f
  obtain ⟨δ,d,F⟩ := excluded s f l q₀ b
  obtain ⟨n,D,S,p,j,z,g,m,y,R,H,J,x,o,i,v,e⟩ := h _ d
  exact F p j z g m y R H J x o i v e

end Rate

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
