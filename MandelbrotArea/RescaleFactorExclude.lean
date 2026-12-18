module

public import MandelbrotArea.RescaleFactorContact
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
# No shielded returns can enclose a center at small scales under failure of coverage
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

namespace Factor
open Ramified.Landing.FullPull.Gap Span.Barrier
variable {C L : ℝ} {S : Set ℂ}

public theorem excluded (s : c ∉ attracting) (f : ¬Ample c) (l : 1 ≤ L) (b : 1 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {D : ℝ} {S : Set ℂ},
      0 < D → D < δ → S ⊆ closedBall c (L*D) → IsPreconnected S →
      IsCompact S → c ∈ S → (∀ y ∈ S, clear y (4*D) (n+1)) → Shielded c n B →
      ∀ x ∈ solid (band S D), ∀ i ≤ n, critical i x ≠ 0 := by
  classical
  obtain ⟨M,u,F⟩ := contact l b
  obtain ⟨N,h⟩ := eventually_atTop.1 (late_center f u)
  have t : 0 < L+1 := by linarith only [l]
  refine ⟨proximity c N/(L+1),div_pos (proximity_pos s N) t,?_⟩
  intro n D S p d z g m y R H x o i v e
  have W : ∃ q : ℕ, ∃ a ∈ solid (band S D), critical q a = 0 := ⟨i,x,o,e⟩
  obtain ⟨a,j,r⟩ := Nat.find_spec W
  have Q := (Nat.find_min' W (show ∃ a ∈ solid (band S D), critical i a = 0 from
    ⟨x,o,e⟩)).trans v
  have X (w) (t : w ∈ solid (band S D)) (j) (J : j < Nat.find W) : critical j w ≠ 0 :=
    fun e ↦ Nat.find_min W J ⟨w,t,e⟩
  have V := F s p z g m y R H j Q r X
  have A : N ≤ Nat.find W := by
    by_contra! k
    have l' : 1 ≤ L+1 := by linarith only [l]
    have T := Circuit.centered p (band_radius z) l' j
    exact gap_clear c N a (mem_ball.mpr (T.trans_lt ((lt_div_iff₀' t).mp d)))
      _ (k.trans (Nat.lt_succ_self N)) r
  exact (h _ A le_rfl ⟨r,X _ j⟩).not_ge V

public theorem coverage (s : c ∉ attracting) (l : 1 ≤ L) (b : 1 ≤ B)
    (h : ∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (D : ℝ) (S : Set ℂ),
      0 < D ∧ D < δ ∧ S ⊆ closedBall c (L*D) ∧ IsPreconnected S ∧
      IsCompact S ∧ c ∈ S ∧ (∀ y ∈ S, clear y (4*D) (n+1)) ∧ Shielded c n B ∧
      ∃ x ∈ solid S, ∃ i ≤ n, critical i x = 0) : Ample c := by
  by_contra f
  obtain ⟨δ,d,F⟩ := excluded s f l b
  obtain ⟨n,D,S,p,j,z,g,m,y,R,H,x,o,i,v,e⟩ := h _ d
  exact F p j z g m y R H x (Envelope.mono (fun _ a ↦ contains p a) o) i v e

end Factor

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
