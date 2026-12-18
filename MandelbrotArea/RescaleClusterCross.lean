module

public import MandelbrotArea.RescaleClusterStretch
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
# Stop a chain at its first crossing of a circle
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

@[expose] public def Crosses (U : Set ℂ) (a : ℂ) (r d ε : ℝ) :=
  ∃ z ∈ U ∩ closedBall a d, Joins (U ∩ closedBall a d) (closedBall a r) ε z ∧
    d-ε < dist z a

public lemma stop (_p : 0 < ε) (q : r+ε ≤ d) (o : Joins U (closedBall a r) ε x) :
    Crosses U a r d ε ∨
    (dist x a ≤ d-ε ∧ Joins (U ∩ closedBall a d) (closedBall a r) ε x) := by
  induction o with
  | start w =>
    exact Or.inr ⟨by linarith only [mem_closedBall.mp w,q],.start w⟩
  | @next x y _ m b ih =>
    rcases ih with v|⟨t,g⟩
    · exact Or.inl v
    have M : y ∈ U ∩ closedBall a d := ⟨m,mem_closedBall.mpr
      (by linarith only [t,b,dist_triangle y x a,dist_comm x y])⟩
    rcases le_or_gt (dist y a) (d-ε) with l|l
    · exact Or.inr ⟨l,g.next M b⟩
    exact Or.inl ⟨y,M,g.next M b,l⟩

public theorem crossing (p : 0 < ε) (q : 0 ≤ r) (v : r+ε ≤ d)
    (u : dist c a = d) (h : ∀ z ∈ U, d-r ≤ dist z c)
    (t : ∀ S : Set ℂ, IsCompact S → IsPreconnected S → c ∈ S →
      S ⊆ closedBall c (2*d) → (∀ x ∈ S, ∀ z ∈ U, ε/2 ≤ dist x z) → a ∉ solid S) :
    Crosses U a r d ε := by
  obtain ⟨z,_,j,b⟩ := reaches (half_pos p) q (by linarith) u h t
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at j b
  exact (stop p v j).resolve_right fun w ↦ b.not_ge w.1

end ClusterPath

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
