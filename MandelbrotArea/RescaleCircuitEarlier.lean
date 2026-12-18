module

public import MandelbrotArea.RescaleCircuitWalk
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
# Following a chain while allowing centers of the return period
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

public theorem earlier (l : 1 ≤ L) (b : 1 ≤ A) (m : ℕ) :
    ∃ T : ℝ, A ≤ T ∧ ∀ Q : ℝ, 1 ≤ Q → ∃ B : ℝ, Q ≤ B ∧
      ∀ {a c z : ℂ} {n : ℕ} {D : ℝ} {S : Set ℂ} {j : ℕ}, c ∉ attracting → 0 < D →
      S ⊆ closedBall c (L*D) → (∀ x ∈ S, clear x (width D) n) →
      Mark c z n A B → linked S D c m a → freeWalk c z n D (j+m) →
      ∃ u, Mark a u n T Q ∧ freeWalk a u n D j := by
  induction m with
  | zero =>
    refine ⟨A,le_rfl,fun Q _ ↦ ⟨Q,le_rfl,?_⟩⟩
    intro a c z n D S j _ _ _ _ b e t
    obtain rfl := (show a = c from e)
    exact ⟨z,b,t⟩
  | succ m ih =>
    obtain ⟨T,t,k⟩ := ih
    obtain ⟨V,v,w⟩ := followed l (b.trans t)
    refine ⟨V,t.trans v,?_⟩
    intro Q q
    obtain ⟨U,u,j⟩ := w Q q
    obtain ⟨B,h,i⟩ := k U (q.trans u)
    refine ⟨B,u.trans h,?_⟩
    intro a c z n D S l s p r f e M F
    rw [show l+(m+1) = l+1+m by omega] at F
    rcases M with d|⟨y,o,y',d⟩
    · obtain ⟨x,g,R⟩ := i s p r f e d F
      exact ⟨x,⟨g.nonzero,g.ends,g.derivative.trans v,
        g.last.trans (mul_le_mul_of_nonneg_right v g.nonzero.le),
        fun j l ↦ (mul_le_mul_of_nonneg_right u g.nonzero.le).trans (g.earlier j l)⟩,
        fun j a ↦ R j (by omega)⟩
    obtain ⟨x,g,R⟩ := i s p r f e d F
    obtain ⟨G,d,rfl,M⟩ := lift p (f _ o) g.ends R
    have b : a ∈ closedBall y D := mem_closedBall.mpr (by rwa [dist_comm])
    exact ⟨_,j s p (mem_closedBall.mp (r o)) d g _ b,M a b⟩

public lemma phase (a : 1 ≤ A) (u : 8000*A ≤ B) (h : Mark c z n A B) :
    Rigidity.phaseValue c n (quad c z) ≤ (4*A)^2 := by
  have t := ((h.good le_rfl u).weight h.nonzero (one_pos.trans_le a)).2
  rw [Ramified.first_weight] at t
  have j := pow_le_pow_left₀ (by positivity) t 2
  rw [Rigidity.phaseValue,← dist_eq_norm,Ramified.offset_sq]
  change ‖mulAt c (quad c z) n‖^2 * ‖z‖^2 ≤ _
  linarith only [j,sq_nonneg (4*A)]

end Circuit

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
