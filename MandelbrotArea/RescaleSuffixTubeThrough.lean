module

public import MandelbrotArea.RescaleSuffixTubeInject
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
# Recovering the full return by a controlled inverse chart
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

namespace SuffixTube
open Ramified Ramified.Landing.FullPull Ramified.Landing.FullPull.Gap Univalent
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

/-- Distances controlled by the tangent at the cutoff remain controlled,
in units of the new tangent, at the full return. -/
public theorem through (s : c ∉ attracting) (p : 0 < d) (e : Excursion c n k d)
    (o : 0 ≤ A) (h : 32*(A*‖dyn c n‖*Gap.price) < d)
    (w : dist ((quad c)^[k] x) (critical k c) ≤ A*‖dyn c k‖) :
    dist ((quad c)^[n] x) (critical n c) ≤ 2*A*‖dyn c n‖ := by
  obtain ⟨g,G,D⟩ := Chronology.passes s p e.1 e.2
  have U := mul_le_mul_of_nonneg_right D (FoldScale.weight_nonneg c k g)
  rw [mul_right_comm _ Gap.price,G.final_slope,FoldScale.weight,← mul_div_assoc,
    div_le_iff₀ G.positive] at U
  have J : 8*dist ((quad c)^[k] x) (critical k c) < ‖deriv g 0‖/4 := by
    apply lt_of_mul_lt_mul_left _ p.le
    linarith only [mul_lt_mul_of_pos_right h G.positive,mul_le_mul_of_nonneg_left U o,
      mul_le_mul_of_nonneg_left w p.le]
  have Q : InjOn ((quad c)^[n-k]) (ball (critical k c) (‖deriv g 0‖/4)) := by
    have T := koebe_quarter G.ana G.inj
    rw [G.base] at T
    intro a u b v f
    obtain ⟨z,l,rfl⟩ := T u
    obtain ⟨y,j,rfl⟩ := T v
    exact congrArg g (G.simple l j f)
  have Y := (physical_growth ((iterate_entire c _).mono (subset_univ _)) Q J).1
  have V := dyn_add c k (n-k)
  rw [Nat.sub_add_cancel e.1] at V
  rw [critical_eq k,← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel e.1,
    ← critical_eq k,← critical_eq n] at Y
  rw [V,norm_mul]
  linarith only [Y,mul_le_mul_of_nonneg_right w
    (norm_nonneg (deriv (quad c)^[n-k] (critical k c)))]

public theorem uniform (b : 1 ≤ B) (a : 0 < A) :
    ∃ R : ℝ, 0 < R ∧ ∀ {c x : ℂ} {n k : ℕ} {d : ℝ}, c ∉ attracting →
      Shielded c n B → 0 < d → ‖critical n c‖ ≤ d^2 → Excursion c n k d →
      ‖critical n c‖ ≤ R →
      dist ((quad c)^[k] x) (critical k c) ≤ A*‖critical n c‖^2*‖dyn c k‖ →
      dist ((quad c)^[n] x) (critical n c) ≤ 2*A*‖critical n c‖^2*‖dyn c n‖ := by
  obtain ⟨M,m,H⟩ := FoldScale.uniform b
  let L := 32*A*M*Gap.price
  have l := Gap.price_pos
  have u : 0 < L := by unfold L;positivity
  refine ⟨1/(2*L^2),by positivity,?_⟩
  intro c x n k d s h p f e g w
  have r := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have G : L*‖critical n c‖ < d := by
    apply lt_of_pow_lt_pow_left₀ 2 p.le
    rw [le_div_iff₀ (by positivity)] at g
    linarith only [mul_le_mul_of_nonneg_left g r.le,f,r]
  rw [mul_assoc 2 A]
  refine through s p e (by positivity) ?_ w
  unfold L at G
  linarith only [G,mul_le_mul_of_nonneg_left (H s h).2
    (show 0 ≤ 32*A*Gap.price*‖critical n c‖ by positivity)]

end SuffixTube

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
