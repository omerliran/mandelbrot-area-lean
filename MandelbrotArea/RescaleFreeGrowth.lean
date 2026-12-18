module

public import MandelbrotArea.RescaleFreeCrossing
public import MandelbrotArea.RescaleCrossingGrowth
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
# Growth forced solely by a small prefix value and a fixed change in center distance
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

public theorem free_unbounded (s : c ∉ attracting) (f : ¬Ample c)
    (p : 0 < δ) (b : 1 ≤ B) (k : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ {a : ℂ} {i j : ℕ} {R : ℝ} {W : ℂ → ℂ},
      0 < R → clear c R (n+1) → (1+δ)*dist a c ≤ R →
      i ≤ n → j ≤ n → (∀ y ∈ zeros c n, ‖critical i c‖^2 ≤ B * dist y c) →
      Pull c R (j+1) W → W a = critical i a → K < ‖mulAt c (W c) (j+1)‖ := by
  obtain ⟨T,t,g⟩ := initial_comparison p b
  obtain ⟨M,o,v⟩ := free_crossed p b k t
  filter_upwards [late_center f o] with n u
  intro a i j R W y h z l m r F e
  have D : dist a c < R := lt_of_not_ge fun q ↦ by
    have G := mul_pos p (y.trans_le q)
    linarith only [z,q,G]
  by_contra! H
  obtain ⟨P,_⟩ := g s y h z l m r F e
  obtain ⟨X,U⟩ := v s y h z l m r F ⟨F.ends _ (mem_ball_self y),P,H⟩ e
  have V : n ≤ i+(j+1) := by
    by_contra! Q
    exact h a (mem_ball.mpr D) _ (by omega : i+(j+1) < n+1) X.hit
  exact (u V X).not_ge ((mul_le_mul_of_nonneg_right D.le (norm_nonneg _)).trans U)

public theorem free_coverage (s : c ∉ attracting)
    (p : 0 < δ) (b : 1 ≤ B) (k : 0 < K)
    (h : ∃ᶠ n in atTop, ∃ (a : ℂ) (i j : ℕ) (R : ℝ) (W : ℂ → ℂ),
      0 < R ∧ clear c R (n+1) ∧ (1+δ)*dist a c ≤ R ∧ i ≤ n ∧ j ≤ n ∧
      (∀ y ∈ zeros c n, ‖critical i c‖^2 ≤ B * dist y c) ∧
      Pull c R (j+1) W ∧ W a = critical i a ∧
      ‖mulAt c (W c) (j+1)‖ ≤ K) : Ample c := by
  by_contra f
  obtain ⟨_,⟨_,_,_,_,_,y,u,z,l,m,r,F,e,v⟩,g⟩ :=
    (h.and_eventually (free_unbounded s f p b k)).exists
  exact (g y u z l m r F e).not_ge v

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
