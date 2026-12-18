module

public import MandelbrotArea.RescaleCrossingReturn
public import MandelbrotArea.DerivativeCoverage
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
# Failure of coverage forces diverging derivatives at every complementary preimage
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

/-- Centers of sufficiently large period all have large normalized
multiplier derivatives when coverage fails. -/
public lemma late_center (f : ¬Ample c) (p : 0 < M) :
    ∀ᶠ n : ℕ in atTop, ∀ {a : ℂ} {l : ℕ}, n ≤ l → FirstHit a l →
      M < dist a c * ‖centerDerivative a l‖ := by
  have y : {G : ↑components | score c G ≤ M^2}.Finite :=
    Classical.byContradiction fun h ↦ f (infinite_scores (pow_pos p 2) h)
  have e := (y.eventually_all (p:=fun G n ↦ period G < n)).mpr
    (fun G _ ↦ eventually_gt_atTop (period G))
  filter_upwards [e] with n h
  intro a l v x
  obtain ⟨G,rfl,t⟩ := Sublevel.exact_center x
  by_contra! w
  have u : score c G ≤ M^2 := by
    rw [score,jac,t,Nat.add_sub_cancel,dist_comm]
    exact pow_le_pow_left₀ (by positivity) w 2
  have := h G u
  omega

public theorem unbounded (s : c ∉ attracting) (f : ¬Ample c)
    (p : 0 < δ) (d : 1 ≤ A) (b : 1 ≤ B) (k : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ {a x : ℂ} {i j : ℕ} {R : ℝ} {W : ℂ → ℂ},
      0 < R → clear c R (n+1) → (1+δ)*dist a c ≤ R →
      i ≤ n → j ≤ n → (∀ y ∈ zeros c n, ‖critical i c‖^2 ≤ B * dist y c) →
      (quad c)^[i] x = 0 → Tracks c x i A →
      Pull c R (j+1) W → W a = critical i a → K < ‖mulAt c (W c) (j+1)‖ := by
  obtain ⟨T,t,g⟩ := initial_comparison p b
  obtain ⟨M,o,v⟩ := crossed p d b k t
  filter_upwards [late_center f o] with n u
  intro a x i j R W y h z l m r w L F e
  have D : dist a c < R := lt_of_not_ge fun q ↦ by
    have G := mul_pos p (y.trans_le q)
    linarith only [z,q,G]
  by_contra! H
  obtain ⟨P,_⟩ := g s y h z l m r F e
  obtain ⟨X,U⟩ := v s y h z l m r w L F ⟨F.ends _ (mem_ball_self y),P,H⟩ e
  have V : n ≤ i+(j+1) := by
    by_contra! Q
    exact h a (mem_ball.mpr D) _ (by omega : i+(j+1) < n+1) X.hit
  exact (u V X).not_ge ((mul_le_mul_of_nonneg_right D.le (norm_nonneg _)).trans U)

public theorem crossing_coverage (s : c ∉ attracting)
    (p : 0 < δ) (d : 1 ≤ A) (b : 1 ≤ B) (k : 0 < K)
    (h : ∃ᶠ n in atTop, ∃ (a x : ℂ) (i j : ℕ) (R : ℝ) (W : ℂ → ℂ),
      0 < R ∧ clear c R (n+1) ∧ (1+δ)*dist a c ≤ R ∧ i ≤ n ∧ j ≤ n ∧
      (∀ y ∈ zeros c n, ‖critical i c‖^2 ≤ B * dist y c) ∧
      (quad c)^[i] x = 0 ∧ Tracks c x i A ∧ Pull c R (j+1) W ∧ W a = critical i a ∧
      ‖mulAt c (W c) (j+1)‖ ≤ K) : Ample c := by
  by_contra f
  obtain ⟨_,⟨_,_,_,_,_,_,y,u,z,l,m,r,w,L,F,e,v⟩,g⟩ :=
    (h.and_eventually (unbounded s f p d b k)).exists
  exact (g y u z l m r w L F e).not_ge v

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
