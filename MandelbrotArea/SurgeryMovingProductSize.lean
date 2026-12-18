module

public import MandelbrotArea.SurgeryMovingProductControl
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# The scale factors in the complementary derivative estimate
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace MovingProduct

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking

public theorem size (p : 0 < δ) (b : 1 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c a : ℂ} {R : ℝ} {i j n : ℕ} {W : ℂ → ℂ},
      ReturnAt c a R δ B i j n W →
      ‖W c‖ ≤ K*‖critical i c‖ ∧
      dist (follow W c) (critical (i+1) c) ≤ K*‖critical i c‖^2 := by
  obtain ⟨K,k,h⟩ := ShiftBridge.inside p b
  refine ⟨K+1,by linarith only [k],?_⟩
  intro c a R i j n W u
  have v : dist c (follow W c) ≤ K * dist c (critical (i+1) c) :=
    (h u).bound c (mem_ball_self (add_pos (u.meeting p).pos (u.meeting p).core.pos))
  have d := dist_triangle_left (follow W c) (critical (i+1) c) c
  rw [dist_comm c (critical _ _),Gap.square_distance,dist_comm c,follow_dist] at v d
  refine ⟨?_,by linarith only [d,v]⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact v.trans (mul_le_mul_of_nonneg_right (by nlinarith only [k]) (sq_nonneg _))

public lemma Budget.adjust (d₀ : Budget c i j d A) (l : 0 < K) (g : r ≤ K*d) :
    Budget c i j r (K*A) := by
  intro x y v
  have h : 0 ≤ weight c i j := norm_nonneg _
  exact (mul_le_mul_of_nonneg_right g h).trans (by
    rw [mul_assoc,mul_assoc K]
    exact mul_le_mul_of_nonneg_left (d₀ x y v) l.le)

public theorem multiplier (p : 0 < δ) (b : 1 ≤ B) (t : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c a : ℂ} {R : ℝ} {i j n : ℕ} {W : ℂ → ℂ},
      ReturnAt c a R δ B i j n W → Budget c i j (‖critical i c‖^2) A →
      ‖mulAt c (W c) (j+1)‖ ≤ C*(‖critical i c‖*weight c i j) := by
  obtain ⟨K,k,h⟩ := size p b
  have o := one_pos.trans_le k
  obtain ⟨C,a,g⟩ := control p b (mul_pos o t)
  refine ⟨2*K*C,by positivity,?_⟩
  intro c a R i j n W u f
  obtain ⟨l,v⟩ := h u
  refine (g u (f.adjust o v)).trans ?_
  have Y := weight_pos u.outside i j
  linarith only [mul_le_mul_of_nonneg_right l (mul_nonneg (by positivity : 0 ≤ C) Y.le)]

end MovingProduct

end
end MandelbrotArea.Periods.Surgery
