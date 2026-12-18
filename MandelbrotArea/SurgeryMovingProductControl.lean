module

public import MandelbrotArea.SurgeryMovingProductTransport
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
# Branch costs measured at the actual displacement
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

@[expose] public def weight (c : ℂ) (i j : ℕ) :=
  ‖deriv ((quad c)^[j]) (critical (i+1) c)‖

@[expose] public def Budget (c : ℂ) (i j : ℕ) (d A : ℝ) :=
  ∀ k l, k+l < j → d * weight c i j ≤ A * (‖critical l c‖^2 * ‖dyn c k‖)

public lemma weight_pos (s : c ∉ attracting) (i j : ℕ) : 0 < weight c i j := by
  have d := (no_short_of_out s (j+(i+1))).nonzero
  rw [dyn_add] at d
  exact norm_pos_iff.mpr (left_ne_zero_of_mul d)

public lemma weight_eq (c : ℂ) (i j : ℕ) :
    weight c i j * ‖dyn c (i+1)‖ = ‖dyn c (i+1+j)‖ := by
  rw [add_comm (i+1),dyn_add c (i+1) j,norm_mul]
  rfl

public theorem control (p : 0 < δ) (b : 1 ≤ B) (t : 0 < A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c a : ℂ} {R : ℝ} {i j n : ℕ} {W : ℂ → ℂ},
      ReturnAt c a R δ B i j n W →
      Budget c i j (dist (follow W c) (critical (i+1) c)) A →
      ‖mulAt c (W c) (j+1)‖ ≤ 2*‖W c‖*C*weight c i j := by
  obtain ⟨q,g⟩ := PrefixPacking.shift p b
  let H := 2*(1+2/(δ/2))
  obtain ⟨C,_,r,_,v⟩ := transport H (radiusLog_nonneg H q) (one_div_pos.mpr t)
  refine ⟨C,r,?_⟩
  intro c a R i j n W u f
  obtain ⟨r,w,y⟩ := g u
  have d (k l) (z : k+l<j) :
      1/A * dist (follow W c) (critical (i+1) c) * weight c i j ≤
        ‖critical l c‖^2 * ‖dyn c k‖ := by
    rw [mul_assoc,one_div,inv_mul_le_iff₀ t]
    exact f k l z
  have h := v (p:=w.meeting (half_pos p)) rfl (InnerBridge.complete y) (apart w)
    (weight_pos u.outside i j) d rfl
  rw [derivative_start,mul_assoc (2*‖W c‖)]
  exact mul_le_mul_of_nonneg_left h.1 (by positivity)

end MovingProduct

end
end MandelbrotArea.Periods.Surgery
