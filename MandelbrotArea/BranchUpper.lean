module

public import MandelbrotArea.BranchHarnack
public import MandelbrotArea.PreimageGap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A fixed bound at the base controls every point in the smaller parameter disk
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

open Cluster

open Preimages

public theorem gauge_travel (l : 0 ≤ L) (u : 1 ≤ B) (p : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c y x : ℂ} {R D r : ℝ} {n i : ℕ} {g Y : ℂ → ℂ},
    c ∉ attracting → 0 < D → r + 7*D ≤ R → r ≤ D*L → clear c R n → Pull c R n g →
    x ∈ closedBall c r → Near x (g x) n B → i < n → Pull c R i Y →
    ‖gauge c (g c) (Y c) n‖ ≤ A → y ∈ closedBall c r → ‖gauge y (g y) (Y y) n‖ ≤ C := by
  obtain ⟨K,b,w⟩ := floor_travel l u
  refine ⟨Real.exp (2 * Real.log (K*A+1)*L) * A,by positivity,?_⟩
  intro c y x R D r n i g Y s o a m h t v k j d e z
  have r₀ := dist_nonneg.trans (mem_closedBall.mp z)
  have a₁ := ball_subset_ball (x:=c) (by linarith : r+D ≤ R)
  have a₂ : dist c y ≤ r := by rw [dist_comm]; exact mem_closedBall.mp z
  exact (harnack (by positivity) b (show 1 < K*A+1 by linarith [mul_pos b p])
    ((gauge_analytic t d).mono a₁) (fun _ hz ↦ w s o a m h t v k j d hz)
    (by linarith only [mul_le_mul_of_nonneg_left e b.le])
    (closedBall_subset_ball (show r < r+D by linarith) z)
    (show dist c y ≤ L*(r+D-dist c y) by
      linarith only [a₂,m,mul_le_mul_of_nonneg_left a₂ l])).trans
      (mul_le_mul_of_nonneg_left e (Real.exp_pos _).le)

/-- A bound on a dynamical product at c suffices. No constraint on the
number of distinct branches meeting the diagonal is needed. -/
public theorem gauge_score (l : 0 ≤ L) (p : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c y : ℂ} {R D r : ℝ} {n : ℕ} {g : ℂ → ℂ} {H : ↑components},
    c ∉ attracting → 0 < D → r + 7*D ≤ R → r ≤ D*L → clear c R n → Pull c R n g →
    (central H).val ∈ closedBall c r → period H - 1 = n → g (central H).val = (central H).val →
    Earlier c n y → ‖gauge c (g c) y n‖ ≤ A → dist c (central H).val * jac H ≤ C := by
  obtain ⟨C,b,w⟩ := gauge_travel l le_rfl p
  refine ⟨(L+1) * gapConstant * C,by have := gap_pos; positivity,?_⟩
  rintro c y R D r n g H s o a m h t v rfl k ⟨i,j,z⟩ e
  have v' := mem_closedBall.mp v
  rw [dist_comm] at v'
  have p' : 0 < R := by linarith only [a,o,v',dist_nonneg (x:=c) (y:=(central H).val)]
  obtain ⟨Y,d,rfl⟩ := moving h j.le z p'
  have n : Near (central H).val (g (central H).val) (period H-1) 1 := by
    rw [k]; exact Near.contact _ _
  have y := w s o a m h t v n j d e v
  rw [gauge_norm,k,dist_comm (central H).val] at y
  have u : ball (central H).val D ⊆ ball c R :=
    ball_subset_ball' (by linarith only [a,o,mem_closedBall.mp v])
  have g₁ := earlier_gap H o (fun _ b ↦ h _ (u b)) (x:=Y (central H).val)
    ⟨i,j,d.ends _ (u (mem_ball_self o))⟩
  change dist _ _ * ‖dyn _ _‖^2 ≤ _ at y
  have g₂ : D * jac H ≤ gapConstant * C := by
    rw [mul_assoc] at g₁
    exact g₁.trans (mul_le_mul_of_nonneg_left y gap_pos.le)
  linarith only [mul_le_mul_of_nonneg_right (v'.trans m) (jac_pos H).le,
    mul_le_mul_of_nonneg_left g₂ l,mul_pos gap_pos b]

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
