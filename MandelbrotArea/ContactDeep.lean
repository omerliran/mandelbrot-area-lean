module

public import MandelbrotArea.ContactLocation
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
A sufficiently deep return at the base determines a single branch for every nearby center.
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

public theorem clear_root (v : 1 ≤ K) (o : 0 < ‖critical n c‖)
    (h : ∀ i < n, 1000*K*‖critical n c‖ ≤ ‖critical i c‖) :
    ∃ y, (quad c)^[n] y = 0 ∧ ∀ z, (quad c)^[n] z = 0 →
      dist z c ≤ K * dist y c → z = y := by
  have p := one_pos.trans_le v
  have d : 0 < ‖dyn c n‖ := norm_pos_iff.mpr (dyn_before_return (fun i t e ↦ by
    have m := h i t
    rw [e,norm_zero] at m
    exact (show 0 < 1000*K*‖critical n c‖ by positivity).not_ge m))
  let r := K*‖critical n c‖/‖dyn c n‖
  have m : DeepLanding c n r (K*‖critical n c‖) :=
    ⟨by unfold r; positivity,by positivity,div_mul_cancel₀ _ d.ne',
      le_mul_of_one_le_left o.le v,fun i t ↦ by linarith only [h i t]⟩
  have k := m.injective le_rfl
  have w := m.radius
  have b : 0 < 8*r/K := by positivity
  have u : ball c (8*r/K) ⊆ ball c (64*r) := by
    apply ball_subset_ball
    exact (div_le_self (by linarith only [m.radius]) v).trans (by linarith only [m.radius])
  have l : (0:ℂ) ∈ ball ((quad c)^[n] c) ((8*r/K)*‖deriv ((quad c)^[n]) c‖/4) := by
    rw [mem_ball,dist_zero_left,← critical_eq,(state _ _ _).2.deriv]
    change ‖critical n c‖ < (8*r/K)*‖dyn c n‖/4
    unfold r
    field_simp
    linarith only [o]
  obtain ⟨y,t,e⟩ := koebe_quarter' ((iterate_entire c n).mono (subset_univ _)) (k.mono u) l
  refine ⟨y,e,fun z i f ↦ k (mem_ball.mpr ?_) (u t) (i.trans e.symm)⟩
  linarith only [(lt_div_iff₀' p).mp (mem_ball.mp t),f,m.radius]

public theorem few (L : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ q : ℕ, ∀ {a : ℂ} {R D r : ℝ} {n : ℕ},
    0 < D → 0 < r → r + 6*D ≤ R → r ≤ D*L →
    clear a R n → clear a (2*D) (n+1) →
    (∀ i < n, C * ‖critical n a‖ ≤ ‖critical i a‖) → Few a r n q := by
  obtain ⟨K,v,j⟩ := locate L
  obtain ⟨q,s⟩ := capacity L width_pos
  refine ⟨1000*K,by linarith,q,?_⟩
  intro a R D r n o u l k h w e
  obtain ⟨y,p,d⟩ := clear_root v (norm_pos_iff.mpr
    (w _ (mem_ball_self (by positivity)) n (Nat.lt_succ_self n))) e
  obtain ⟨g,f,m⟩ := moving h le_rfl p (by linarith)
  obtain ⟨I,i,t⟩ := count_contacts s o (by linarith : r+D ≤ R) (by rw [mul_comm]; exact k) h le_rfl f
  have z := ball_subset_ball (x:=a) (by linarith : r ≤ R)
  refine ⟨fun _ p ↦ h _ (z p),I,i,?_⟩
  intro b v q
  obtain ⟨Y,n',r'⟩ := Punctures.extend h (z v) le_rfl ((critical_eq _ _).symm.trans q)
  have e' := mem_ball_self (x:=a) (show 0 < R by linarith)
  have y' := d _ (n'.ends _ e') (j o l k h w n' (ball_subset_closedBall v) r' ⟨n,le_rfl,p⟩)
  exact t b v ((f.unique n' h le_rfl e' (m.trans y'.symm) (z v)).trans r')

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
