module

public import MandelbrotArea.ContactCount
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
Every contacting branch comes close to the critical value on the scale of the nearest dynamical preimage.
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

public lemma ratio_omits (v : ball a D ⊆ ball a R) (w : clear a D (n+1))
    (l : i ≤ n) (u : Pull a R i g) (t : Pull a R n Y)
    (e : ∀ z ∈ ball a R, Y z ≠ g z) :
    Omits (Graphs.relative id g Y) a D := by
  have f (x) (p : x ∈ ball a D) := sub_ne_zero.mpr (e _ (v p))
  refine ⟨fun x p ↦ (analyticAt_id.sub (u.ana x (v p))).div
    ((t.ana x (v p)).sub (u.ana x (v p))) (f x p),?_,?_⟩
  · intro x p
    refine div_ne_zero (sub_ne_zero.mpr ?_) (f x p)
    exact fun d ↦ w _ p _ (Nat.lt_succ_of_le l) (zero u (v p) d.symm)
  intro x p d
  apply w _ p _ (Nat.lt_succ_self _)
  exact zero t (v p) (sub_left_inj.mp ((div_eq_one_iff_eq (f _ p)).mp d)).symm

public theorem locate (L : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {a x z : ℂ} {R D r : ℝ} {n : ℕ} {Y : ℂ → ℂ},
    0 < D → r + 6*D ≤ R → r ≤ D*L →
    clear a R n → clear a (2*D) (n+1) → Pull a R n Y →
    x ∈ closedBall a r → Y x = x → z ∈ zeros a n →
    dist (Y a) a ≤ K * dist z a := by
  obtain ⟨q,s⟩ := capacity (L+5) width_pos
  obtain ⟨K,b,j⟩ := FewHits.lower (q+q) L
  refine ⟨K+1,by linarith,?_⟩
  rintro a x z R D r n Y o k v h w t m y ⟨i,l,f⟩
  have p : 0 < R := by linarith only [o,k,mem_closedBall.mp m,dist_nonneg (x:=x) (y:=a)]
  obtain ⟨g,u,rfl⟩ := moving h l f p
  by_cases d : Y a = g a
  · rw [d]; exact le_mul_of_one_le_left dist_nonneg (by linarith)
  have e := t.distinct u h le_rfl l p d
  have m₁ := ratio_hits s o (r:=r+5*D) (by linarith) (by linarith) h l u t e
  have m₂ := ratio_omits (ball_subset_ball (by
    linarith only [o,k,mem_closedBall.mp m,dist_nonneg (x:=x) (y:=a)])) w l u t e
  have xR : x ∈ ball a R := mem_ball.mpr (by linarith only [mem_closedBall.mp m,k,o])
  have m₃ : Graphs.relative id g Y x = 1 := by
    rw [Graphs.relative,id_eq,div_eq_one_iff_eq (sub_ne_zero.mpr (e x xR)),y]
  have l := j m₁ m₂ o le_rfl v m m₃
  rw [Graphs.relative,id_eq,norm_div,← mul_div_assoc,le_div_iff₀
    (norm_pos_iff.mpr (sub_ne_zero.mpr d)),one_mul,← dist_eq_norm,← dist_eq_norm,
    dist_comm a] at l
  linarith only [l,dist_triangle (Y a) (g a) a]

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
