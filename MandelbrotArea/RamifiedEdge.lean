module

public import MandelbrotArea.RamifiedSquares
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# A lower bound around the full circle, including parameters with small multipliers
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

public theorem no_small (l : 0 ≤ L) (s : c ∉ attracting) (p : 0 < D) (d : dist c x ≤ L*D)
    (h : AnalyticOnNhd ℂ f (ball x D)) (k : ∀ t ∈ ball x D, f t ≠ 0)
    (w : ∀ t ∈ ball x D, Outside t n (low L) → 1 ≤ B*‖f t‖) :
    1 ≤ B*‖f x‖ := by
  obtain ⟨o,u⟩ := low_limits l
  by_cases v : Outside x n (low L)
  · exact w x (mem_ball_self p) v
  unfold Outside at v
  push Not at v
  obtain ⟨H,_,z,i,j⟩ := v
  have m := fits s l p d i j
  have y : closedBall (0:ℂ) (2*low L) ⊆ disk := closedBall_subset_ball (by linarith)
  have r : AnalyticOnNhd ℂ (f ∘ Dirichlet.g H) (closedBall 0 (2*low L)) :=
    fun t v ↦ (h _ (m v)).comp
      ((show AnalyticOnNhd ℂ (Dirichlet.g H) disk from (inverseBranch (central H)).analytic) t (y v))
  rw [← j]
  refine minimum (x := z) (f := f ∘ Dirichlet.g H) (by positivity) r
    (fun t v ↦ k _ (m v)) ?_ (mem_closedBall_zero_iff.mpr (show ‖z‖ ≤ 2*low L by linarith))
  intro t v
  have b := sphere_subset_closedBall v
  exact w _ (m b) (outside_boundary (ε := low L) H (y b) (by
    rw [mem_sphere,dist_zero_right] at v
    linarith only [v,o]) _)

public theorem edge (h : Lift (param a d) g n) (l : 0 ≤ L)
    (s : c ∉ attracting) (near : ∀ x : ℂ, ‖x‖ = 3 → dist c (param a d x) ≤ L*‖d‖)
    (p : 0 < n) (m : d ≠ 0) (k : 1 ≤ K)
    (e : ∀ x ∈ band, comparable (param a d x) (g x) n K)
    (w : ‖u‖ = 3) : 1 ≤ 10^60*K/low L * ‖slope (param a d) g n u‖ := by
  obtain ⟨l',b⟩ := low_limits l
  obtain ⟨y,r,j,v⟩ := section_at a w m
  have t : AnalyticOnNhd ℂ (slope (param a d) g n ∘ y) (ball (param a d u) ‖d‖) :=
    fun x z ↦ (h.slope_ana _ _ (zone_in (band_zone (v _ z).1))).comp (r _ z)
  rw [← j]
  refine no_small (f := slope (param a d) g n ∘ y) (n := n)
    l s (norm_pos_iff.mpr m) (near u w) t
    (fun x z ↦ h.reg _ (band_zone (v x z).1)) ?_
  intro x z q
  obtain ⟨u',x'⟩ := v x z
  have o := band_zone u'
  exact (e _ u').outside k l' (by linarith) (by rwa [x']) p
    (h.ends _ (zone_in o)) (h.start o p)

end
end MandelbrotArea.Periods.Ramified
