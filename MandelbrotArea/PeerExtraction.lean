module

public import MandelbrotArea.PeerWindow
public import MandelbrotArea.ShapeRadial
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
import Ray.Misc.Complex
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
All the scaled area limits hold with clearance only at strictly smaller periods.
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
namespace Peers
variable {h F : ℂ → ℂ} {d M T : ℝ}

public lemma select (H : ↑components) (R : ℝ) :
    ∃ r : ℝ, ∀ B : ℝ, 0 < B → clear (central H).val R (period H-1) →
      buffer (8*B) ≤ R*jac H → Shape.Window H r ∧ B ≤ r*jac H := by
  let a := (central H).val
  let n := period H-1
  have k : ∃ d : ℝ, d ≤ R ∧ (∀ x ∈ ball a d, critical n x = 0 → x = a) ∧
      (R = d ∨ ∃ z, z ≠ a ∧ critical n z = 0 ∧ dist z a = d) := by
    by_cases w : ∃ z ∈ ball a R, z ≠ a ∧ critical n z = 0
    · obtain ⟨z,l,e,y⟩ := w
      obtain ⟨x,p,b,t,m⟩ := closest e y
      exact ⟨_,b.trans (mem_ball.mp l).le,m,.inr ⟨x,dist_pos.mp p,t,rfl⟩⟩
    refine ⟨R,le_rfl,fun x hx e ↦ ?_,.inl rfl⟩
    exact Classical.byContradiction fun u ↦ w ⟨x,hx,u,e⟩
  obtain ⟨d,y,h,b⟩ := k
  refine ⟨d/8,?_⟩
  intro B o w u
  have l : 0 < 8*B := by positivity
  have j := (buffer_large l).trans_le u
  have p := pos_of_mul_pos_left (l.trans j) (jac_pos H).le
  have v : 8*B ≤ d*jac H := by
    rcases b with r|⟨z,e,t,f⟩
    · rw [← r]; exact j.le
    rw [← f]
    exact le_of_not_gt fun s ↦ e (same_period l p w u s.le t)
  have m := pos_of_mul_pos_left (l.trans_le v) (jac_pos H).le
  refine ⟨?_,by linarith only [v]⟩
  rw [Shape.Window,mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0)]
  exact ⟨mem_ball_self m,fun _ t ↦ w _ (ball_subset_ball y t),(central_hit H).hit,h⟩

variable {ι : Type*} {l : Filter ι} {U : ι → ↑components} {radii : ι → ℝ}

public theorem extract (v : ∀ᶠ i in l, clear (central (U i)).val (radii i) (period (U i)-1))
    (h : Tendsto (fun i ↦ radii i * jac (U i)) l atTop) :
    ∃ r : ι → ℝ, (∀ᶠ i in l, Shape.Window (U i) (r i)) ∧
      Tendsto (fun i ↦ r i * jac (U i)) l atTop := by
  choose r k using fun i ↦ select (U i) (radii i)
  refine ⟨r,?_,tendsto_atTop.2 fun A ↦ ?_⟩
  · filter_upwards [v,h.eventually (eventually_ge_atTop (buffer (8*1)))] with i p b
    exact (k _ 1 one_pos p b).1
  filter_upwards [v,h.eventually (eventually_ge_atTop (buffer (8*max 1 A)))] with i p b
  exact (le_max_right _ _).trans (k _ _ (one_pos.trans_le (le_max_left _ _)) p b).2

public theorem area_limit (v : ∀ᶠ i in l, clear (central (U i)).val (radii i) (period (U i)-1))
    (h : Tendsto (fun i ↦ radii i * jac (U i)) l atTop) :
    Tendsto (fun i ↦ jac (U i)^2 * volume.real (U i).val) l (𝓝 (3*π/2)) := by
  obtain ⟨r,s,d⟩ := extract v h
  exact Shape.area_limit s d

public theorem radial [l.IsCountablyGenerated] [l.NeBot]
    (v : ∀ᶠ i in l, clear (central (U i)).val (radii i) (period (U i)-1))
    (h : Tendsto (fun i ↦ radii i * jac (U i)) l atTop) :
    TendstoUniformlyOn (fun i ↦ Shape.localAtom (U i)) scaledRadial l {w : ℂ | ‖w‖ = 1} ∧
    HasSum (fun k ↦ -2 * ((limUnder l (fun i ↦ Shape.mass (U i) k) : ℝ) : ℂ)) Shape.radialTotal := by
  obtain ⟨r,s,d⟩ := extract v h
  exact ⟨Shape.uniform_atoms s d,Shape.total_from_centers s d⟩

end Peers

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
