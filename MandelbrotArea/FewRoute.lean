module

public import MandelbrotArea.QuietBounds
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
A period-independent orbit estimate for disks with boundedly many centers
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

public theorem Few.endpoint (s : Few b R n q) (h : Basis b R n g Y) (e : g a = a)
    (f : Frame (quiet b R n g Y) b R) (d : Core b R r D L) (p : a ∈ closedBall b r) (v : c ∈ closedBall b r)
    (k : ∀ Z ∈ quiet b R n g Y, Z ≠ 0 → 1 ≤ ‖Z c‖) :
    EndPoint (quiet b R n g Y) (coord g Y id) b R r (D/2) (reserve (2*L+2) q) := by
  have u : closedBall b r ⊆ closedBall b (r+D/2) :=
    closedBall_subset_closedBall (by linarith only [d.pos])
  refine ⟨(h.finite (d.inside p)).subset (fun _ y ↦ y.1),f,h.chart analyticOnNhd_id,reserve_one _ _,
    fun t w ↦ s.upper h e f d.half p w,?_,fun t w Z j l ↦
      s.guard h e d.half p w v j l (k Z j l)⟩
  intro t w z m
  have o : z ∈ closedBall b (r+D/2) := by
    rw [mem_closedBall]
    linarith only [dist_triangle z t b,mem_closedBall.mp w,
      mem_ball.mp (safe_sub (half_pos d.pos) m)]
  exact (s.upper h e f d.grow (u p) o).trans (by nlinarith only [reserve_one (2*L+2) q])

public theorem few_floor (L : ℝ) (q : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {b a c : ℂ} {R r D : ℝ} {n : ℕ}, Core b R r D L → Few b R n q → critical n a = 0 →
    a ∈ closedBall b r → c ∈ closedBall b r →
    ∀ i < n, 1 ≤ C * ‖critical i c‖ * ‖dyn c n‖ := by
  obtain ⟨m,l,j⟩ := start_exists (reserve (2*L+2) q)
  refine ⟨fee q (m+count m (2*L+2)) (length m (count m (2*L+2))),fee_pos _ _ _,?_⟩
  intro b a c R r D n d s hit p v i u
  obtain ⟨g,r,e⟩ := Punctures.extend s.free (d.inside p) le_rfl
    (show (quad a)^[n] a = 0 by rw [← critical_eq,hit])
  obtain ⟨Y,h,f,k⟩ := quiet_basis s.free (d.inside v) (Nat.zero_le i |>.trans_lt u)
    (d.inside p) r e
  have w := (s.endpoint h e f d p v k).route d.half p
    (by rw [coord,id_eq,e,sub_self,zero_div]) v l j
  exact (at_depth s.free (d.inside v) r).floor (s.labels h (d.inside v) (d.inside p) e) w
    (by rw [coord,id_eq,mul_div_cancel₀ _ (h.sub (d.inside v)),add_sub_cancel]) u

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
