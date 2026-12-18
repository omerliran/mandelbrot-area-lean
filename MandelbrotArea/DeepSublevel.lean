module

public import MandelbrotArea.ClosestRoot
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
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
A deep return on the full derivative sublevel component forces a unique simple zero.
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

namespace Sublevel
variable {U V : Set ℂ} {a b u : ℂ} {D K ε η : ℝ} {F G : ℂ → ℂ}

open Schottky
variable {T : ℝ}

public lemma Depth.continuous (h : Depth x n T) :
    ContinuousAt (fun y ↦ radius y n T) x :=
  continuousAt_const.div ((dyn_analytic x n).continuousAt.norm.pow 2)
    (pow_ne_zero 2 h.nonzero.ne')

public theorem routed (o : IsOpen U) (k : IsPreconnected U) (v : 0 < n)
    (h : ∀ x ∈ U, Depth x n T) :
    ∃ g : ℂ → ℂ, Route U n g ∧ ∀ x ∈ U, critical n x = 0 → g x = x := by
  choose! g m e using fun x (u : x ∈ U) ↦ (h x u).root_exists
  refine ⟨g,⟨o,k,?_,e,fun x u ↦ (h x u).small v,?_⟩,?_⟩
  · intro x hx
    obtain ⟨r,d,s⟩ := Metric.isOpen_iff.mp o x hx
    have a : clear x r n := fun y p ↦ (h _ (s p)).free
    obtain ⟨f,b,q⟩ := moving a le_rfl (e x hx) d
    have z := b.ana _ (mem_ball_self d)
    apply z.congr
    have w : dist (f x) x < radius x n T := by rw [q]; exact m x hx
    filter_upwards [ball_mem_nhds x d,
      ((z.continuousAt.dist continuousAt_id).eventually_lt (h _ hx).continuous w)] with y hy l
    exact (h _ (s hy)).inj l (m y (s hy)) ((b.ends y hy).trans (e _ (s hy)).symm)
  · rintro (_|i) d l x hx
    · omega
    exact (h _ hx).gaps (m _ hx) l
  intro x hx u
  rw [critical_eq] at u
  exact (h x hx).inj (m x hx) (mem_ball_self (h x hx).landing.radius) ((e x hx).trans u.symm)

public theorem isolation (o : 0 < L) (h : ∀ x ∈ piece c (n+1) L, Depth x n T) :
    isolated c n L := by
  refine ⟨fun x u ↦ (h _ u).free,?_⟩
  rcases n.eq_zero_or_pos with v|v
  · subst n
    exact fun x b y d ↦ (show x = 0 from b.2).trans (show y = 0 from d.2).symm
  obtain ⟨g,p,z⟩ := routed (region c (Nat.succ_pos _) o).op
    isPreconnected_connectedComponentIn v h
  exact fun _ b _ d ↦ p.unique b.1 d.1 (z _ b.1 b.2) (z _ d.1 d.2)

public theorem deep_coverage (a : 0 < A)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧
      ∀ x ∈ piece c (n+1) (32*A), ∀ i < n,
        1000*(64*A+1) ≤ ‖critical i x‖ * ‖dyn x n‖) : Ample c := by
  apply coverage a
  apply h.mono
  rintro n ⟨m,d⟩
  refine ⟨m,isolation (T:=64*A+1) (by positivity) fun x t ↦
    ⟨by linarith only [a],?_,d x t⟩⟩
  linarith only [piece_lt t]

end Sublevel

end
end MandelbrotArea.Periods.Renorm.Visits
