module

public import MandelbrotArea.MovingCluster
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
# Uniform control at a contact using only one moving preimage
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

namespace Marked
open Carve

@[expose] public def windowRadius (R : ℝ) := innerRadius R / 4 / 10^13

public lemma window_pos (p : 0 < R) : 0 < windowRadius R := by
  unfold windowRadius
  have := inner_pos p
  positivity

public lemma window_le (p : 0 < R) : windowRadius R ≤ innerRadius R := by
  unfold windowRadius
  linarith only [inner_pos p]

public lemma window_sub (p : 0 < R) : ball a (windowRadius R) ⊆ ball a R :=
  (ball_subset_ball (window_le p)).trans (inner_sub p)

namespace Based
variable (h : Based a R n g)
include h

public theorem region (q : IsolatedGroup a g j n) :
    ∃ L, Region a (innerRadius R) g j n (radius g j) L := by
  have d (z) (m : z ∈ ball a R) := sub_ne_zero.mpr (h.sep q.index z m).symm
  have k : AnalyticOnNhd ℂ (Graphs.relative id (post g j) g) (ball a R) :=
    fun z m ↦ (analyticAt_id.sub (h.hol q.index _ m)).div
      ((h.pull.ana _ m).sub (h.hol q.index _ m)) (d _ m)
  obtain ⟨L,v,_,e⟩ := k.exists_log (fun z m ↦ div_ne_zero
    (sub_ne_zero.mpr (h.off q.index z m).symm) (d _ m))
  have l (z) (m : z ∈ ball a R) : z-post g j z = Complex.exp (L z) * (g z-post g j z) := by
    rw [← e z m,Graphs.relative,id_eq,div_mul_cancel₀ _ (d _ m)]
  have b := inner_sub (a:=a) h.pos
  refine ⟨L,inner_pos h.pos,first_hit h.pull (mem_ball_self h.pos) h.base,h.pull.ana.mono b,
    fun _ m ↦ h.param_size (b m),?_,fun _ ↦ h.grouped q,v.mono b,?_,?_⟩
  · intro z m
    apply ContinuousAt.continuousWithinAt
    exact ((h.hol q.index _ (b m)).continuousAt.dist
      (h.pull.ana _ (b m)).continuousAt).sqrt
  · intro z m
    have t := congrArg norm (l z (b m))
    rw [norm_mul,← dist_eq_norm,← dist_eq_norm,dist_comm z,dist_comm (g z)] at t
    rw [radius_sq,← t]
    exact (offset _ _ _).symm
  intro z m
  have t : z-g z = (Complex.exp (L z)-1)*(g z-post g j z) := by
    rw [sub_mul,← l z (b m),one_mul,sub_sub_sub_cancel_right]
  rw [dist_eq_norm,t,norm_mul,← dist_eq_norm (g z),radius_sq,dist_comm (g z)]

public theorem control (m : x ∈ ball a (windowRadius R)) (l : i < n) :
    8 * dist x (g x) < dist (g x) (post g i x) := by
  have y := ball_subset_ball (window_le h.pos) m
  rcases h.choice (by omega) with ⟨j,t⟩|t
  · obtain ⟨L,q⟩ := h.region t
    linarith only [q.narrow h.base x m,h.all_marks t y l,dist_nonneg (x:=x) (y:=g x)]
  exact t _ y _ l

public theorem unique (m : x ∈ ball a (windowRadius R)) (w : g x = x) : a = x := by
  have b := window_sub (a:=a) h.pos
  have s : Sublevel.Route (ball a (windowRadius R)) n g := by
    refine ⟨isOpen_ball,(convex_ball _ _).isPreconnected,h.pull.ana.mono b,
      fun _ t ↦ h.pull.ends _ (b t),fun _ t ↦ h.param_size (b t),?_⟩
    rintro (_|i) p l z t
    · omega
    rw [← dist_eq_norm,← dist_eq_norm]
    change 2 * dist z (g z) < dist (g z) (post g i z)
    linarith only [h.control t l,dist_nonneg (x:=z) (y:=g z)]
  exact s.unique (mem_ball_self (window_pos h.pos)) m h.base w

end Based

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
