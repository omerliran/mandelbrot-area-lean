module

public import MandelbrotArea.FirstCluster
public import MandelbrotArea.ClusterWindow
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
# The selected group persists on a disk independent of its depth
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
variable {a u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Marked
open Carve

@[expose] public def radius (g : ℂ → ℂ) (j : ℕ) (z : ℂ) :=
  Real.sqrt (dist (post g j z) (g z))

public lemma radius_sq (g : ℂ → ℂ) (j : ℕ) (z : ℂ) :
    radius g j z^2 = dist (post g j z) (g z) := Real.sq_sqrt dist_nonneg

namespace Based
variable (h : Based a R n g) (b : IsolatedGroup a g j n)
include h b

public lemma farther (m : x ∈ ball a (innerRadius R)) (l : i < n)
    (u : 10^190 * dist (post g j a) a ≤ dist (post g i a) a) :
    10^154 * radius g j x ^ 2 ≤ dist (post g i x) (g x) := by
  have k : j ≠ i := by
    rintro rfl
    have t := dist_pos.mpr (h.off l _ (mem_ball_self h.pos))
    linarith only [u,t]
  have d := tiny_relative h.pos (h.compare b.index l k) (by rwa [h.base]) (h.sep l) m
  rw [radius_sq]
  linarith only [d,dist_nonneg (x:=post g j x) (y:=g x)]

public lemma nearer (m : x ∈ ball a (innerRadius R)) (l : i < n)
    (u : 10^190 * dist (post g i a) (post g j a) ≤ dist (post g j a) a) :
    10^24 * dist (post g i x) (post g j x) ≤ radius g j x ^ 2 := by
  by_cases k : i = j
  · subst j
    rw [dist_self,mul_zero]
    exact sq_nonneg _
  have d := tiny_relative h.pos (h.compare_small l b.index k) (by rw [h.base,dist_comm a]; exact u)
    (fun z e ↦ (h.sep b.index z e).symm) m
  rw [dist_comm (g x)] at d
  rw [radius_sq]
  linarith only [d,dist_nonneg (x:=post g i x) (y:=post g j x)]

public theorem grouped (m : x ∈ ball a (innerRadius R)) :
    Grouped x (g x) j n (radius g j x) := by
  have y := inner_sub h.pos m
  refine ⟨Real.sqrt_pos.mpr (dist_pos.mpr (h.sep b.index x y)),b.index,h.pull.ends x y,
    (radius_sq g j x).symm,fun i l ↦ h.farther b m (l.trans b.index) (b.earlier _ l),?_⟩
  intro i l
  exact (b.split i l).imp (h.nearer b m l) (h.farther b m l)

public lemma all_marks (m : x ∈ ball a (innerRadius R)) (l : i < n) :
    radius g j x^2 ≤ 2 * dist (g x) (post g i x) := by
  rcases b.split i l with q|q
  · have v := h.nearer b m l q
    rw [radius_sq] at v ⊢
    have t := dist_triangle (post g j x) (post g i x) (g x)
    rw [dist_comm (post g j x) (post g i x),dist_comm (post g i x) (g x)] at t
    linarith only [v,t,dist_nonneg (x:=g x) (y:=post g i x)]
  have v := h.farther b m l q
  rw [dist_comm (g x)]
  linarith only [v,sq_nonneg (radius g j x)]

end Based

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
