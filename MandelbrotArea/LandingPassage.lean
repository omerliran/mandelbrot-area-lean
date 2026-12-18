module

public import MandelbrotArea.BackwardUniform
public import MandelbrotArea.OrbitSlope
public import MandelbrotArea.RamifiedCriterion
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
# A pullback between successive visits with a large drop in radius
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


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}

/-- The input x itself may be the critical point. All the intermediate
points lie outside the larger disk. -/
public structure Passage (c x : ℂ) (m : ℕ) (R : ℝ) : Prop where
  pos : 0 < R
  start : ‖x‖ ≤ 10^60*R
  clear : Backward.Clear c (quad c x) m (10^60*R)
  land : ‖(quad c)^[m] (quad c x)‖ < R

public structure View (c x : ℂ) (m : ℕ) (R : ℝ) (f g : ℂ → ℂ) (v : ℂ) : Prop where
  chart : Chart c R m f g
  depth : 256*R ≤ ‖deriv f 0‖
  inner : ‖v‖ ≤ 1/64
  meet : g v = quad c x

public theorem Passage.view (h : Passage c x m R) (s : NoShort c m) :
    ∃ f g v, View c x m R f g v := by
  have a : MapsTo ((quad c)^[m]) {quad c x} (ball 0 R) := by
    rintro _ rfl
    exact mem_ball_zero_iff.mpr h.land
  obtain ⟨f,g,k,b,d⟩ := full_along h.pos
    (Backward.along h.clear h.pos s h.land (mem_singleton _)) isPreconnected_singleton a
  have y : 256*R ≤ ‖deriv f 0‖ := by linarith only [d,h.pos]
  obtain ⟨v,u,t⟩ := k.inner y b a (mem_singleton _)
  exact ⟨_,_,_,k,y,(mem_ball_zero_iff.mp u).le,t⟩

namespace View

variable (h : View c x m R f g v)
include h

public lemma mem : v ∈ Renorm.disk := mem_ball_zero_iff.mpr (by linarith only [h.inner])

public lemma root : (quad c)^[m] (g 0) = 0 :=
  (h.chart.solves _ Charts.center_mem).trans h.chart.base

public lemma guarded (p : Passage c x m R) :
    ∀ j < m, 10^60*R ≤ 4*‖(quad c)^[j] (g 0)‖ := by
  intro j b
  have w : 0 ∉ images c g j '' Renorm.disk := by
    rintro ⟨y,t,k⟩
    exact h.chart.noncritical b ⟨y,t,rfl⟩ k
  have a : Sheet (images c g j) := ⟨h.chart.string.hol _ b.le,h.chart.string.inj _ b.le⟩
  have r := (a.outside w (mem_ball_zero_iff.mp h.mem)).trans
    (mul_le_mul_of_nonneg_right (Backward.inner_stretch h.inner) dist_nonneg)
  rw [dist_zero_right,dist_zero_right,images,comp_apply,comp_apply,h.meet] at r
  exact (p.clear _ b).trans r

end View

end Landing

end
end MandelbrotArea.Periods.Ramified
