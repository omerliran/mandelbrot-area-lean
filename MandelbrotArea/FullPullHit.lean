module

public import MandelbrotArea.FullPullWidths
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
# Stopping at the first critical value over a larger disk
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
namespace FullPull
variable {S : Set ℂ}

variable {d : ℝ}

/-- The branch over the disk of radius d at depth i contains both the
current trace and the critical value. -/
public structure Stop (c : ℂ) (S : Set ℂ) (n i : ℕ) (d : ℝ) (g : ℂ → ℂ) : Prop where
  le : i ≤ n
  chart : Chart c d i (linear d) g
  covers : trace c S n i ⊆ g '' disk
  hit : c ∈ g '' disk

public theorem stop (a : Contraction.First c R τ n S) (b : R ≤ d) :
    ∃ i g, Stop c S n i d g := by
  by_contra! e
  have p : 0 < d := a.pos.trans_le b
  have f (j : ℕ) (l : j ≤ n) :
      ∃ g, Chart c d j (linear d) g ∧ trace c S n j ⊆ g '' disk := by
    induction j with
    | zero =>
      refine ⟨linear d,(initial c p).1,?_⟩
      rw [trace,Nat.sub_zero]
      exact a.wide.2.2.1.image_subset.trans ((ball_subset_ball b).trans (initial c p).2)
    | succ j ih =>
      obtain ⟨g,h,t⟩ := ih (by omega)
      exact h.lift (fun y ↦ e j g ⟨by omega,h,t,y⟩)
        (Carve.connected a _) ((steps l).mono_right t)
  obtain ⟨g,h,t⟩ := f n le_rfl
  exact e n g ⟨le_rfl,h,t,t ⟨c,a.wide.2.1,by simp⟩⟩

namespace Stop
variable (st : Stop c S n i d g)
include st

public lemma position (a : Contraction.First c R τ n S) (b : R ≤ d) :
    ‖critical i c‖ < d := by
  obtain ⟨v,m,e⟩ := st.hit
  rw [st.chart.critical_value m e]
  exact mem_ball_zero_iff.mp (maps (a.pos.trans_le b) m)

public lemma near (a : Contraction.First c R τ n S) (b : R ≤ d)
    (p : x ∈ trace c S n i) :
    ∃ v ∈ disk, g v = x ∧ d * ‖v‖ < R := by
  obtain ⟨v,m,e⟩ := st.covers p
  have h := mem_ball_zero_iff.mp (lands a st.le p)
  rw [← e,st.chart.solves _ m,norm_linear (a.pos.trans_le b)] at h
  exact ⟨v,m,e,h⟩

public theorem central (a : Contraction.First c R τ n S) (b : R ≤ d)
    (l : 0 ≤ r) (u : r < 1) (m : R ≤ d*r) (p : ‖critical i c‖ ≤ d*r) :
    Interior c i (insert c (trace c S n i)) d r g := by
  have h := a.pos.trans_le b
  refine ⟨st.chart,h,mem_insert _ _,l,u,?_⟩
  intro x e
  rcases mem_insert_iff.mp e with rfl|e
  · obtain ⟨v,t,k⟩ := st.hit
    rw [st.chart.critical_value t k,norm_linear h] at p
    exact ⟨v,mem_closedBall_zero_iff.mpr (le_of_mul_le_mul_left p h),k⟩
  obtain ⟨v,_,k,y⟩ := st.near a b e
  exact ⟨v,mem_closedBall_zero_iff.mpr (le_of_mul_le_mul_left (y.le.trans m) h),k⟩

end Stop

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
