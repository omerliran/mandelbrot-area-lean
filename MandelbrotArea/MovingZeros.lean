module

public import MandelbrotArea.ChainFloor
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
# Moving all precritical points across a disk

The initial value can be specified anywhere in the disk. Earlier
critical relations are the only obstruction to continuing a branch.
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

public theorem extend (s : clear b R n) (p : a ∈ ball b R)
    (u : i ≤ n) (e : (quad a)^[i] z = 0) :
    ∃ f, Pull b R i f ∧ f a = z := by
  induction i generalizing z with
  | zero => exact ⟨fun _ ↦ 0,⟨analyticOnNhd_const,fun _ _ ↦ rfl⟩,e.symm⟩
  | succ i ih =>
    obtain ⟨g,k,y⟩ := ih (Nat.le_of_succ_le u) (z:=quad a z) e
    have f := k.ana.fun_sub analyticOnNhd_id
    have l (t) (v : t ∈ ball b R) := sub_ne_zero.mpr (k.ne s u t v)
    obtain ⟨w,t,_,m⟩ := f.exists_root l (by decide : (2:ℕ) ≠ 0)
    have j := m a p
    rw [y,quad,add_sub_cancel_right] at j
    rcases eq_or_eq_neg_of_sq_eq_sq z (w a) j with r|r
    · exact ⟨w,k.down w t m,r.symm⟩
    · exact ⟨-w,k.down (-w) t.neg (by simpa only [Pi.neg_apply,neg_sq] using m),r.symm⟩

public lemma agreement (s : clear b R n) (p : a ∈ ball b R)
    (u : i ≤ n) (l : j ≤ n) (d : Pull b R i f) (e : Pull b R j g) (y : f a = g a) :
    i = j ∧ EqOn f g (ball b R) := by
  rcases lt_trichotomy i j with t|t|t
  · exact (depth_lt s p t l (d.ends a p) (by rw [y]; exact e.ends a p)).elim
  · subst j
    exact ⟨rfl,d.unique e s u p y⟩
  exact (depth_lt s p t u (e.ends a p) (by rw [← y]; exact d.ends a p)).elim

public lemma one_fiber (c y : ℂ) : {z | quad c z = y}.Finite := by
  by_cases k : ∃ z, quad c z = y
  · obtain ⟨x,d⟩ := k
    apply ((finite_singleton (-x)).insert x).subset
    intro z v
    have t : quad c z = quad c x := (show quad c z = y from v).trans d.symm
    rw [quad,quad,add_left_inj,sq_eq_sq_iff_eq_or_eq_neg] at t
    exact t
  exact finite_empty.subset (fun z v ↦ (k ⟨z,v⟩).elim)

public lemma fibers (c : ℂ) (n : ℕ) : {z | (quad c)^[n] z = 0}.Finite := by
  induction n with
  | zero => exact finite_singleton _
  | succ n ih =>
    exact (ih.biUnion (fun w _ ↦ one_fiber c w)).subset
      (fun z v ↦ mem_iUnion₂.mpr ⟨quad c z,v,rfl⟩)

@[expose] public def zeros (c : ℂ) (n : ℕ) := {z | ∃ i ≤ n, (quad c)^[i] z = 0}

public lemma zeros_finite (c : ℂ) (n : ℕ) : (zeros c n).Finite :=
  ((finite_Iic n).biUnion (fun i _ ↦ fibers c i)).subset
    (fun _ ⟨i,k,v⟩ ↦ mem_iUnion₂.mpr ⟨i,k,v⟩)

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
