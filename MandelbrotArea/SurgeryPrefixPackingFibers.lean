module

public import MandelbrotArea.SurgeryPrefixPackingUniform
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Packing marked branches over one prescribed value of the prefix
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace PrefixPacking

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open Gap.PhaseTube

public theorem fibers (H : ℝ) (b : 1 ≤ B) :
    ∃ q : ℕ, ∀ {c : ℂ} {m i : ℕ} {R r D : ℝ},
      c ∉ attracting → Gap.Shielded c i B → i < m → 0 < r →
      Punctures.Core c R r D H → Schottky.clear c R m →
      ∀ w : ℂ, ∃ I : Finset ℂ, I.card ≤ q ∧ ∀ x ∈ Rescaling.marks c m R r,
        (quad c)^[i] x = w → x ∈ I := by
  obtain ⟨K,M,_,v,u⟩ := uniform H b
  have t := one_pos.trans_le v
  obtain ⟨q,V⟩ := Contacts.capacity K (one_div_pos.mpr t)
  refine ⟨q,?_⟩
  intro c m i R r D s h l p a f w
  let S := {x ∈ Rescaling.marks c m R r | (quad c)^[i] x = w}
  have z {x : ℂ} := u (x:=x) s h l p a f
  have g : S.Finite := (zeros_finite c m).subset
    (fun x y ↦ ⟨m,le_rfl,marks_zero y.1 (by linarith only [a.room,p,a.pos])⟩)
  have d := (Gap.PhaseHull.standard s b h).pos
  have j (x) (t : x ∈ S) (y) (k : y ∈ S) (e : x ≠ y) :
      1/M*‖critical i c‖^2 ≤ dist x y := by
    by_contra! m'
    rw [one_div,inv_mul_eq_div,dist_comm] at m'
    exact e ((z t.1).2 (mem_ball_self (by positivity)) (mem_ball.mpr m')
      (t.2.trans k.2.symm))
  obtain ⟨I,t',e⟩ := V.list (U:=S) d (fun _ r ↦ (z r.1).1) j g
  exact ⟨I,t',fun _ p l ↦ e _ ⟨p,l⟩⟩

end PrefixPacking

end
end MandelbrotArea.Periods.Surgery
