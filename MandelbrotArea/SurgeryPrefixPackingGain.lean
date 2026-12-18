module

public import MandelbrotArea.SurgeryPrefixPackingShift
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
# Gain forces a large complementary derivative at every protected split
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

@[expose] public def Protected (c : ℂ) (i j : ℕ) (B : ℝ) :=
  ∀ y ∈ zeros c (max i j), ‖critical i c‖^2 ≤ B*dist y c

public lemma reach (s : c ∉ attracting) (p : 0 < δ)
    (v : δ ≤ Contacts.gain c (i+1+j)) (h : Protected c i j B) :
    ∃ a R W, ReturnAt c a R δ B i j (max i j) W := by
  let m := i+1+j
  let R := proximity c (m-1)
  have k : 0 < R := proximity_pos s _
  let a := (central (closest c m)).val
  obtain ⟨l,_⟩ := gap_at_gain s (p.trans_le v)
  have F : Schottky.clear c R m := by
    unfold R
    have r := gap_clear c (m-1)
    rwa [Nat.sub_add_cancel (by unfold m;omega : 1 ≤ m)] at r
  have d : dist a c = proximity c m := dist_comm _ _
  have y : 0 < dist a c := d.symm ▸ proximity_pos s m
  have w : (1+δ)*dist a c ≤ R := by
    rw [d,add_comm]
    exact (le_div_iff₀ (proximity_pos s m)).mp (le_sub_iff_add_le.mp v)
  have e : a ∈ ball c R := mem_ball.mpr (by linarith only [mul_pos p y,w])
  have o : critical m a = 0 := by
    have t := (central_hit (closest c m)).hit
    change period (closest c m) = m+1 at l
    rwa [l,Nat.add_sub_cancel] at t
  have P : (quad a)^[j+1] (critical i a) = 0 := by
    rw [critical_split,show i+(j+1)=m by unfold m;omega,o]
  obtain ⟨W,g,G⟩ := Punctures.extend F e (by unfold m;omega : j+1 ≤ m) P
  refine ⟨a,R,W,s,k,?_,F,w,le_max_left _ _,le_max_right _ _,h,g,G⟩
  intro x t z q
  exact F _ t _ (by unfold m;omega : z < m)

public theorem fast (s : c ∉ attracting) (u : ¬Ample c)
    (p : 0 < δ) (b : 1 ≤ B) (t : 1 ≤ A) :
    ∀ᶠ m in atTop, δ ≤ Contacts.gain c m → ∀ i j, i+1+j = m →
      Protected c i j B → ¬Flat c i j A := by
  obtain ⟨q,g⟩ := shift p b
  obtain ⟨N,h⟩ := eventually_atTop.mp (InnerBridge.many s u (half_pos p) b q t)
  filter_upwards [eventually_ge_atTop (2*N+1)] with m l
  rintro v i j rfl y f
  obtain ⟨a,R,W,z⟩ := reach s p v y
  obtain ⟨r,w,d⟩ := g z
  exact h (max i j) (by omega) w f d

end PrefixPacking

end
end MandelbrotArea.Periods.Surgery
