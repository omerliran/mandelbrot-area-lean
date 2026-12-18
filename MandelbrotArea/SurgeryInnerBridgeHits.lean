module

public import MandelbrotArea.SurgeryInnerBridgeFlow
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
# Logarithmic coordinates when the shifted branch has finitely many contacts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace InnerBridge

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts

@[expose] public def FewContacts (c : ℂ) (R : ℝ) (f g : ℂ → ℂ) (q : ℕ) :=
  ∃ I : Finset ℂ, I.card ≤ q ∧ ∀ x ∈ ball c R, f x = g x → x ∈ I

public theorem complete {m₀ : MeetingAt}
    (e : FewContacts m₀.c m₀.R m₀.g m₀.Q q) :
    All m₀ (radiusLog m₀.H q) := by
  intro Y u
  let f := fun z ↦ (Y z-m₀.g z)/(Y z-m₀.Q z)
  have p (z) (h : z ∈ ball m₀.c m₀.R) := sub_ne_zero.mpr (u.ne h)
  have h : Punctures.Limited f m₀.c m₀.R q := by
    obtain ⟨I,r,k⟩ := e
    refine ⟨fun z d ↦ ((u.ana z d).sub (m₀.last z d)).div ((u.ana z d).sub (m₀.ana z d)) (p z d),
      fun z d ↦ div_ne_zero (sub_ne_zero.mpr (u.other d)) (p z d),I,r,?_⟩
    exact fun z d b ↦ k _ d (sub_right_inj.mp ((div_eq_one_iff_eq (p z d)).mp b))
  have b : f m₀.a = 1 := by
    unfold f
    rw [m₀.target,div_self (p _ (m₀.core.inside m₀.loc))]
  obtain ⟨F,w,y,z⟩ := Growth.lift_value h m₀.core m₀.loc b
  refine ⟨F,u,w,y,fun i j ↦ (z i j).2,?_⟩
  intro x v
  have k := (div_eq_iff (p x (m₀.core.inside v))).mp (z x v).1
  linear_combination k

public lemma unanchored {p : MeetingAt} (a : ¬Anchored p 2) (k : 2 ≤ K) (e : η ≤ 1) :
    closedBall (p.Q p.c) (dist (p.g p.c) (p.Q p.c)) ⊆
      Tube (p.Q p.c) (ShiftBridge.marks p.c p.n) K η (dist (p.g p.c) (p.Q p.c)) := by
  intro z m
  have l := mem_closedBall.mp m
  refine ⟨l.trans (le_mul_of_one_le_left dist_nonneg (by linarith)),?_⟩
  intro y j
  obtain ⟨Y,t,rfl⟩ := Track.exists_track p j
  have v : ¬dist (Y p.c) (p.Q p.c) ≤ 2 * dist (p.g p.c) (p.Q p.c) :=
    fun b ↦ a ⟨_,t,b⟩
  exact (mul_le_of_le_one_left dist_nonneg e).trans (by
    linarith only [v,l,dist_triangle_left (Y p.c) (p.Q p.c) z,dist_comm z (Y p.c)])

end InnerBridge

end
end MandelbrotArea.Periods.Surgery
