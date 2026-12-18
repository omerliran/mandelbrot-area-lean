module

public import MandelbrotArea.LiftFamily
public import MandelbrotArea.PreimageScale
public import MandelbrotArea.RimClearance
public import MandelbrotArea.CarvedDescent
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
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Dynamical pullbacks with separated preimages of zero
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity

open Visits.Punctures.Preimages Univalent.Punctured
namespace Clearance

@[expose] public def Spacing (c : ℂ) (R : ℝ) (n : ℕ) :=
  ∀ y, Earlier c n y → (1024*R)^2 ≤ dist y c

@[expose] public def Shallow (c : ℂ) (R : ℝ) (n : ℕ) :=
  ∀ i < n, ∀ f g v, Chart c R i f g → v ∈ disk → g v = c →
    1-‖v‖ ≤ (1/10^25)^2

/-- Only the marked orbit segment has to miss the disk. -/
@[expose] public def Away (c : ℂ) (R : ℝ) (i : ℕ) (x : ℂ) :=
  ∀ j < i, 1024*R ≤ ‖(quad c)^[j] x‖

public lemma Away.exclude (s : Away c R j y) (h : Chart c R i f g)
    (l : i < j) : y ∉ g '' disk := by
  rintro ⟨z,m,rfl⟩
  exact (s i l).not_gt (by rw [h.solves _ m]; exact mem_ball_zero_iff.mp (h.bound m))

public lemma Spacing.away (s : Spacing c R n) (k : j ≤ n)
    (e : (quad c)^[j] y = 0) : Away c R j y := by
  intro i l
  have b : Earlier c n ((quad c)^[i+1] y) := by
    refine ⟨j-(i+1),by omega,?_⟩
    rw [← iterate_add_apply,Nat.sub_add_cancel l,e]
  have t := s _ b
  rw [iterate_succ_apply',dist_eq_norm,quad,add_sub_cancel_right,norm_pow] at t
  exact le_of_sq_le_sq t (norm_nonneg _)

public lemma Spacing.exclude (s : Spacing c R n) (h : Chart c R i f g)
    (l : i < j) (k : j ≤ n) (e : (quad c)^[j] y = 0) : y ∉ g '' disk :=
  (s.away k e).exclude h l

public structure Encounter (c : ℂ) (R : ℝ) (i : ℕ) (g : ℂ → ℂ) (v : ℂ) : Prop where
  chart : ∃ f, Chart c R i f g
  mem : v ∈ disk
  value : g v = c
  avoids : Away c R i (g 0)
  rim : 1-‖v‖ ≤ (1/10^25)^2

@[expose] public def Record (c : ℂ) (R : ℝ) (n : ℕ) (B : ℝ) :=
  ∃ (I : Finset ℕ) (G : ℕ → ℂ → ℂ) (V : ℕ → ℂ),
    (∀ i ∈ I, i < n ∧ Encounter c R i (G i) (V i)) ∧ (∑ i ∈ I, Univalent.Punctured.loss (V i)) = B

public lemma Record.zero (c : ℂ) (R : ℝ) : Record c R 0 0 :=
  ⟨∅,fun _ _ ↦ 0,fun _ ↦ 0,fun _ h ↦ (Finset.notMem_empty _ h).elim,Finset.sum_empty⟩

public lemma Record.skip (h : Record c R i B) : Record c R (i+1) B := by
  obtain ⟨I,G,V,t,e⟩ := h
  exact ⟨I,G,V,fun j l ↦ ⟨Nat.lt_succ_of_lt (t j l).1,(t j l).2⟩,e⟩

public lemma Record.add (h : Record c R i B) (d : Encounter c R i g v) :
    Record c R (i+1) (B + Univalent.Punctured.loss v) := by
  obtain ⟨I,G,V,t,e⟩ := h
  have a : i ∉ I := fun u ↦ lt_irrefl _ (t _ u).1
  let F := fun j ↦ if j=i then g else G j
  let W := fun j ↦ if j=i then v else V j
  have q (j) (m : j ∈ I) : F j = G j ∧ W j = V j :=
    ⟨ite_eq_right (t j m).1.ne,ite_eq_right (t j m).1.ne⟩
  refine ⟨insert i I,F,W,?_,?_⟩
  · intro j l
    rcases Finset.mem_insert.mp l with rfl|m
    · simpa [F,W] using d
    rw [(q j m).1,(q j m).2]
    exact ⟨Nat.lt_succ_of_lt (t j m).1,(t j m).2⟩
  rw [Finset.sum_insert a,add_comm,← e,show W i = v from ite_eq_left rfl]
  exact congrArg (· + Univalent.Punctured.loss v) (Finset.sum_congr rfl fun j l ↦ by rw [(q j l).2])

public theorem Record.bound (h : Record c R k B) : B ≤ 1/100 := by
  obtain ⟨I,G,V,t,rfl⟩ := h
  have a (i) (m : i ∈ I) := (t i m).2
  have b (i) (m : i ∈ I) : 1-‖V i‖ ≤ (1/10^25)^2 := (a i m).rim
  have d : Family I c G V := by
    refine ⟨fun i m ↦ ?_,fun i m ↦ mem_ball_zero_iff.mp (a i m).mem,
      fun i m ↦ ?_,fun i m ↦ (a i m).value,?_⟩
    · obtain ⟨f,p⟩ := (a i m).chart
      exact p.source
    · intro z
      have y := b i m
      rw [z,norm_zero] at y
      norm_num at y
    intro i m j w e
    obtain ⟨f,p⟩ := (a i m).chart
    obtain ⟨φ,q⟩ := (a j w).chart
    rcases e.lt_or_gt with v|v
    · exact (a j w).avoids.exclude p v
    exact p.earlier q v
  exact (d.sum (by norm_num : 0 ≤ (1:ℝ)/10^25) (by norm_num) b).trans (by norm_num)

end Clearance

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
