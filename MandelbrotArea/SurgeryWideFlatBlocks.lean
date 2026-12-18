module

public import MandelbrotArea.SurgeryWideFlatPacked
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
# Packing bounds across derivative bands and blocks of time
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace WideFlat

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
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ShortLift MassLift LocalCubic.Target
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}

public lemma band {U : ℝ} (a : 0 < D) (g : D ≤ U) (s : (N:ℝ)^4*D < U)
    (u : U ≤ ((N:ℝ)+1)^4*D) :
    ((N:ℝ)+1)^4*D/16 ≤ U ∧ U ≤ 16*(((N:ℝ)+1)^4*D/16) := by
  refine ⟨?_,by linarith only [u]⟩
  rcases N.eq_zero_or_pos with rfl|v
  · norm_num
    linarith only [g,a]
  have e : (1:ℝ) ≤ N := by exact_mod_cast v
  have d := pow_le_pow_left₀ (by positivity)
    (show (N:ℝ)+1 ≤ 2*N by linarith only [e]) 4
  linarith only [s,mul_le_mul_of_nonneg_right d a.le]

variable {M₀ : ℕ}

public lemma Packed.annuli (h : Packed M₀ ε) (p : 0 < R) (a : 0 < D)
    (w : Start c y m R) (t : ¬Return c y m R ε)
    (l : ∀ i ∈ I, dist (critical i c) y ≤ R/1000000000)
    (u : ∀ i ∈ I, D ≤ ‖dyn c i‖ ∧ ‖dyn c i‖ ≤ (N:ℝ)^4*D)
    (v : ∀ i ∈ I, ∀ j ∈ I, j-i < m) : I.card ≤ N*M₀ := by
  induction N generalizing I with
  | zero =>
    have z : I = ∅ := Finset.eq_empty_of_forall_notMem fun i e ↦ by
      obtain ⟨b,r⟩ := u i e
      norm_num at r
      rw [r,norm_zero] at b
      exact a.not_ge b
    simp [z]
  | succ N ih =>
    let f := fun i ↦ ‖dyn c i‖ ≤ (N:ℝ)^4*D
    let J := I.filter f
    let K := I.filter fun i ↦ ¬f i
    have j := ih (I:=J) (fun i e ↦ l i (Finset.mem_filter.mp e).1) (fun i e ↦
      ⟨(u i (Finset.mem_filter.mp e).1).1,(Finset.mem_filter.mp e).2⟩)
      (fun i e k g ↦ v i (Finset.mem_filter.mp e).1 k (Finset.mem_filter.mp g).1)
    have k := h (I:=K) p (show 0 < ((N:ℝ)+1)^4*D/16 by positivity) w t
      (fun i e ↦ l i (Finset.mem_filter.mp e).1)
      (fun i e ↦ by
        obtain ⟨d,r⟩ := Finset.mem_filter.mp e
        obtain ⟨x,z⟩ := u i d
        rw [Nat.cast_succ] at z
        exact band a x (lt_of_not_ge r) z)
      (fun i e k g ↦ v i (Finset.mem_filter.mp e).1 k (Finset.mem_filter.mp g).1)
    have b : J.card+K.card = I.card := Finset.card_filter_add_card_filter_not f
    rw [← b,Nat.succ_mul]
    exact Nat.add_le_add j k

public theorem Packed.blocks (h : Packed M₀ ε) (p : 0 < R) (a : 0 < D)
    (w : Start c y m R) (t : ¬Return c y m R ε)
    (l : ∀ i ∈ I, dist (critical i c) y ≤ R/1000000000)
    (u : ∀ i ∈ I, D ≤ ‖dyn c i‖ ∧ ‖dyn c i‖ ≤ (N:ℝ)^4*D)
    (v : ∀ i ∈ I, i < q*m) : I.card ≤ q*(N*M₀) := by
  induction q generalizing I with
  | zero =>
    have z : I = ∅ := Finset.eq_empty_of_forall_notMem fun i e ↦ by
      simpa using v i e
    simp [z]
  | succ q ih =>
    let f := fun i ↦ i < q*m
    let J := I.filter f
    let K := I.filter fun i ↦ ¬f i
    have j := ih (I:=J) (fun i e ↦ l i (Finset.mem_filter.mp e).1)
      (fun i e ↦ u i (Finset.mem_filter.mp e).1)
      (fun i e ↦ (Finset.mem_filter.mp e).2)
    have k := h.annuli (I:=K) (N:=N) p a w t
      (fun i e ↦ l i (Finset.mem_filter.mp e).1)
      (fun i e ↦ u i (Finset.mem_filter.mp e).1)
      (fun i e k g ↦ by
        have r : ¬ i < q*m := (Finset.mem_filter.mp e).2
        have d := v k (Finset.mem_filter.mp g).1
        have b := v i (Finset.mem_filter.mp e).1
        rw [Nat.succ_mul] at d b
        omega)
    have b : J.card+K.card = I.card := Finset.card_filter_add_card_filter_not f
    rw [← b,Nat.succ_mul]
    exact Nat.add_le_add j k

end WideFlat

end
end MandelbrotArea.Periods.Surgery
