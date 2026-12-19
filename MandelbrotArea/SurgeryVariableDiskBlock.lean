module

public import MandelbrotArea.SurgeryVariableDiskDelay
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
# A bounded number in a time block as long as the first visit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace VariableDisk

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
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}
open Gap.PhaseTube Rescaling.Span RootRing
open MandelbrotArea.Univalent MandelbrotArea.Univalent.Punctured
open InitialTube
variable {U₀ : ℕ → ℂ → ℂ} {L₀ : ℝ}
open Cascade
open Gap.RigidReturn.Sweep
open QuadTransfer.Bands QuadTransfer.Bands.Test QuadTransfer.Bands.Test.Prefix

public theorem block :
    ∃ N : ℕ, ∀ {c : ℂ} {m : ℕ} {r D : ℝ} {I : Finset ℕ},
      0 < r → 0 < D →
      (∀ i, i+1 < m → 4*r ≤ ‖critical i c‖) →
      (∀ i ∈ I, r ≤ ‖critical i c‖ ∧ ‖critical i c‖ ≤ 3*r ∧
        D ≤ ‖dyn c (i+1)‖ ∧ ‖dyn c (i+1)‖ ≤ 16*D) →
      (∀ i ∈ I, ∀ j ∈ I, j-i < m) → I.card ≤ N := by
  obtain ⟨ε,e,W⟩ := delay
  obtain ⟨N,F⟩ := Sweep.compact (show 0 < ε/8 by positivity)
  refine ⟨N,?_⟩
  intro c m r D I p b g h o
  by_contra! z
  let y := fun i ↦ critical (i+1) c
  have R (i) (t : i ∈ I) : r^2 ≤ dist (y i) c ∧ dist (y i) c ≤ 9*r^2 := by
    rw [show y i = critical (i+1) c from rfl,square_distance]
    exact ⟨pow_le_pow_left₀ p.le (h i t).1 2,
      (pow_le_pow_left₀ (norm_nonneg _) (h i t).2.1 2).trans_eq (by ring)⟩
  obtain ⟨k,t,Q⟩ := I.exists_min_image id (Finset.card_pos.mp ((Nat.zero_le _).trans_lt z))
  have l (i : I) : k ≤ i.val := Q i.val i.property
  have H (i : I) : WideFlat.Window c (y k) (y i.val) (i.val+1-(k+1)) (r^2) := by
    apply WideFlat.window (sq_pos_of_pos p) b (start p g (R i i.property).1 (R i i.property).2)
      (h k t).2.2 (h i i.property).2.2
    · rw [show y i.val = critical (i.val+1) c from rfl,dist_self]
      positivity
    · exact Nat.succ_le_succ (l i)
    simpa only [Nat.add_sub_add_right] using o k t i i.property
  let f := fun i : I ↦ (quad c)^[i.val+1-(k+1)]
  obtain ⟨i,j,x,G⟩ := F (f:=f) (x:=y k) (c:=c) (R:=r^2/1000000) (h:=8*r^2)
    (by simpa using z) (by positivity) (by positivity) (fun _ ↦ iterate_entire _ _)
    (fun i w r ↦ by
      have M := (H i).bounded r
      change dist (f i w) (y i.val) ≤ 2*(_^2) at M
      linarith only [M,(R i i.property).2,dist_triangle (f i w) (y i.val) c,
        dist_nonneg (x:=f i w) (y:=y i.val)])
  have K (i j : I) (l₀ : i.val < j.val) :
      ¬ (∀ w ∈ closedBall (y k) (2*(r^2/1000000)), dist (f i w) (f j w) ≤ ε/8*(8*r^2)) := by
    intro U
    apply W p g (Nat.sub_pos_of_lt (Nat.succ_lt_succ l₀))
      (by have := o i i.property j j.property; omega)
      (R i i.property).2
    apply (H i).transfer (Nat.succ_le_succ (l i)) (Nat.succ_lt_succ l₀)
    intro w m
    exact (U w m).trans_eq (by ring)
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h ↦ x (Subtype.ext h)) with d|d
  · exact K i j d G
  exact K j i d (fun w t ↦ by rw [dist_comm]; exact G w t)

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
