module

public import MandelbrotArea.SurgeryWideFlatWindow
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
# Finite packing in a time interval forces near identity on a disk of fixed radius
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

public lemma Window.transfer (h : Window c x y (i-k) R)
    (l : k ≤ i) (t : i < j)
    (u : ∀ z ∈ closedBall x (2*(R/1000000)),
      dist ((quad c)^[i-k] z) ((quad c)^[j-k] z) ≤ ε*R) :
    DiskAt c y (j-i) R ε := by
  intro w v
  obtain ⟨z,r,rfl⟩ := h.covers v
  rw [← iterate_add_apply,show j-i+(i-k)=j-k by omega,dist_comm]
  exact u z r

@[expose] public def Packed (M : ℕ) (ε : ℝ) : Prop :=
  ∀ {c y : ℂ} {R D : ℝ} {I : Finset ℕ} {m : ℕ},
    0 < R → 0 < D → Start c y m R → ¬Return c y m R ε →
    (∀ i ∈ I, dist (critical i c) y ≤ R/1000000000) →
    (∀ i ∈ I, D ≤ ‖dyn c i‖ ∧ ‖dyn c i‖ ≤ 16*D) →
    (∀ i ∈ I, ∀ j ∈ I, j-i < m) → I.card ≤ M

public theorem packed (e : 0 < ε) : ∃ M, Packed M ε := by
  obtain ⟨M,h⟩ := Sweep.compact e
  refine ⟨M,?_⟩
  intro c y R D I m p a w t l b u
  by_contra! v
  obtain ⟨k,g,d⟩ := Finset.exists_min_image I id (Finset.card_pos.mp ((Nat.zero_le _).trans_lt v))
  have o (i : ↑I) : k ≤ i.val := d i.val i.property
  have z (i : ↑I) : Window c (critical k c) y (i.val-k) R :=
    window p a w (b k g) (b _ i.property) (l _ i.property) (o i) (u _ g _ i.property)
  obtain ⟨i,j,n,r⟩ := h (ι:=↑I) (f:=fun i ↦ (quad c)^[i.val-k]) (R:=R/1000000)
    (by simpa using v) (by positivity) p (fun _ ↦ iterate_entire _ _)
    (fun i _ q ↦ (z i).bounded q)
  apply t
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun m ↦ n (Subtype.ext m)) with l|l
  · exact ⟨_,Nat.sub_pos_of_lt l,u _ i.property _ j.property,(z i).transfer (o i) l r⟩
  exact ⟨_,Nat.sub_pos_of_lt l,u _ j.property _ i.property,(z j).transfer (o j) l
    (fun _ e ↦ by rw [dist_comm];exact r _ e)⟩

end WideFlat

end
end MandelbrotArea.Periods.Surgery
