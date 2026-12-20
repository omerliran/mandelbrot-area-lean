module

public import MandelbrotArea.SurgeryRootFloorSegmentWindow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Packing a band along the available branches
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open Ramified.Landing.FullPull.Gap
open ContactsAtScale
variable {H μ σ τ ε η : ℝ} {t l : ℕ} {I : Finset ℕ} {f g : ℂ → ℂ}

variable {S : Set ℂ} {b q : ℕ} {h ρ α β : ℝ}

open RigidReturn RigidReturn.Extension
open LocalCubic.Target
variable {U T₀ : Set ℂ} {M : ℝ}

/-- Local version. Only windows between members of I are tested. -/
public theorem pair_packing (e : 0 < ε) :
    ∃ M : ℕ, ∀ {c y : ℂ} {n t : ℕ} {R D : ℝ} {I : Finset ℕ},
      0 < R → 0 < D → (∀ i ∈ I, ∀ j ∈ I, i ≤ j →
        Backward.Inverse c (critical j c) (critical i c) (j-i) R) →
      ¬ WideFlat.Return c y (t+1) R ε →
      (∀ i ∈ I, dist (critical i c) y ≤ R/1000000000) →
      (∀ i ∈ I, D ≤ ‖dyn c i‖ ∧ ‖dyn c i‖ ≤ 16*D) →
      (∀ i ∈ I, i ≤ n ∧ n-i ≤ t) → I.card ≤ M := by
  obtain ⟨M,h⟩ := Sweep.compact e
  refine ⟨M,?_⟩
  intro c y n t R D I p a w z l b u
  by_contra! v
  obtain ⟨k,g,d⟩ := Finset.exists_min_image I id (Finset.card_pos.mp ((Nat.zero_le _).trans_lt v))
  have o (i : ↑I) : k ≤ i.val := d i.val i.property
  have f (i j : ↑I) : j.val-i.val ≤ t :=
    (Nat.sub_le_sub_right (u _ j.property).1 _).trans (u _ i.property).2
  have q (i : ↑I) : WideFlat.Window c (critical k c) y (i.val-k) R :=
    single_window (w k g _ i.property (o i)) p a (b k g) (b _ i.property)
      (l _ i.property) (o i)
  obtain ⟨i,j,r,m⟩ := h (ι:=↑I) (f:=fun i ↦ (quad c)^[i.val-k]) (R:=R/1000000)
    (by simpa using v) (by positivity) p (fun _ ↦ iterate_entire _ _)
    (fun i _ g ↦ (q i).bounded g)
  apply z
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun a ↦ r (Subtype.ext a)) with x|x
  · exact ⟨_,Nat.sub_pos_of_lt x,Nat.lt_succ_of_le (f i j),(q i).transfer (o i) x m⟩
  exact ⟨_,Nat.sub_pos_of_lt x,Nat.lt_succ_of_le (f j i),(q j).transfer (o j) x
    (fun _ e ↦ by rw [dist_comm]; exact m _ e)⟩


public theorem segment_packing (e : 0 < ε) :
    ∃ M : ℕ, ∀ {c y : ℂ} {n t : ℕ} {R D : ℝ} {I : Finset ℕ},
      0 < R → 0 < D → Segments c y t n R →
      ¬ WideFlat.Return c y (t+1) R ε →
      (∀ i ∈ I, dist (critical i c) y ≤ R/1000000000) →
      (∀ i ∈ I, D ≤ ‖dyn c i‖ ∧ ‖dyn c i‖ ≤ 16*D) →
      (∀ i ∈ I, i ≤ n ∧ n-i ≤ t) → I.card ≤ M := by
  obtain ⟨M,H⟩ := pair_packing e
  refine ⟨M,?_⟩
  intro c y n t R D I p a w z l b u
  refine H p a ?_ z l b u
  intro i h j v q
  exact w.back (u _ v).1 (by linarith only [l _ v,p]) q
    ((Nat.sub_le_sub_right (u _ v).1 _).trans (u _ h).2)

end
end MandelbrotArea.Periods.Surgery.RootFloor
