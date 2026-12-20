module

public import MandelbrotArea.SurgeryRootFloorCloseCompose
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
# A linear radius bound for all terminal segments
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

/-- Short contacts are excluded only where the orbit derivative
is controlled by its value at time n. -/
@[expose] public def CappedFree (c y : ℂ) (t n : ℕ) (R : ℝ) : Prop :=
  ∀ {j k : ℕ} {d : ℝ} {g : ℂ → ℂ} {z : ℂ}, j ≤ n → ‖dyn c j‖ ≤ 8*‖dyn c n‖ →
    dist (critical j c) y ≤ R → k < t → d ≤ R → ¬ Hit c j k d g z

public lemma ContactFree.capped (h : ContactFree c y t n R) : CappedFree c y t n R :=
  fun l _ e o d ↦ h l e o d

public lemma CappedFree.segments (h : CappedFree c y t n R) (p : 0 < R) :
    CappedSegments c y t n R := by
  intro j l b e i o a
  by_contra q
  obtain ⟨k,u,g,z,G⟩ := ContactsAtScale.first (c:=c) p
    (Nat.sub_le j i) (by rwa [Nat.sub_sub_self o])
  exact h l b e (u.trans_le a) le_rfl G

/-- Even very short pieces of the original orbit need only be
checked for actual contacts. The time factor gives the radius
for every terminal segment, including the full pullback. -/
public theorem CappedFree.taper (h : CappedFree c (critical n c) t n R)
    (s : c ∉ attracting) (p : 0 < R) (a : n ≤ 2*t) (e : i ≤ n) :
    Backward.Inverse c (critical n c) (critical i c) (n-i)
      ((((i:ℝ)+1)*R/((n:ℝ)+1))/32) := by
  let d := ((i:ℝ)+1)*R/((n:ℝ)+1)
  have u : 0 < d := by unfold d; positivity
  have y : d ≤ R := by
    unfold d
    rw [div_le_iff₀ (by positivity),mul_comm R]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ e) p.le
  have L := h.segments p
  have o : dist (critical n c) (critical n c) ≤ R := by rw [dist_self]; exact p.le
  obtain ⟨l,b,j,D,W⟩ := late_minimum c n t p
  rcases le_total l i with f|f
  · exact inverse_reduce (L.last o e (by omega))
      (by change 0 < d/32; positivity) (by change d/32 ≤ R; linarith only [y,u])
  refine close_compose s f b (L.last o b j) D ?_ u y
  by_contra q
  obtain ⟨k,K,g,z,G⟩ := ContactsAtScale.first (c:=c) u (Nat.sub_le l i)
    (by rwa [Nat.sub_sub_self f])
  by_cases m : k < t
  · exact h b (single_slope (L.last o b j) s p b D) D m y G
  have B := W i (by omega) k K (by omega)
  exact G.interior.not_ge ((div_le_iff₀' (by positivity : 0 < (n:ℝ)+1)).mpr B)

public theorem ContactFree.taper (h : ContactFree c (critical n c) t n R)
    (s : c ∉ attracting) (p : 0 < R) (a : n ≤ 2*t) (e : i ≤ n) :
    Backward.Inverse c (critical n c) (critical i c) (n-i)
      ((((i:ℝ)+1)*R/((n:ℝ)+1))/32) :=
  CappedFree.taper (ContactFree.capped h) s p a e

end
end MandelbrotArea.Periods.Surgery.RootFloor
