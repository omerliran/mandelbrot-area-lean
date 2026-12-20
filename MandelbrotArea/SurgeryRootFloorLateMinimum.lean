module

public import MandelbrotArea.SurgeryRootFloorRelativeFree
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
# A linear time penalty restricted to the final block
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

/-- The minimum is taken only over the final block. At earlier
indices we require a contact condition in place of separation. -/
public theorem late_minimum (c : ℂ) (n t : ℕ) (p : 0 < R) :
    ∃ l ≤ n, n-l ≤ t ∧ dist (critical l c) (critical n c) ≤ R ∧
      ∀ i < l, ∀ j < l-i, n-j ≤ t → ((i:ℝ)+1)*R ≤
        ((n:ℝ)+1)*dist (critical j c) (critical l c) := by
  let d (j : ℕ) := dist (critical j c) (critical n c)
  let f (j : ℕ) := ((n:ℝ)+1)*d j + ((j:ℝ)+1)*R
  have a : n ∈ Finset.Icc (n-t) n := Finset.mem_Icc.mpr ⟨Nat.sub_le ..,le_rfl⟩
  obtain ⟨l,e,b⟩ := Finset.exists_min_image _ f ⟨n,a⟩
  obtain ⟨o,y⟩ := Finset.mem_Icc.mp e
  have N : (0:ℝ) < n+1 := by positivity
  have g := b n a
  have z : d n = 0 := dist_self _
  unfold f at g
  rw [z,mul_zero,zero_add] at g
  refine ⟨l,y,by omega,?_,?_⟩
  · apply le_of_mul_le_mul_left _ N
    change ((n:ℝ)+1)*d l ≤ _
    linarith only [g,show 0 < ((l:ℝ)+1)*R by positivity]
  intro i I j J L
  have m := b j (Finset.mem_Icc.mpr (by omega))
  have v : (j:ℝ)+(i+1) ≤ l := by exact_mod_cast (show j+(i+1) ≤ l by omega)
  have G : d j ≤ dist (critical j c) (critical l c) + d l := dist_triangle _ _ _
  unfold f at m
  linarith only [m,mul_le_mul_of_nonneg_right v p.le,mul_le_mul_of_nonneg_left G N.le]

end
end MandelbrotArea.Periods.Surgery.RootFloor
