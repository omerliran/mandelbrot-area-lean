module

public import MandelbrotArea.SurgeryRootFloorBranchSelection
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
# Protected earlier visits and inverse branches on orbit segments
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


/-- Protection of the early visits to a specified target. -/
@[expose] public def Protected (c y : ℂ) (t : ℕ) (R : ℝ) : Prop :=
  ∀ i < t, dist (critical i c) y < R → Backward.Inverse c (critical i c) c i R

/-- All orbit segments of length at most t ending in the small disk
have an inverse there. Endpoints range only up to the specified n. -/
@[expose] public def Segments (c y : ℂ) (t n : ℕ) (R : ℝ) : Prop :=
  ∀ j ≤ n, dist (critical j c) y ≤ R →
    ∀ m ≤ j, m ≤ t → Backward.Inverse c (critical j c) (critical (j-m) c) m R

public lemma inverse_reduce (F : Backward.Inverse c y x n R) (p : 0 < r) (v : r ≤ R) :
    Backward.Inverse c y x n r := by
  rcases v.eq_or_lt with e|e
  · exact e.symm ▸ F
  have q := p.trans e
  have Z := F.shrink (div_pos p q) ((div_lt_one q).mpr e)
  rwa [mul_div_cancel₀ _ q.ne'] at Z

public lemma Protected.mono (h : Protected c y t R) (p : 0 < r) (v : r ≤ R)
    (w : i ≤ t) : Protected c y i r :=
  fun j l z ↦ inverse_reduce (h j (l.trans_le w) (z.trans_le v)) p v

public lemma Segments.back (h : Segments c y t n R) (l : j ≤ n)
    (e : dist (critical j c) y ≤ R) (o : i ≤ j) (b : j-i ≤ t) :
    Backward.Inverse c (critical j c) (critical i c) (j-i) R := by
  have f := h j l e (j-i) (Nat.sub_le ..) b
  rwa [Nat.sub_sub_self o] at f

end
end MandelbrotArea.Periods.Surgery.RootFloor
