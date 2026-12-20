module

public import MandelbrotArea.SurgeryRootFloorWideSpeed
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
# Shortening on the larger clearance scale
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {ε η T S K : ℝ} {f g F : ℂ → ℂ}


open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit
variable {G ρ : ℝ}


variable {W U V : ℝ}


open Rescaling Rescaling.Span Punctures.Preimages
open Rescaling.Growth
variable {ι : ℝ}


open Ramified.Landing.FullPull.Gap
open Punctures.Contacts
variable {Q : ℝ} {v : ℂ} {U₀ : ℕ → ℂ → ℂ}

/-- A large earlier derivative allows both terminal products to
be smaller by the dilation factor on the shorter orbit. -/
public theorem wide_products (t : 1 ≤ Q)
    (b : 2*r ≤ ‖(quad c)^[j] c‖) (g : j+1+k = n)
    (u : Q < ‖deriv ((quad c)^[j]) c‖*r)
    (x : A*r*‖deriv ((quad c)^[n]) c‖ ≤ Q)
    (y : A*‖(quad c)^[n] c‖*‖deriv ((quad c)^[n]) c‖ ≤ Q) :
    A*‖(quad c)^[j] c‖*‖deriv ((quad c)^[k]) ((quad c)^[j+1] c)‖ < 1 ∧
    A*‖(quad c)^[k] ((quad c)^[j+1] c)‖*‖deriv ((quad c)^[k]) ((quad c)^[j+1] c)‖ < 1 := by
  have q := one_pos.trans_le t
  have G : Q < 2*‖(quad c)^[j] c‖*‖deriv ((quad c)^[j]) c‖ := by
    linarith only [u,q,mul_le_mul_of_nonneg_right b (norm_nonneg (deriv ((quad c)^[j]) c))]
  rw [LastDisk.chain c c g] at x y
  constructor
  · apply lt_of_mul_lt_mul_right _ (le_trans q.le u.le)
    linarith only [x,u,q]
  rw [← iterate_add_apply,Nat.add_comm k (j+1),g]
  apply lt_of_mul_lt_mul_right _ (le_trans q.le G.le)
  linarith only [y,G]

public theorem wide_failure (s : c ∉ attracting) (h : Clear c n r)
    (a : 4096 ≤ A) (t : 1 ≤ Q) (e : (quad c)^[n] w = 0)
    (q : dist w c ≤ 33*r^2)
    (W₀ : Rescaling.Window c n w v U₀ (Rescaling.width LastDisk.size) (1/192))
    (g : j+1+k = n) (z : Rescaling.slope U₀ j = 1)
    (u : Q < ‖deriv ((quad c)^[j]) c‖*r)
    (x : A*r*‖deriv ((quad c)^[n]) c‖ ≤ Q)
    (y : A*‖(quad c)^[n] c‖*‖deriv ((quad c)^[n]) c‖ ≤ Q) :
    LastDisk.Failure c ((quad c)^[j+1] c) k ‖(quad c)^[j] c‖ A := by
  have b₀ : dist c c ≤ r^2 := by rw [dist_self]; exact sq_nonneg _
  have P := next_clear h b₀ q W₀ LastDisk.radius
    (LastDisk.room charge_one (le_max_right _ _)) g z
  have B := h.lower s (show j < n by omega)
    (by rw [dist_self]; positivity : dist c c ≤ 300*r^2)
  obtain ⟨Z,Y⟩ := wide_products t B g u x y
  obtain ⟨L,V⟩ := LastDisk.tail s e W₀ g z
  obtain ⟨F,Q₁⟩ := terminal_zero e g
  rw [← Q₁] at L V
  have b := (LastDisk.offset c c j).le
  have E := LastDisk.inside a b Z Y F L V P.pos
  refine ⟨P,⟨_,F,E⟩,?_,b,Z,Y⟩
  linarith only [L,mul_le_mul_of_nonneg_right E (sq_nonneg ‖dyn c k‖)]

end
end MandelbrotArea.Periods.Surgery.RootFloor
