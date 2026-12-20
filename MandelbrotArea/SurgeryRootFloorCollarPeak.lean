module

public import MandelbrotArea.SurgeryRootFloorCollarSuffix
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
# Shortening at a logarithmic peak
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

variable {H b α β γ : ℝ}

public theorem collar_failure (s : c ∉ attracting) (h : Collar c n T η r)
    (a₀ : 4096 ≤ A) (t : 1 ≤ Q) (e : (quad c)^[n] w = 0)
    (q : dist w c ≤ (T+3*η)*r^2)
    (W₀ : Rescaling.Window c n w v U₀ R (1/192))
    (a : 4*π < R) (b : 2*(Real.log (2*32^2)+π) < R)
    (l : 2*(Real.log (Punctures.cost (2*(T+3*η)/η) LastDisk.width)+π) < R)
    (g : j+1+k = n) (z₀ : Rescaling.slope U₀ j = 1)
    (u : Q < ‖deriv ((quad c)^[j]) c‖*r)
    (x : A*r*‖deriv ((quad c)^[n]) c‖ ≤ Q)
    (y : A*‖(quad c)^[n] c‖*‖deriv ((quad c)^[n]) c‖ ≤ Q) :
    LastDisk.Failure c ((quad c)^[j+1] c) k ‖(quad c)^[j] c‖ A := by
  have P := h.suffix q W₀ a l g z₀
  have B := h.clear.lower s (show j < n by omega)
    (by rw [dist_self]; positivity : dist c c ≤ 300*r^2)
  obtain ⟨Z,Y⟩ := wide_products t B g u x y
  obtain ⟨L₀,V₀⟩ := collar_tail s e W₀ a b g z₀
  obtain ⟨F,Q₁⟩ := terminal_zero e g
  rw [← Q₁] at L₀ V₀
  have b₀ := (LastDisk.offset c c j).le
  have E := LastDisk.inside a₀ b₀ Z Y F L₀ V₀ P.pos
  refine ⟨P,⟨_,F,E⟩,?_,b₀,Z,Y⟩
  linarith only [L₀,mul_le_mul_of_nonneg_right E (sq_nonneg ‖dyn c k‖)]

public lemma collar_window (H : ℝ) :
    ∃ M : ℝ, 144 ≤ M ∧ 4*π < Rescaling.width M ∧
      2*(Real.log (2*32^2)+π) < Rescaling.width M ∧
      2*(Real.log (Punctures.cost H LastDisk.width)+π) < Rescaling.width M := by
  let M := max (2*32^2) (Punctures.cost H LastDisk.width)
  have t : 2*32^2 ≤ M := le_max_left _ _
  have u : Punctures.cost H LastDisk.width ≤ M := le_max_right _ _
  have b := Real.log_nonneg (show 1 ≤ M by linarith only [t])
  refine ⟨M,by linarith only [t],?_,?_,?_⟩
  · unfold Rescaling.width
    linarith only [b,Real.pi_pos]
  · unfold Rescaling.width
    linarith only [b,Real.pi_pos,Real.log_le_log (by norm_num) t]
  unfold Rescaling.width
  linarith only [b,Real.pi_pos,Real.log_le_log
    (one_pos.trans_le (Punctures.cost_one LastDisk.width_one H)) u]

end
end MandelbrotArea.Periods.Surgery.RootFloor
