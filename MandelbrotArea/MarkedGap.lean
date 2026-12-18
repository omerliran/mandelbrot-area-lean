module

public import MandelbrotArea.MarkedSlope
public import MandelbrotArea.LateSlope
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
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A quadratic gap estimate using only the continued root at a center
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Marked
open Carve

namespace Based
variable (h : Based a R n g)
include h

public theorem slope (l : i < n) :
    windowRadius R * ‖1-deriv g a‖ ≤ 3*‖critical i a‖^2 := by
  have b := window_sub (a:=a) h.pos
  have d := Graphs.single (window_pos h.pos) (h.pull.ana.mono b) h.base
    ((h.hol l).mono b) (fun _ m ↦ h.off l _ (b m)) (B:=2) (by
      intro z m
      linarith only [h.control m l,dist_triangle_left (g z) (post g i z) z,
        dist_nonneg (x:=z) (y:=g z)])
  unfold post at d
  rw [Rigidity.meet h.base,return_offset,show (1:ℝ)+2=3 by norm_num] at d
  exact d

public theorem quadratic_gap (l : i < n) :
    R*‖centerDerivative a n‖ ≤ (10^229)^4*(‖critical i a‖*‖dyn a n‖)^2 := by
  have v := h.pull.crossing_at (k:=0) h.pos h.base (by simpa using h.first.earlier)
  simp only [Nat.zero_add,critical,deriv_id,show dyn a 0 = 1 from rfl,one_mul] at v
  rw [centerDerivative,v,norm_mul,norm_mul,norm_mul,Complex.norm_two]
  have b := h.slope l
  unfold windowRadius innerRadius at b
  linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg ‖dyn a n‖),
    sq_nonneg (‖critical i a‖*‖dyn a n‖)]

end Based

public theorem gap_of_clear (p : 0 < R) (v : R ≤ 1) (e : critical n a = 0)
    (b : clear a R n) (l : i < n) :
    R*‖centerDerivative a n‖ ≤ (10^229)^4*(‖critical i a‖*‖dyn a n‖)^2 := by
  obtain ⟨g,k,w⟩ := moving b le_rfl ((critical_eq _ _).symm.trans e) p
  exact (show Based a R n g from ⟨p,v,k,w⟩).quadratic_gap l

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
