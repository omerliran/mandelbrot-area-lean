module

public import MandelbrotArea.ShapeWeightLimit
public import MandelbrotArea.ShapeArea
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
The unweighted radial sum from components near a single sequence of real centers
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

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

@[expose] public def localAtom (H : ↑components) (w : ℂ) :=
  (-2:ℂ) * ((∑' k, localShare H k w : ℝ) : ℂ)

@[expose] public def radialTotal := ∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w

public lemma radial_eq : radialTotal = -2*(volume.real attracting:ℂ) := by
  simpa only [moment,pow_zero,one_mul,radialTotal] using moment_zero

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {U : ι → ↑components} {radii : ι → ℝ}

public theorem uniform_atoms (v : ∀ᶠ i in l, Window (U i) (radii i))
    (h : Tendsto (fun i ↦ radii i * jac (U i)) l atTop) :
    TendstoUniformlyOn (fun i ↦ localAtom (U i)) scaledRadial l {w : ℂ | ‖w‖ = 1} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε p
  filter_upwards [(weight_limit v h).eventually_lt_const (half_pos p)] with i b
  intro w t
  rw [dist_comm,dist_eq_norm,scaledRadial_eq t,localAtom,← mul_sub,norm_mul,norm_neg,
    Complex.norm_two,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  linarith only [b,weight_error (U i) w]

public theorem total_from_centers [l.NeBot] (v : ∀ᶠ i in l, Window (U i) (radii i))
    (h : Tendsto (fun i ↦ radii i * jac (U i)) l atTop) :
    HasSum (fun k ↦ -2 * ((limUnder l (fun i ↦ mass (U i) k) : ℝ) : ℂ)) radialTotal := by
  rw [radial_eq]
  apply HasSum.congr_fun ((Complex.ofRealCLM.hasSum original_sum.1).mul_left (-2))
  intro k
  rw [(mass_limit v h k).limUnder_eq]
  rfl

public theorem extraction :
    ∃ U : ℕ → ↑components, (∀ n, period (U n) = n+3) ∧
      TendstoUniformlyOn (fun n ↦ localAtom (U n)) scaledRadial atTop {w : ℂ | ‖w‖ = 1} ∧
      HasSum (fun k ↦ -2 * ((limUnder atTop (fun n ↦ mass (U n) k) : ℝ) : ℂ)) radialTotal := by
  obtain ⟨V,m,g⟩ := exists_family
  have t := Eventually.of_forall (f:=atTop) (fun n ↦ (m n).2)
  exact ⟨V,fun n ↦ (m n).1,uniform_atoms t g,total_from_centers t g⟩

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
