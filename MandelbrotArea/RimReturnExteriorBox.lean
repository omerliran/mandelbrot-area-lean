module

public import MandelbrotArea.RimReturnExteriorVelocity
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
# Tracking only ratios of critical orbit values
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {f g h : ℂ → ℂ} {b' : ℕ → ℂ}
open Punctures Prefix Flight.Jet
namespace ExteriorLift
open MandelbrotArea.Periods.Ramified.Landing.FullPull.Exterior
variable {α η ρ : ℝ} {S : Set ℂ}

open Lift (change change_zero state_regular deep_of_stretch param_bound)

/-- The change of the log ratio suffices to continue the inverse. -/
@[expose] public def excursion (c : ℂ) (n i : ℕ) (a : ℂ) :=
  |stretch a n i - stretch c n i|

@[expose] public def box (c : ℂ) (n : ℕ) (η : ℝ) :=
  {a | ∀ i < n, excursion c n i a ≤ η*stretch c n i}

@[expose] public def frame (c : ℂ) (n : ℕ) (ρ η : ℝ) :=
  {a | ‖change c n a‖ ≤ ρ ∧ a ∈ box c n η}

public lemma continuous_excursion (p : Scale a n ‖critical n a‖ K) (y : i < n) :
    ContinuousAt (excursion c n i) a := by
  have v := norm_pos_iff.mpr (state_regular p y.le)
  have u := norm_pos_iff.mpr p.nz
  have m : ContinuousAt (fun z ↦ stretch z n i) a :=
    (Real.continuousAt_log (div_pos v u).ne').comp (f:=fun z ↦ ‖critical i z‖/‖critical n z‖)
      ((critical_entire i a).continuousAt.norm.div (critical_entire n a).continuousAt.norm u.ne')
  exact (m.sub continuousAt_const).abs

public lemma closed (h : ∀ a, ‖change c n a‖ ≤ ρ → Scale a n ‖critical n a‖ K) :
    IsClosed (frame c n ρ η) := by
  let S := {a | ‖change c n a‖ ≤ ρ}
  have u : IsClosed S := isClosed_le (continuousOn_univ.mp (Lift.analytic c n).continuousOn).norm
    continuous_const
  have m : frame c n ρ η =
      S ∩ ⋂ i : ℕ, ⋂ _ : i < n, {a | a ∈ S ∧ excursion c n i a ≤ η*stretch c n i} := by
    ext a
    simp only [mem_inter_iff,mem_iInter,mem_ofPred_eq,frame,box,S]
    exact ⟨fun ⟨p,q⟩ ↦ ⟨p,fun i l ↦ ⟨p,q i l⟩⟩,fun ⟨p,q⟩ ↦ ⟨p,fun i l ↦ (q i l).2⟩⟩
  rw [m]
  apply u.inter
  exact isClosed_iInter fun i ↦ isClosed_iInter fun l ↦
    u.isClosed_le (fun a j ↦ (continuous_excursion (h a j) l).continuousWithinAt) continuousOn_const

public lemma inner (h : Scale a n ‖critical n a‖ K) (d : ∀ i < n, 0 < stretch c n i)
    (u : 0 < η) (b : a ∈ box c n (η/2)) : box c n η ∈ 𝓝 a := by
  change ∀ᶠ x in 𝓝 a, ∀ i ∈ Iio n, excursion c n i x ≤ η*stretch c n i
  apply (eventually_all_finite (finite_Iio n)).mpr
  intro i l
  have p := mul_pos u (d _ l)
  have s : excursion c n i a < η*stretch c n i := by linarith only [b i l,p]
  exact ((continuous_excursion (c:=c) h l).eventually (gt_mem_nhds s)).mono
    (fun _ e ↦ le_of_lt e)

public lemma origin (p : Scale c n ‖critical n c‖ K) (d : ∀ i < n, 0 < stretch c n i)
    (u : 0 < η) (v : 0 < ρ) : c ∈ frame c n ρ η := by
  refine ⟨by rw [change_zero p,norm_zero]; exact v.le,?_⟩
  intro i l
  simp only [excursion,sub_self,abs_zero]
  exact (mul_pos u (d i l)).le

public lemma relative (d : 0 < stretch c n i) (w : η ≤ 1/2) (l : i < n)
    (h : a ∈ box c n η) :
    stretch c n i ≤ 2*stretch a n i ∧ stretch a n i ≤ 2*stretch c n i := by
  have v := abs_le.mp (h i l)
  have e := mul_le_mul_of_nonneg_right w d.le
  constructor <;> linarith only [d,e,v.1,v.2]

public lemma retain (d : ∀ i < n, 2*T ≤ stretch c n i) (u : 0 < T)
    (w : η ≤ 1/2) (h : a ∈ box c n η) (p : Scale a n r K) :
    Contacts.Deep a n T := by
  apply deep_of_stretch p
  intro i l
  have j := d i l
  linarith only [j,(relative (by linarith only [u,j]) w l h).1]

public lemma compact (l : 0 < n) (w : η ≤ 1/2)
    (q : ∀ a, ‖change c n a‖ ≤ ρ → Scale a n ‖critical n a‖ K)
    (d : ∀ i < n, 4 ≤ stretch c n i) : IsCompact (frame c n ρ η) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨closed q,(Metric.isBounded_iff_subset_closedBall (0:ℂ)).mpr ⟨2,?_⟩⟩
  rintro a ⟨p,b⟩
  exact mem_closedBall_zero_iff.mpr (param_bound l
    (retain (T:=2) (by norm_num; exact d) (by norm_num) w b (q a p)))

end ExteriorLift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
