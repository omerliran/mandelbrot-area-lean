module

public import MandelbrotArea.SurgeryRootFloorFirstPair
public import MandelbrotArea.SurgeryRootFloorOlderHit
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
# Simultaneous estimates at both ends of a contact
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

/-- Some contact has bounded time-weighted derivative at its order,
as well as a bounded unweighted derivative at its endpoint. -/
public theorem timed_hit (s : c ∉ attracting) (a : n ≤ 2*t)
    (F : ¬ CappedFree c (critical n c) t n R) :
    ∃ j k, (j,k) ∈ obstructionPairs c n t R ∧ timed c k ≤ 516*timed c n := by
  obtain ⟨j,k,u,H⟩ := first_pair s F
  obtain ⟨o,_,_,_,d,_,g,z,G⟩ := pair_membership.mp u
  obtain ⟨l,b⟩ := hit_width s n G
  have Y := H.comparison s (half_pos l) a (G.prior.le.trans o)
  refine ⟨j,k,u,?_⟩
  apply le_of_mul_le_mul_left _ (half_pos l)
  linarith only [Y,mul_le_mul_of_nonneg_right b (timed_nonneg c n)]

public theorem CappedFree.move (h : CappedFree c (critical n c) b n R)
    (a : dist (critical n c) y ≤ r) (w : 2*r ≤ R) :
    CappedFree c y b n r := by
  intro j k d g z l m p u e G
  have t := dist_nonneg.trans a
  exact h l m (by linarith only [w,a,p,dist_triangle_right (critical j c) (critical n c) y])
    u (by linarith only [e,t,w]) G

public theorem CappedFree.pull (H : CappedFree c y (max t (n-t)) n (2*r)) (p : 0 < r) :
    CappedSegments c y t n r ∧ ¬ OlderHit c y t n r := by
  have h : CappedFree c y t n r := by
    intro j k d g z l b m u e
    exact H l b (by linarith only [m,p]) (u.trans_le (le_max_left ..))
      (by linarith only [e,p])
  refine ⟨h.segments p,?_⟩
  rintro ⟨l,o,b,k,_,a,_,u,d,v,g,z,J⟩
  exact H o b (by linarith only [u,v,J.interior,
    dist_triangle_right (critical l c) y (critical k c),dist_comm (critical k c) (critical l c),dist_comm (critical k c) y]) (by omega)
    (by linarith only [p,v]) J

end
end MandelbrotArea.Periods.Surgery.RootFloor
