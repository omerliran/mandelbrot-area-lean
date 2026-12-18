module

public import MandelbrotArea.SatelliteStep
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Zero area for a class of infinite satellite chains

Both the limit point and the shrinking interior disks are obtained
from the marks and the one-step inequalities. For the area-zero
conclusion the continuation radii may decay without a prescribed rate.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

open Arc

@[expose] public def Chain (V : ℕ → ↑components) (r : ℕ → ℝ) :=
  ∀ n, Step (V n) (V (n+1)) (r n)

@[expose] public def Lands (V : ℕ → ↑components) (c : ℂ) :=
  Tendsto (fun n ↦ rootPoint (V n)) atTop (𝓝 c)

public theorem root_closure (U : ↑components) : rootPoint U ∈ closure U.val := by
  have m : MapsTo (extended U) (ball 0 1) U.val := by
    intro z hz
    rw [restrict U hz]
    exact (Dirichlet.image U) ▸ mem_image_of_mem _ hz
  have a : (1:ℂ) ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.mpr norm_one.le
  exact mem_closure_iff_frequently.mpr ((at_circle U norm_one.le).continuousAt.tendsto.frequently
    ((mem_closure_iff_frequently.mp a).mono (fun _ h ↦ m h)))

namespace Chain
variable {V : ℕ → ↑components} {r : ℕ → ℝ} {c : ℂ} (h : Chain V r)
include h

public lemma inj : Injective V := by
  have t : StrictMono (fun i ↦ period (V i)) :=
    strictMono_nat_of_lt_succ (fun i ↦ (h i).longer)
  exact fun _ _ e ↦ t.injective (congrArg period e)

public lemma contracts (j : ℕ) : reach (V (j+1)) (r (j+1)) ≤ reach (V j) (r j)/4 :=
  (h j).contract (h (j+1)).disk.le

public lemma steps (n j : ℕ) :
    dist (rootPoint (V (j+n))) (rootPoint (V (j+1+n))) ≤
      (reach (V n) (r n)/2)*(1/4:ℝ)^j := by
  have t : reach (V (j+n)) (r (j+n)) ≤ reach (V n) (r n)*(1/4:ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_add,pow_succ]
      linarith only [ih,h.contracts (j+n)]
  rw [Nat.succ_add]
  exact (h (j+n)).shift.trans (by linarith)

public theorem converges : ∃ c, Lands V c := by
  apply cauchySeq_tendsto_of_complete
  exact cauchySeq_of_le_geometric (1/4) (reach (V 0) (r 0)/2)
    (by norm_num) (fun j ↦ h.steps 0 j)

public lemma tail (l : Lands V c) (n : ℕ) :
    dist c (rootPoint (V n)) ≤ reach (V n) (r n) := by
  have t := dist_le_of_le_geometric_of_tendsto₀ (1/4) (reach (V n) (r n)/2)
    (f:=fun j ↦ rootPoint (V (j+n))) (by norm_num) (h.steps n)
    (l.comp (tendsto_add_atTop_nat n))
  rw [zero_add,dist_comm] at t
  rw [le_div_iff₀ (by norm_num)] at t
  linarith [(h n).pos]

public lemma access (l : Lands V c) (n : ℕ) : AccessAt (V n) c 1 (r n) :=
  ⟨(h n).disk,h.tail l n⟩

public theorem disks (l : Lands V c) : NearDisks c V :=
  frequent_access h.inj (Frequently.of_forall fun n ↦ ⟨1,r n,h.access l n⟩)

public theorem exceptional (l : Lands V c) : c ∈ Periods.exceptional := by
  have cm : IsClosed M := by rw [M_eq_multibrot]; exact isCompact_multibrot.isClosed
  exact ⟨cm.mem_of_tendsto l (Eventually.of_forall fun i ↦
    cm.closure_subset_iff.mpr (component_sub (V i)) (root_closure _)),(h.disks l).outside⟩

public theorem coverage (l : Lands V c) {K : ℝ} (p : 0 < K)
    (v : ∀ n : ℕ, Real.exp (-(K*(n+1))) ≤ r n) : Ample c :=
  access_coverage V h.inj p fun n ↦ ⟨1,r n,h.access l n,v n⟩

end Chain

public theorem chain_null : volume {c | ∃ V r, Chain V r ∧ Lands V c} = 0 := by
  apply measure_mono_null _ disks_null
  rintro c ⟨V,_,h,l⟩
  exact ⟨V,h.disks l⟩

end NeutralCycle

end
end MandelbrotArea.Periods
