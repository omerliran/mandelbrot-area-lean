module

public import MandelbrotArea.TwinTrap
public import MandelbrotArea.AllSatellites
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
# A multiplier chart forced by the trapping disk

Critical values stay in the disk at multiples of the return time.
An open set containing the whole attracting cycle eventually contains
all those iterates, so some phase of the cycle belongs to the disk.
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

public lemma captured_in_disk (p : 0 < q) (a : Attracts c y k)
    (u : MapsTo ((quad c)^[q]) (closedBall c r) (closedBall c r)) (b : 0 ≤ r) :
    ∃ z ∈ closedBall c r, (quad c)^[k] z = z ∧ mulAt c z k = mulAt c y k := by
  have w : ∃ i < k, (quad c)^[i] y ∈ closedBall c r := by
    by_contra! h
    obtain ⟨N,e⟩ := eventually_atTop.mp (a.captured isClosed_closedBall.isOpen_compl h)
    apply e (q*N) (Nat.le_mul_of_pos_left _ p)
    rw [iterate_mul]
    exact u.iterate N (mem_closedBall_self b)
  obtain ⟨i,_,t⟩ := w
  refine ⟨_,t,?_,NeutralCycle.weight_turn (c:=c) (p:=y) a.pos a.fix i⟩
  rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply,a.fix]

public theorem trap_chart_bound {ε : ℝ} (p : 0 < q) (b : 0 < r) (l : r < R)
    (u : MapsTo ((quad c)^[q]) (ball c R) (closedBall c r))
    (y : ∀ z ∈ closedBall c r, ∀ i < q, (quad c)^[i+1] z = z → ‖mulAt c z (i+1)‖ ≤ ε) :
    ∃ H : ↑components, period H ≤ q ∧ ∃ w, ‖w‖ ≤ ε ∧ Dirichlet.g H w = c := by
  have t := disk_attracts b l u
  have v : c ∈ attracting := mem_iUnion.mpr ⟨_,t⟩
  rw [← components_cover] at v
  obtain ⟨H,d⟩ := mem_iUnion.mp v
  have j : period H ≤ q := le_of_not_gt fun h ↦ (mem_layer.mp (period_spec H d)).2 q h t
  rw [← Dirichlet.image H] at d
  obtain ⟨w,rw',rfl⟩ := d
  obtain ⟨a,e⟩ := (inverseBranch (central H)).multiplier rw'
  have o : index (central H)+1 = period H := by
    rw [index,central_spec,Nat.sub_add_cancel (period_pos _)]
  obtain ⟨z,h,n,g⟩ := captured_in_disk p a (u.mono_left (closedBall_subset_ball l)) b.le
  have d := y z h (index (central H)) (by omega) n
  rw [Dirichlet.g,g] at d
  exact ⟨_,j,w,by rwa [mulAt,e] at d,rfl⟩

public theorem trap_chart (p : 0 < q) (b : 0 < r) (l : r < R)
    (u : MapsTo ((quad c)^[q]) (ball c R) (closedBall c r))
    (y : ∀ z ∈ closedBall c r, ∀ i < q, (quad c)^[i+1] z = z → ‖mulAt c z (i+1)‖ ≤ 1/2) :
    ∃ H : ↑components, period H ≤ q ∧ ∃ w, ‖w‖ ≤ 1/2 ∧ Dirichlet.g H w = c := by
  exact trap_chart_bound p b l u y

public theorem TwinDisk.chart (u : TwinDisk c x v R j) (d : v ≠ 0)
    (a : v^2+c = x) (h : 100000000000000 * ‖v‖^2 < R) (b : (quad c)^[j] x = 0) :
    ∃ H : ↑components, period H ≤ j+1 ∧ ∃ w, ‖w‖ ≤ 1/2 ∧ Dirichlet.g H w = c := by
  have y := norm_pos_iff.mpr d
  apply trap_chart (Nat.succ_pos _) (by positivity)
    (by unfold Rigidity.safe; linarith [sq_nonneg ‖v‖]) (u.trap d a h b)
  exact fun z m i l ↦ u.periodic d a h m (Nat.le_of_lt_succ l)

end
end MandelbrotArea.Periods.Renorm.Visits
