module

public import MandelbrotArea.RamifiedEdge
public import MandelbrotArea.OrbitQuotient
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# The leading term at a collision in the quadratic parameter coordinate
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

public lemma puncture {F G : ℂ → ℂ} (h : ContinuousAt F 0) (k : ContinuousAt G 0)
    (e : ∀ u ∈ zone, F u = G u) : F 0 = G 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq (h.tendsto.mono_left nhdsWithin_le_nhds)
    (k.tendsto.mono_left nhdsWithin_le_nhds) (l := 𝓝[≠] (0:ℂ)) ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 8))]
    with u m t using e u ⟨m,mem_ball_zero_iff.mp t⟩

public lemma secant_value (l : (quad c)^[q] (quad c z) = 0) :
    critical q c = -secant c c (quad c z) q * z^2 := by
  have h := ReturnJet.secant_id c c (quad c z) q
  rw [(state _ _ _).1,(state _ _ _).1,l,sub_zero] at h
  rw [critical_eq,h,quad]
  ring

public lemma first_term (h : critical q a = 0) (y : g 0 = 0)
    (l : (quad (param a d u))^[q+1] (g u) = 0) (t : u ≠ 0) :
    d*dslope (critical q) a (param a d u) =
      -secant (param a d u) (param a d u) (quad (param a d u) (g u)) q *
        (dslope g 0 u)^2 := by
  rw [iterate_succ_apply] at l
  have p := sub_smul_dslope (critical q) a (param a d u)
  rw [smul_eq_mul,h,sub_zero,secant_value l,
    show param a d u-a=d*u^2 by rw [param,add_sub_cancel_left]] at p
  have j := sub_smul_dslope g 0 u
  rw [smul_eq_mul,y,sub_zero,sub_zero] at j
  apply mul_left_cancel₀ (pow_ne_zero 2 t)
  linear_combination p + secant (param a d u) (param a d u) (quad (param a d u) (g u)) q *
    (u*dslope g 0 u + g u) * j

public theorem tangent (h : critical q a = 0) (y : g 0 = 0) (k : AnalyticAt ℂ g 0)
    (l : ∀ u ∈ zone, (quad (param a d u))^[q+1] (g u) = 0) :
    d*deriv (critical q) a = -dyn a q * (deriv g 0)^2 := by
  have b := (param_ana a d 0).continuousAt
  have m : ContinuousAt (fun u ↦ d*dslope (critical q) a (param a d u)) 0 :=
    continuousAt_const.mul
      (((critical_entire q).analyticAt _).dslope.continuousAt.comp b)
  have s : ContinuousAt (fun u ↦ secant (param a d u) (param a d u)
      (quad (param a d u) (g u)) q) 0 :=
    (continuous_secant q).continuousAt.comp
      (b.prodMk (b.prodMk ((k.continuousAt.pow 2).add b)))
  have e := puncture m (s.neg.mul ((k.dslope (c := 0)).continuousAt.pow 2))
    (fun u v ↦ first_term h y (l u v) v.1)
  simpa [dslope_same,y,quad,secant_diag,dyn] using e

end
end MandelbrotArea.Periods.Ramified
