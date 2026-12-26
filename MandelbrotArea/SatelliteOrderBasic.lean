module

public import MandelbrotArea.SimpleDichotomy
public import MandelbrotArea.StationaryRegularity
public import MandelbrotArea.RadialSumPackingRadial
public import MandelbrotArea.PrimitiveCoverageMain
import all MandelbrotArea.SimpleCocycle
import Ray.Analytic.Analytic
import Mathlib.Topology.Order.LeftRight
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# A fixed external ray excludes a nontrivial contact cycle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open Julia Envelope Fan
variable {a c x w : ℂ} {d h p q i j r n : ℕ} {W : ℕ → ℂ} {U V K S : Set ℂ}
    {F χ g : ℂ → ℂ} {T : ℝ} {Q : ℕ → ℕ} {Y Z : ℕ → Set ℂ}

/-- If a landing ray is fixed, its single logarithm rules out any
nontrivial cycle of compact arms, even with no invariant arm. -/
public theorem fixed_ray_no_cycle (h₀ : InfiniteReturns c) (dp : 0 < d)
    (fix : (quad c)^[d] a = a) (unit : ‖w‖ = 1)
    (lim : Tendsto (Julia.path c w) (𝓝[>] 0) (𝓝 a))
    (angle : w^(2^d:ℕ) = w) (k : IsCompact S) (p : IsPreconnected S)
    (b : S ⊆ body c) (m : a ∈ S) (n : ∃ z ∈ S, z ≠ a)
    (hr : 1 < r) (ret : MapsTo (((quad c)^[d])^[r]) S S)
    (off : ∀ i : ℕ, ¬ r ∣ i → ∀ z ∈ S, ((quad c)^[d])^[i] z ∈ S →
        ((quad c)^[d])^[i] z = a) : False := by
  have mc := h₀.exceptional_mem.1
  let g := (quad c)^[d]
  have rep : 1 < ‖deriv g a‖ := by
    unfold g
    rw [(state _ _ _).2.deriv]
    exact Envelope.all_repelling h₀ dp fix
  have ag : AnalyticAt ℂ g a := iterate_entire c d a (mem_univ _)
  obtain ⟨χ,an,o,der,eqχ⟩ := linearize ag fix rep
  obtain ⟨curve,B₀,logB⟩ := Fan.landed_log mc unit lim
  have ray := Fan.landed_step mc unit fix
  rw [angle] at ray
  obtain ⟨L,el,step₀⟩ := Fan.compare (Access.periodic_body mc dp fix)
    ag.continuousAt fix an der eqχ (pow_pos two_pos _) curve
    (Fan.landed_zero _ _ _) ray logB logB
  obtain ⟨V,v,ct,ex⟩ := Fan.chart_domain an o der logB (Fan.landed_zero _ _ _)
  let F := Fan.chartLog χ a B₀
  have step : ∀ᶠ z in 𝓝 a, z ∈ body c → z ≠ a →
      F (g^[1] z) = F z + (1:ℕ) * L := by
    filter_upwards [v,step₀,eqχ] with z zv e t
    intro mem nz
    have ng : g z ≠ a := by
      have nc : χ z ≠ 0 := by
        intro y
        exact Complex.exp_ne_zero _ ((ex z ⟨⟨mem,zv⟩,nz⟩).trans (by rw [y,neg_zero]))
      intro y
      rw [y,o] at t
      exact mul_ne_zero (norm_pos_iff.mp (zero_lt_one.trans rep)) nc t.symm
    simpa only [iterate_one,Nat.cast_one,one_mul] using
      e mem nz (Tip.bounded.advance mem d) ng
  have jp : 0 < (1 : ℕ) := one_pos
  have ln : L ≠ 0 := by
    intro bad
    rw [← el,bad,Complex.exp_zero,norm_one] at rep
    exact rep.false
  have rp := zero_lt_one.trans hr
  have gt : Tendsto g (𝓝 a) (𝓝 a) := by
    simpa only [g,fix] using ag.continuousAt.tendsto
  obtain ⟨U,u,same⟩ := match_orbit rep ag.continuousAt fix an o der eqχ
  obtain ⟨R,Rp,w⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem u v) an.eventually_analyticAt)
  let T := S ∩ closedBall a R
  have t : T ⊆ body c ∩ V := fun z q ↦ ⟨b q.1,(w q.2).1.2⟩
  have dχ : ContinuousOn χ T := fun z q ↦
    (show AnalyticAt ℂ χ z from (w q.2).2).continuousAt.continuousWithinAt
  have st : T \ {a} ⊆ (body c ∩ V) \ {a} := sdiff_subset_sdiff_left t
  have nz (z) (q : z ∈ T \ {a}) : χ z ≠ 0 := by
    intro bad
    exact Complex.exp_ne_zero _ ((ex z (st q)).trans (by rw [bad,neg_zero]))
  have act : MapsTo g (body c) (body c) := fun _ y ↦ Tip.bounded.advance y d
  have mem := closedBall_mem_nhds a Rp
  have push := outward rp jp el rep gt act o eqχ step b ret mem nz
  let P := fun z ↦ Complex.exp (pitch r L * F z)
  have dP : ContinuousOn P (T \ {a}) := (continuousOn_const.fun_mul (ct.mono st)).cexp
  have compact : IsCompact (P '' (T \ {a})) :=
    compact_projection (k.inter_right isClosed_closedBall) dχ o nz dP push
  have useU : T \ {a} ⊆ U := fun _ q ↦ (w q.1.2).1.1
  obtain ⟨H,f,jh⟩ := projection_log (g := g) hr ln el compact
    (fun z m ↦ ex z (st m))
    (fun z q y l ↦ same z (useU q) y (useU l))
    (fun i l z q x ↦ x.2 (off i l z q.1.1 x.1.1))
  obtain ⟨B,co,ma,inc,more⟩ := small_continuum k p m n mem
  have si : B \ {a} ⊆ T \ {a} := sdiff_subset_sdiff_left inc
  exact collapse (pitch_ne rp ln) co ma more (dχ.mono inc) o
    (ct.mono (si.trans st)) (fun z l ↦ ex z (st (si l))) compact
    (fun _ x ↦ mem_image_of_mem P (si x)) f jh

end
end MandelbrotArea.Periods.Renorm.Coverage
