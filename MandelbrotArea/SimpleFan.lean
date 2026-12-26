module

public import MandelbrotArea.SimplePush
public import MandelbrotArea.SimpleSaturation
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Exclusion of contact with cyclic fans
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
open Envelope Julia Fan

/-- A connected invariant subset of the filled Julia set cannot
accumulate at a repelling vertex which cycles distinct compact arms
through a common contact. This applies even when neither the set
nor the arms have local connectivity. -/
public theorem no_fan {c : ℂ} {d : ℕ} (h : InfiniteReturns c) (dp : 0 < d) :
    NoFan c d := by
  intro a A S r fix cp sub miss acc inv k p b m n hr ret off
  let g := (quad c)^[d]
  have rep : 1 < ‖deriv g a‖ := by
    unfold g
    rw [(state _ _ _).2.deriv]
    exact Envelope.all_repelling h dp fix
  have ag : AnalyticAt ℂ g a := iterate_entire c d a (mem_univ _)
  obtain ⟨χ,an,o,der,conj⟩ := linearize ag fix rep
  obtain ⟨j,L,F,V,jp,el,v,ct,ex,step⟩ :=
    cocycle h.exceptional_mem.1 dp fix rep an o der conj cp sub miss acc inv
  have ln : L ≠ 0 := by
    intro bad
    rw [← el,bad,Complex.exp_zero,norm_one] at rep
    exact rep.false
  have rp := zero_lt_one.trans hr
  have gt : Tendsto g (𝓝 a) (𝓝 a) := by
    simpa only [g,fix] using ag.continuousAt.tendsto
  obtain ⟨U,u,same⟩ := match_orbit rep ag.continuousAt fix an o der conj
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
  have push := outward rp jp el rep gt act o conj step b ret mem nz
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

/-- All wrong groups are avoided even after closing the union of
central inverse components. -/
public theorem Grouping.saturate {c x : ℂ} {q d : ℕ} {S T : Set ℂ}
    (g : Grouping c q S d x) (s : Level c q S T)
    (h : InfiniteReturns c) (ne : d ≠ q) :
    Saturated c d (piece c q S d) (saturation c d (piece c q S d 0)) :=
  g.saturated s h ne (no_fan h g.pos)

end
end MandelbrotArea.Periods.Renorm.Coverage
