module

public import MandelbrotArea.StationaryComparison
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integral comparison along a forward orbit of charts

Read the orbit backwards for the pointwise path inequality. Reversing
the finite sum then charges the images from time zero through time
`p-1`. Injectivity is needed only on the compact integration set.
-/

open Set Filter Function MeasureTheory
open scoped Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z w : ℂ} {Ψ Q : ℂ → ℂ} {p j N : ℕ} {K : Set ℂ}

@[expose] public def forward (c : ℂ) (Ψ : ℂ → ℂ) (j : ℕ) :=
  (quad c)^[j] ∘ Ψ

@[expose] public def ForwardMultiplicity (c : ℂ) (p : ℕ) (Ψ : ℂ → ℂ) (K : Set ℂ) (N : ℕ) :=
  ∀ y, ((Finset.range p).filter fun j ↦ y ∈ forward c Ψ j '' K).card ≤ N

@[simp] public lemma forward_zero (c : ℂ) (Ψ : ℂ → ℂ) : forward c Ψ 0 = Ψ := rfl

public lemma forward_analytic (c : ℂ) (j : ℕ) (an : AnalyticOnNhd ℂ Ψ K) :
    AnalyticOnNhd ℂ (forward c Ψ j) K :=
  fun w hw ↦ (Renorm.iterate_entire c j _ (mem_univ _)).comp (an w hw)

/-- If the terminal point misses the cycle, all earlier points miss it too. -/
public lemma forward_avoids (eq : Invariant c z p Q)
    (away : ∀ i < p, forward c Ψ p w ≠ point c z i) (l : j ≤ p)
    (i : ℕ) (_ : i < p) : forward c Ψ j w ≠ point c z i := by
  intro he
  have iter : point c (forward c Ψ j w) (p-j) = forward c Ψ p w := by
    simp only [forward, comp_apply, point, ← iterate_add_apply, Nat.sub_add_cancel l]
  apply away ((p-j+i)%p) (Nat.mod_lt _ eq.pos)
  rw [← iter, he]
  have per : IsPeriodicPt (quad c) p z := eq.periodic
  unfold point
  rw [← iterate_add_apply, per.iterate_mod_apply]

public theorem forward_integrable (eq : Invariant c z p Q) (k : IsCompact K)
    (an : AnalyticOnNhd ℂ Ψ K)
    (away : ∀ w ∈ K, ∀ i < p, forward c Ψ p w ≠ point c z i) (l : j ≤ p) :
    IntegrableOn (pull Q (forward c Ψ j)) K := by
  refine ContinuousOn.integrableOn_compact k ?_
  intro w hw
  have a := forward_analytic c j an w hw
  have b := (eq.cont _ (forward_avoids eq (away w hw) l)).comp a.continuousAt
  exact ((a.deriv.continuousAt.pow 2).mul b).continuousWithinAt

private lemma reverse_path (eq : Invariant c z p Q) (an : AnalyticAt ℂ Ψ w)
    (away : ∀ i < p, forward c Ψ p w ≠ point c z i) :
    PullPath c Q p (fun j ↦ node c p Ψ j w) (fun j ↦ deriv (node c p Ψ j) w) := by
  refine ⟨fun i hi ↦ node_step _ _ i hi _, ?_, ?_⟩
  · intro i hi
    have a : AnalyticAt ℂ (node c p Ψ (i+1)) w :=
      (Renorm.iterate_entire c (p-(i+1)) _ (mem_univ _)).comp an
    have v := (quad_deriv c _).comp w a.differentiableAt.hasDerivAt
    exact (v.congr_of_eventuallyEq (Eventually.of_forall (node_step c Ψ i hi))).deriv
  intro i hi
  rw [node_step c Ψ i hi]
  apply eq.away _ (forward_avoids eq away (Nat.sub_le p (i+1)))
  intro k _ he
  have d : point c z (k+1) = node c p Ψ i w := by
    rw [point_step, ← he, node_step c Ψ i hi, quad, quad, neg_sq]
    rfl
  have per : IsPeriodicPt (quad c) p z := eq.periodic
  exact forward_avoids eq away (Nat.sub_le p i) _ (Nat.mod_lt (k+1) eq.pos)
    (d.symm.trans (per.iterate_mod_apply (k+1)).symm)

private lemma forward_pointwise (eq : Invariant c z p Q) (an : AnalyticAt ℂ Ψ w)
    (away : ∀ i < p, forward c Ψ p w ≠ point c z i) (l : j ≤ p) :
    ‖pull Q Ψ w‖ + ‖pull Q (forward c Ψ p) w - pull Q (forward c Ψ j) w‖ ≤
      ‖pull Q (forward c Ψ p) w‖ +
        ∑ i ∈ Finset.range p, ‖deriv (forward c Ψ i) w‖^2 * loss Q (forward c Ψ i w) := by
  have h := (reverse_path eq an away).partial_le (Nat.sub_le p j)
  change ‖pull Q (node c p Ψ p) w‖ +
    ‖pull Q (forward c Ψ p) w - pull Q (forward c Ψ (p-(p-j))) w‖ ≤
    ‖pull Q (forward c Ψ p) w‖ + cost Q c p Ψ w at h
  rw [node_last, Nat.sub_sub_self l] at h
  refine h.trans_eq (congrArg (_ + ·) ?_)
  rw [cost, pathCost, ← Finset.sum_range_reflect
    (fun i ↦ ‖deriv (forward c Ψ i) w‖^2 * loss Q (forward c Ψ i w))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show p-1-i = p-(i+1) by omega]
  rfl

/-- The full endpoint mass controls the starting mass together with
the discrepancy at any intermediate time, up to the integrated loss. -/
public theorem forward_initial (eq : Invariant c z p Q) (k : IsCompact K)
    (an : AnalyticOnNhd ℂ Ψ K) (inj : ∀ j ≤ p, InjOn (forward c Ψ j) K)
    (away : ∀ w ∈ K, ∀ i < p, forward c Ψ p w ≠ point c z i)
    (ov : ForwardMultiplicity c p Ψ K N) (l : j ≤ p) :
    mass Q Ψ K + error Q (forward c Ψ p) (forward c Ψ j) K ≤
      mass Q (forward c Ψ p) K + (N:ℝ) * ∫ x, loss Q x := by
  have start := forward_integrable eq k an away (Nat.zero_le p)
  rw [forward_zero] at start
  have last := forward_integrable eq k an away le_rfl
  have diff : IntegrableOn (fun w ↦ ‖pull Q (forward c Ψ p) w - pull Q (forward c Ψ j) w‖) K :=
    (last.sub (forward_integrable eq k an away l)).norm
  obtain ⟨it, gap⟩ := overlap_integral (x := forward c Ψ) k eq.int (loss_nn Q)
    (fun i _ ↦ forward_analytic c i an) (fun i hi ↦ inj i hi.le) ov
  have b := setIntegral_mono_on (start.norm.add diff) (last.norm.add it) k.measurableSet
    (fun w hw ↦ forward_pointwise eq (an w hw) (away w hw) l)
  simp only [Pi.add_apply] at b
  rw [integral_add start.norm diff, integral_add last.norm it] at b
  exact b.trans (add_le_add le_rfl gap)

end
end MandelbrotArea.Periods.Stationary
