module

public import MandelbrotArea.ExpansionDomain
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.QuotientCycle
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Every bounded orbit avoiding zero at a postcritically finite parameter

If all initial derivatives are bounded, choose arbitrarily late times
when no later derivative is more than twice as large. Any limit of
these endpoints belongs to the postcritical set by inverse contraction.
Expansion there contradicts the choice of times.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Expansion
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}

open NeutralCycle

public lemma weight_continuous (k : ℕ) :
    Continuous (fun w : ℂ × ℂ ↦ mulAt w.1 w.2 k) := (continuous_orbit k).snd

public lemma point_continuous (k : ℕ) :
    Continuous (fun w : ℂ × ℂ ↦ point w.1 w.2 k) := by
  simp only [point,← (state _ _ _).1]
  exact (continuous_orbit k).fst

public lemma maxima {u : ℕ → ℝ} (p : ∀ i, 0 < u i) (b : ∀ i, u i ≤ B) (N : ℕ) :
    ∃ j ≥ N, ∀ k, u (k+j) ≤ 2*u j := by
  let A := u '' Ici N
  have s : BddAbove A := ⟨B,by rintro _ ⟨i,_,rfl⟩; exact b _⟩
  have a : u N ∈ A := ⟨N,self_mem_Ici,rfl⟩
  have v := (p N).trans_le (le_csSup s a)
  obtain ⟨_,⟨j,l,rfl⟩,d⟩ := exists_lt_of_lt_csSup (show A.Nonempty from ⟨_,a⟩)
    (show sSup A/2 < sSup A by linarith)
  change N ≤ j at l
  refine ⟨j,l,fun k ↦ (le_csSup s (show u (k+j) ∈ A from
    ⟨k+j,l.trans (Nat.le_add_left _ _),rfl⟩)).trans (by linarith)⟩

public lemma positive (h : ∀ i, point c x i ≠ 0) (i : ℕ) : 0 < ‖mulAt c x i‖ := by
  induction i with
  | zero => simp [mulAt,orbit]
  | succ i ih =>
    rw [mulAt_step,norm_mul,norm_mul]
    exact mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr (h _))) ih

public structure Active (c : ℂ) (P : Set ℂ) : Prop extends Region c P where
  mem : c ∈ M
  grows : ∀ z ∈ P, ∃ i, 2 < ‖mulAt c z i‖

public theorem Active.unbounded (s : Active c P)
    (k : ∀ i, ‖point c x i‖ ≤ 2) (a : ∀ i, point c x i ≠ 0) (B : ℝ) :
    ∃ i, B < ‖mulAt c x i‖ := by
  by_contra! h
  choose N d e using maxima (positive a) h
  have b : 0 < B := (positive a 0).trans_le (h _)
  obtain ⟨z,_,φ,m,u⟩ := (isCompact_closedBall (0:ℂ) 2).tendsto_subseq
    (x := fun j ↦ point c x (N j)) (fun j ↦ mem_closedBall_zero_iff.mpr (k _))
  have l : Tendsto N atTop atTop := tendsto_atTop_mono d tendsto_id
  have t : z ∈ P := by
    by_contra v
    obtain ⟨r,p,o⟩ := s.toRegion.uniform s.mem v b
    obtain ⟨j,w,f⟩ := (((l.comp m.tendsto_atTop).eventually o).and
      (Metric.tendsto_nhds.mp u r p)).exists
    exact (w x f).not_ge (h _)
  obtain ⟨i,y⟩ := s.grows z t
  have v := ((weight_continuous i).norm.tendsto (c,z)).comp (tendsto_const_nhds.prodMk_nhds u)
  obtain ⟨j,jh⟩ := (v.eventually_const_lt y).exists
  have g := e (φ j) i
  rw [weight_add,norm_mul] at g
  exact jh.not_ge (le_of_mul_le_mul_right g (positive a _))

public theorem finite_active (h : ReturnJet.finiteCritical c) (v : c ∉ centers) :
    Active c (post c) := by
  have p := (CenterCount.finite_boundary h v).2
  obtain ⟨i,r⟩ := CenterCount.eventually_periodic h
  obtain ⟨q,l,w⟩ := mem_periodicPts.mp r
  refine ⟨finite_region h,h.mem,?_⟩
  rintro _ ⟨j,rfl⟩
  have y : IsPeriodicPt (quad c) q (point c (critical j c) i) := by
    have t := w.apply_iterate (j+1)
    unfold point at t ⊢
    rw [← zero_start,← iterate_add_apply,Nat.add_comm,iterate_add_apply]
    exact t
  have a : ∀ k, point c (critical j c) k ≠ 0 := by
    intro k e
    unfold point at e
    rw [critical_eq,← iterate_add_apply,← critical_eq] at e
    exact v ⟨_,e⟩
  have g : 1 < ‖mulAt c (point c (critical j c) i) q‖ :=
    p q l _ ((state _ _ _).1.trans y.eq)
  obtain ⟨k,m⟩ := pow_unbounded_of_one_lt (2/‖mulAt c (critical j c) i‖) g
  refine ⟨q*k+i,?_⟩
  dsimp only
  rw [weight_add,weight_pow y.eq,norm_mul,norm_pow]
  exact (div_lt_iff₀ (positive a i)).mp m

end
end MandelbrotArea.Periods.Renorm.Expansion
