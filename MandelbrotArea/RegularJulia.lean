module

public import MandelbrotArea.RegularExpansion
public import MandelbrotArea.NearbyCoverage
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
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Empty interior and expansion for nonrecurrent Julia parameters

The extension of expansion uses no periodic component or wandering
domain classification. Bound future derivatives by choosing approximate
maxima, then apply expansion on or off the postcritical closure.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Recurrence
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

namespace Nonrecurrent
variable (s : Nonrecurrent c)
include s

public theorem unbounded (k : x ∈ body c) (a : ∀ i, point c x i ≠ 0) (B : ℝ) :
    ∃ i, B < ‖mulAt c x i‖ := by
  by_contra! h
  choose N d e using maxima (Expansion.positive a) h
  have b : 0 < B := (Expansion.positive a 0).trans_le (h _)
  obtain ⟨z,_,φ,m,u⟩ := (body_compact s.mem).tendsto_subseq
    (x:=fun j ↦ point c x (N j)) (fun _ ↦ forward k _)
  have l : Tendsto N atTop atTop := tendsto_atTop_mono d tendsto_id
  have t : z ∈ closure (post c) := by
    by_contra v
    obtain ⟨r,p,f⟩ := disjoint_disk v
    obtain ⟨j,w,q⟩ := (((l.comp m.tendsto_atTop).eventually (carry p f (s.large v) b)).and
      (Metric.tendsto_nhds.mp u (r/4) (by positivity))).exists
    exact (w x q).not_ge (h _)
  obtain ⟨i,y⟩ := s.growth t 2
  have v := ((weight_continuous i).norm.tendsto (c,z)).comp (tendsto_const_nhds.prodMk_nhds u)
  obtain ⟨j,jh⟩ := (v.eventually_const_lt y).exists
  have g := e (φ j) i
  rw [NeutralCycle.weight_add,norm_mul] at g
  exact jh.not_ge (le_of_mul_le_mul_right g (Expansion.positive a _))

public theorem empty : interior (body c) = ∅ := by
  refine eq_empty_of_forall_notMem fun x m ↦ ?_
  obtain ⟨B,b⟩ := interior_bound m
  obtain ⟨i,u⟩ := s.unbounded (interior_subset m)
    (fun i e ↦ s.julia.2 (e ▸ interior_forward m i)) B
  exact u.not_ge (b _)

public theorem active : Active c (closure (post c)) := by
  have a := s.post_boundary.trans (body_compact s.mem).isClosed.frontier_subset
  have k := (body_compact s.mem).of_isClosed_subset isClosed_closure a
  have f : solid (closure (post c)) ⊆ closure (post c) := by
    intro z t
    by_contra d
    have l := interior_mono ((Envelope.mono a).trans (body_full c)) (room t isClosed_closure d)
    rw [s.empty] at l
    exact l
  exact ⟨⟨isClosed_closure,exterior k f,fun i ↦ subset_closure ⟨i,rfl⟩,
    fun m ↦ Separation.far (a m)⟩,s.mem,fun _ b ↦ s.growth b 2⟩

public theorem shrinking : Shrinking c := by
  obtain ⟨_,d⟩ := s.shield
  exact d.shrinking s.empty

public theorem repels (p : 0 < i) (e : point c x i = x) : 1 < ‖mulAt c x i‖ := by
  by_cases h : x ∈ closure (post c)
  · obtain ⟨_,d⟩ := s.shield
    obtain ⟨r,a,k⟩ := d.grows_near (s.post_boundary h) two_pos
    obtain ⟨N,f⟩ := eventually_atTop.mp k
    have t := f (i*N) (Nat.le_mul_of_pos_left N p) x h (by
      rw [point,iterate_mul,iterate_fixed e,dist_self]; exact a)
    rw [NeutralCycle.weight_pow e,norm_pow] at t
    exact lt_of_not_ge fun u ↦ (by norm_num : ¬(2:ℝ) ≤ 1)
      (t.trans (pow_le_one₀ (norm_nonneg _) u))
  exact large_period (s.large h) p e

end Nonrecurrent

end
end MandelbrotArea.Periods.Renorm.Recurrence
