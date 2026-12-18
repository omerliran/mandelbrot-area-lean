module

public import MandelbrotArea.ShrinkEverywhere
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
# Nonrecurrent critical points on the Julia set

Only one escaping point near the critical value is needed to prevent
a second critical passage. The postcritical orbit may be infinite.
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

public structure Nonrecurrent (c : ℂ) : Prop where
  mem : c ∈ M
  julia : (0:ℂ) ∈ frontier (body c)
  away : (0:ℂ) ∉ closure (post c)

public theorem make_shield (l : c ∈ M) (p : 0 < δ)
    (v : ∀ i, δ ≤ ‖critical i c‖) {I : Finset ↥(closedBall (0:ℂ) 1)} (d : Net I)
    (b : z ∈ ball c (δ^2/(10^I.card+1))) (m : z ∉ body c) :
    ∃ U, Shield c U := by
  obtain ⟨U,o,a,u⟩ := shelter l m
  have e : Obstruction c U I.card := by
    intro k A _ g i t
    refine ⟨z,u k,_,t,c,g,?_⟩
    have y : δ^2 ≤ dist (critical (i+1) c) c := by
      rw [critical_eq,iterate_succ_apply',← critical_eq,quad,dist_eq_norm,
        add_sub_cancel_right,norm_pow]
      exact pow_le_pow_left₀ p.le (v _) _
    have l := (lt_div_iff₀ (by positivity)).mp (mem_ball.mp b)
    rw [dist_comm z c] at l
    linarith [dist_triangle (critical (i+1) c) z c,dist_comm z c]
  have q := uniform d e
  refine ⟨U,l,o,a,q,fun n y r g k f l i j ↦ ?_⟩
  have D : IsPreconnected (g '' disk) := (convex_ball _ _).isPreconnected.image g f.ana.continuousOn
  obtain ⟨_,v,_,d₁,_,d₂,r⟩ := e n _ D l i j
  exact r.not_ge (comparison d (q n) k f v d₁ d₂)

namespace Nonrecurrent
variable (s : Nonrecurrent c)
include s

public lemma gap : ∃ r, 0 < r ∧ ∀ i, r ≤ ‖critical i c‖ := by
  obtain ⟨r,p,a⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl _ s.away
  exact ⟨r,p,fun i ↦ le_of_not_gt fun q ↦
    a (mem_ball_zero_iff.mpr q) (subset_closure ⟨i,rfl⟩)⟩

public lemma post_boundary : closure (post c) ⊆ frontier (body c) := by
  apply closure_minimal _ isClosed_frontier
  rintro _ ⟨i,rfl⟩
  refine ⟨subset_closure ((region s.mem).orbit _),fun m ↦ s.julia.2 ?_⟩
  have h := (cont_point c (i+1)).continuousAt (x:=0)
  rw [ContinuousAt,point,zero_start] at h
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
    (h (mem_interior_iff_mem_nhds.mp m)) ?_)
  intro z a
  change point c z (i+1) ∈ body c at a
  have l := (body_iff s.mem).mp a
  rw [value_iter] at l
  exact (body_iff s.mem).mpr ((value_le c z).eq_or_lt.resolve_right fun r ↦
    (pow_lt_one₀ (value_pos c z).le r (by positivity : (2:ℕ)^(i+1) ≠ 0)).ne l)

public theorem shield : ∃ U, Shield c U := by
  obtain ⟨δ,p,v⟩ := s.gap
  obtain ⟨I,d⟩ := net
  have h : c ∈ frontier (body c) := s.post_boundary (subset_closure ⟨0,rfl⟩)
  obtain ⟨z,b,m⟩ := escape_near h (by positivity : 0 < δ^2/(10^I.card+1))
  exact make_shield s.mem p v d b m

end Nonrecurrent

end
end MandelbrotArea.Periods.Renorm.Recurrence
