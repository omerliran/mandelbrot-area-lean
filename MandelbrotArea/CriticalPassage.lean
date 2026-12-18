module

public import MandelbrotArea.PunctureCover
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
# Critical nonrecurrence gives at most one critical passage

The escaping points used as punctures can be taken near the boundary
of the filled set. Any continuum joining the critical value to one
of its later images hits that boundary by the return partition.
This also works before empty interior of the filled set is known.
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

public lemma escape_near (t : x ∈ frontier (body c)) (p : 0 < ε) :
    ∃ z ∈ ball x ε, z ∉ body c := by
  by_contra! h
  exact t.2 (mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _ p) h))

public lemma shelter (h : c ∈ M) (s : x ∉ body c) :
    ∃ U : Set ℂ, IsOpen U ∧ body c ⊆ U ∧ ∀ n, (quad c)^[n] x ∉ U := by
  refine ⟨{z | value c x < value c z},isOpen_lt continuous_const (value_cont c),?_,?_⟩
  · intro z m
    change value c x < value c z
    rw [(body_iff h).mp m]
    exact lt_of_le_of_ne (value_le _ _) (mt (body_iff h).mpr s)
  intro n
  change ¬ value c x < value c (point c x n)
  rw [value_iter]
  exact not_lt.mpr (pow_le_of_le_one (value_pos c x).le (value_le c x) (by positivity))

public lemma shelter_all (h : c ∈ M) (p : 0 < ε) :
    ∃ U : Set ℂ, IsOpen U ∧ body c ⊆ U ∧ ∀ x ∈ frontier (body c),
      ∃ z ∈ ball x ε, ∀ n, (quad c)^[n] z ∉ U := by
  have k := (body_compact h).of_isClosed_subset isClosed_frontier
    (body_compact h).isClosed.frontier_subset
  apply k.induction_on (p:=fun K ↦ ∃ U : Set ℂ, IsOpen U ∧ body c ⊆ U ∧
    ∀ x ∈ K, ∃ z ∈ ball x ε, ∀ n, (quad c)^[n] z ∉ U)
  · exact ⟨univ,isOpen_univ,subset_univ _,fun _ j ↦ j.elim⟩
  · rintro _ _ s ⟨U,o,u,t⟩
    exact ⟨U,o,u,fun x v ↦ t x (s v)⟩
  · rintro _ _ ⟨U,o,u,t⟩ ⟨V,q,v,w⟩
    refine ⟨U ∩ V,o.inter q,subset_inter u v,fun x b ↦ ?_⟩
    rcases b with j|j
    · obtain ⟨z,m,e⟩ := t _ j
      exact ⟨z,m,fun i y ↦ e i y.1⟩
    obtain ⟨z,m,e⟩ := w _ j
    exact ⟨z,m,fun i y ↦ e i y.2⟩
  intro x t
  obtain ⟨z,v,d⟩ := escape_near t (half_pos p)
  obtain ⟨U,o,s,q⟩ := shelter h d
  refine ⟨ball x (ε/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos p)),
    U,o,s,fun a y ↦ ⟨z,mem_ball.mpr ?_,q⟩⟩
  linarith [dist_triangle_right z a x,mem_ball.mp v,mem_ball.mp y]

public lemma obstruction (h : InfiniteReturns c) (p : 0 < δ)
    (v : ∀ i, δ ≤ ‖critical i c‖) (n : ℕ) :
    ∃ U, IsOpen U ∧ body c ⊆ U ∧ Obstruction c U n := by
  have d : 0 < δ^2/(2*10^n) := by positivity
  obtain ⟨U,o,s,w⟩ := shelter_all h.exceptional_mem.1 d
  refine ⟨U,o,s,fun k A a g i t ↦ ?_⟩
  obtain ⟨x,m,j⟩ := bridge h a g t
  obtain ⟨z,b,u⟩ := w x j
  refine ⟨z,u k,?_⟩
  have y : δ^2 ≤ dist (critical (i+1) c) c := by
    rw [critical_eq,iterate_succ_apply',← critical_eq,quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    exact pow_le_pow_left₀ p.le (v _) _
  have l := (lt_div_iff₀ (by positivity)).mp (mem_ball.mp b)
  rw [dist_comm z x] at l
  by_contra! e
  linarith [dist_triangle_right (critical (i+1) c) c z,e _ g x m,e _ t x m]

public theorem once (h : InfiniteReturns c) (p : 0 < δ)
    (v : ∀ i, δ ≤ ‖critical i c‖) :
    ∃ U, IsOpen U ∧ body c ⊆ U ∧ (∀ n, UniformAt c U n) ∧
      (∀ n y r g, Guard U y r → Pullback c y n r g →
        c ∈ g '' disk → ∀ i, critical (i+1) c ∉ g '' disk) := by
  obtain ⟨I,d⟩ := net
  obtain ⟨U,o,s,t⟩ := obstruction h p v I.card
  have q := uniform d t
  refine ⟨U,o,s,q,fun n y r g b a l i j ↦ ?_⟩
  have D : IsPreconnected (g '' disk) := (convex_ball _ _).isPreconnected.image g a.ana.continuousOn
  obtain ⟨_,e,_,d₁,_,d₂,r⟩ := t n _ D l i j
  exact r.not_ge (comparison d (q n) b a e d₁ d₂)

end
end MandelbrotArea.Periods.Renorm.Recurrence
