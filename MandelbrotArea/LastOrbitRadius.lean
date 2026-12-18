module

public import MandelbrotArea.RegularJulia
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
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.LinearCombination

/-!
# Large derivatives just beyond the limiting orbit radius

A value outside the limiting radius need only miss the finitely many
earlier orbit points outside a slightly smaller disk. Thus such regular
targets occur arbitrarily close to an outermost orbit accumulation point.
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

@[expose] public def rimRadius (c : ℂ) :=
  limsup (fun i ↦ ‖critical i c‖) atTop

public lemma rim_limit (h : c ∈ M) :
    ∃ y ∈ body c, ‖y‖ = rimRadius c ∧ ∃ F : ℕ → ℕ,
      Tendsto F atTop atTop ∧ Tendsto (fun i ↦ critical (F i) c) atTop (𝓝 y) := by
  have u : IsBoundedUnder (· ≤ ·) atTop (fun i ↦ ‖critical i c‖) :=
    ⟨2,eventually_map.mpr (Eventually.of_forall (critical_bound h))⟩
  obtain ⟨G,a,b⟩ := exists_seq_tendsto_limsup
    (isCoboundedUnder_le_of_le _ fun i ↦ norm_nonneg (critical i c)) u
  obtain ⟨y,m,T,f,k⟩ := (body_compact h).tendsto_subseq (x:=fun i ↦ critical (G i) c)
    (fun i ↦ (region h).orbit _)
  exact ⟨y,m,tendsto_nhds_unique k.norm (a.comp f.tendsto_atTop),G ∘ T,b.comp f.tendsto_atTop,k⟩

public theorem past_rim (h : c ∈ M) (t : rimRadius c < ‖z‖) (w : z ∉ post c) :
    Large c z := by
  obtain ⟨y,k,e,_⟩ := rim_limit h
  have u : IsBoundedUnder (· ≤ ·) atTop (fun i ↦ ‖critical i c‖) :=
    ⟨2,eventually_map.mpr (Eventually.of_forall (critical_bound h))⟩
  obtain ⟨r,p,l⟩ := exists_between (lt_min t
    (e ▸ ((show ‖y‖ ≤ 2 from k 0).trans_lt (by norm_num : (2:ℝ) < 3))))
  have a := eventually_lt_of_limsup_lt p u
  obtain ⟨N,v⟩ := eventually_atTop.mp a
  let K := closedBall (0:ℂ) r
  let S := (fun i ↦ critical i c) '' Iio N
  have d : S.Finite := (finite_Iio N).image _
  have b : IsCompact K := isCompact_closedBall _ _
  have m : S ⊆ post c := image_subset_range _ _
  have f : solid K ⊆ K := by
    intro x j
    exact mem_closedBall_zero_iff.mpr (j id differentiable_id r
      (by rw [← e] at p; exact (norm_nonneg _).trans p.le) (fun _ i ↦ mem_closedBall_zero_iff.mp i))
  have s : Region c (K ∪ S) := by
    refine ⟨(b.union d.isCompact).isClosed,exterior (b.union d.isCompact) (add_points b f d),
      fun i ↦ ?_,?_⟩
    · rcases lt_or_ge i N with b|b
      · exact .inr ⟨i,b,rfl⟩
      exact .inl (mem_closedBall_zero_iff.mpr (v _ b).le)
    rintro (j|j)
    · have u := (mem_closedBall_zero_iff.mp j).trans_lt (lt_min_iff.mp l).2
      norm_num at u
    obtain ⟨i,q⟩ := m j
    change critical i c = 5 at q
    exact Separation.far (q ▸ (region h).orbit i)
  exact s.large h (fun a ↦ a.elim (fun b ↦
    (lt_min_iff.mp l).1.not_ge (mem_closedBall_zero_iff.mp b)) (fun k ↦ w (m k)))

public lemma near_rim (h : c ∈ M) (e : ‖y‖ = rimRadius c) (p : 0 < ε) :
    ∃ t ∈ ball y ε, Large c t := by
  let A := ball y ε \ closedBall 0 ‖y‖
  have d : A.Nonempty := by
    by_contra v
    have f : y ∈ interior (closedBall 0 ‖y‖) := mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (ball_mem_nhds _ p) (fun x a ↦ Classical.byContradiction fun t ↦ v ⟨x,a,t⟩))
    rw [interior_closedBall',mem_ball_zero_iff] at f
    exact f.false
  obtain ⟨t,u,v⟩ := (Set.Countable.dense_compl ℂ
    (show Set.Countable (post c) from countable_range _)).exists_mem_open
    (isOpen_ball.sdiff isClosed_closedBall) d
  refine ⟨t,v.1,past_rim h ?_ u⟩
  rw [← e]
  exact lt_of_not_ge fun k ↦ v.2 (mem_closedBall_zero_iff.mpr k)

end
end MandelbrotArea.Periods.Renorm.Recurrence
