module

public import MandelbrotArea.CriticalCollar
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
# Extending expansion across every component of the regular set

At a target outside the postcritical closure, expansion of all deep
preimages propagates locally. At every point of that closure a
shrinking disk supplies expansion at all nearby regular targets.
Connectedness of the plane therefore suffices.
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

public theorem large (h : x ∉ closure (post c)) : Large c x := by
  obtain ⟨U,k⟩ := s.shield
  let F := fun z ↦ z ∉ closure (post c) → Large c z
  have o (z : ℂ) (_ : z ∈ (univ : Set ℂ)) :
      ∀ᶠ y in 𝓝[(univ : Set ℂ)] z, (F z → F y) ∧ (F y → F z) := by
    by_cases t : z ∈ closure (post c)
    · obtain ⟨r,p,w⟩ := k.local_at (s.post_boundary t)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z p)] with y v
        using ⟨fun _ ↦ near_large w v,fun _ e ↦ (e t).elim⟩
    obtain ⟨r,p,a⟩ := disjoint_disk t
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z
      (show 0 < r/4 by positivity)),mem_nhdsWithin_of_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds t)] with y v q
    exact ⟨fun l _ ↦ (transport p a (mem_ball.mp v)).mp (l t),
      fun l _ ↦ (transport p a (mem_ball.mp v)).mpr (l q)⟩
  exact isPreconnected_univ.induction₂' (fun z y ↦ F z → F y) o
    (fun _ _ _ _ _ _ a b ↦ b ∘ a) (mem_univ 5) (mem_univ x) (fun _ ↦ five s.mem) h

public lemma growth (h : x ∈ closure (post c)) (B : ℝ) :
    ∃ i, B < ‖mulAt c x i‖ := by
  by_contra! b
  have f (i) : point c x i ∈ closure (post c) := by
    suffices u : MapsTo (fun z ↦ point c z i) (post c) (post c) from
      u.closure (cont_point c i) h
    rintro _ ⟨j,rfl⟩
    exact ⟨i+j,by simp only [point,critical_eq,iterate_add_apply]⟩
  obtain ⟨y,m,F,t,l⟩ := ((body_compact s.mem).of_isClosed_subset isClosed_closure
    (s.post_boundary.trans (body_compact s.mem).isClosed.frontier_subset)).tendsto_subseq f
  obtain ⟨U,v⟩ := s.shield
  obtain ⟨r,d,u⟩ := v.grows_near (s.post_boundary m) (by
    have w := (by simp [mulAt,orbit] : 0 < ‖mulAt c x 0‖).trans_le (b _)
    linarith : 0 < B+1)
  obtain ⟨i,k,j⟩ := ((t.tendsto_atTop.eventually u).and
    (Metric.tendsto_nhds.mp l r d)).exists
  linarith [k _ h j,b (F i)]

end Nonrecurrent

end
end MandelbrotArea.Periods.Renorm.Recurrence
