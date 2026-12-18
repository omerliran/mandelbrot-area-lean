module

public import MandelbrotArea.PostcriticalExpansion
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
# Empty interior under the nonrecurrence hypothesis

If derivatives stay bounded, choose late times at which all later
derivatives are at most twice as large. Their limiting endpoint must
lie on the Julia set by the return partition. It must also lie in the
postcritical closure, where the expansion theorem rules it out.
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

open NeutralCycle

public theorem limit_in_post {F : ℕ → ℕ} (s : InfiniteReturns c)
    (t : Tendsto F atTop atTop) (b : ∀ i, ‖mulAt c x i‖ ≤ R)
    (l : Tendsto (fun i ↦ point c x (F i)) atTop (𝓝 y)) : y ∈ closure (post c) := by
  by_contra e
  have h := s.exceptional_mem.1
  have w := limit_boundary s t b l
  obtain ⟨r,p,d⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl y e
  obtain ⟨z,k,a⟩ := escape_near w (by positivity : 0 < r/4)
  have j : misses c y r := fun i m ↦ d m (subset_closure ⟨i,rfl⟩)
  have D := (transport p j (mem_ball.mp k)).mpr ((region h).large h a)
  have v := (by simp [mulAt,orbit] : 0 < ‖mulAt c x 0‖).trans_le (b _)
  obtain ⟨i,u,m⟩ := ((t.eventually (carry p j D v)).and
    (Metric.tendsto_nhds.mp l (r/4) (by positivity))).exists
  exact (u x m).not_ge (b _)

namespace Control

variable (s : Control c U)
include s

public theorem growth (h : x ∈ closure (post c)) (B : ℝ) :
    ∃ i, B < ‖mulAt c x i‖ := by
  by_contra! b
  have j : post c ⊆ body c := by
    rintro _ ⟨i,rfl⟩
    exact (region s.mem).orbit i
  have a := closure_minimal j (body_compact s.mem).isClosed h
  obtain ⟨y,_,F,t,l⟩ := (body_compact s.mem).tendsto_subseq
    (x:=point c x) (forward a)
  have p := limit_boundary s.returns t.tendsto_atTop b l
  obtain ⟨r,d,u⟩ := s.grows_near p (by
    have v := (by simp [mulAt,orbit] : 0 < ‖mulAt c x 0‖).trans_le (b _)
    linarith : 0 < B+1)
  obtain ⟨i,k,m⟩ := ((t.tendsto_atTop.eventually u).and
    (Metric.tendsto_nhds.mp l r d)).exists
  linarith [k _ h m,b (F i)]

public theorem unbounded (a : x ∈ body c) (d : ∀ i, point c x i ≠ 0)
    (B : ℝ) : ∃ i, B < ‖mulAt c x i‖ := by
  by_contra! h
  choose N p q using maxima (Expansion.positive d) h
  obtain ⟨y,_,F,t,l⟩ := (body_compact s.mem).tendsto_subseq
    (x:=fun i ↦ point c x (N i)) (fun i ↦ forward a _)
  have u : Tendsto N atTop atTop := tendsto_atTop_mono p tendsto_id
  have j := limit_in_post (x:=x) s.returns (u.comp t.tendsto_atTop) h l
  obtain ⟨i,k⟩ := s.growth j 2
  have v := ((weight_continuous i).norm.tendsto (c,y)).comp (tendsto_const_nhds.prodMk_nhds l)
  obtain ⟨m,b⟩ := (v.eventually_const_lt k).exists
  have g := q (F m) i
  rw [weight_add,norm_mul] at g
  exact b.not_ge (le_of_mul_le_mul_right g (Expansion.positive d _))

public theorem no_interior : interior (body c) = ∅ := by
  have h (x : ℂ) (m : x ∈ interior (body c)) : ∃ i, point c x i = 0 := by
    by_contra! a
    obtain ⟨B,b⟩ := interior_bound m
    obtain ⟨i,u⟩ := s.unbounded (interior_subset m) a B
    exact u.not_ge (b _)
  refine eq_empty_of_forall_notMem fun x m ↦ ?_
  obtain ⟨i,t⟩ := h _ m
  have b := interior_forward m i
  rw [t] at b
  obtain ⟨j,l⟩ := h _ (interior_forward b 1)
  unfold point at l
  rw [← iterate_add_apply,zero_start] at l
  exact s.returns.no_center _ l

end Control

end
end MandelbrotArea.Periods.Renorm.Recurrence
