module

public import MandelbrotArea.FatouMargin
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform coverage away from a finite list of near-neutral orbit tests
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Recurrence.Fatou
noncomputable section

open Expansion Julia Envelope

variable {c x y z a b : ℂ} {n m k q i j : ℕ} {r R B ε δ : ℝ} {U V S : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {Y : ι → ℂ → ℂ} {L : Ultrafilter ι}

variable {τ : ℕ → ℝ}

public theorem eventually_covered (v : ∀ q, 0 < τ q) (a : 0 < δ) :
    ∃ N, ∀ c ∈ exceptional, Margin c τ N → ∀ n ≥ N, HasLevel c (n+1) →
      clearance c n δ → Close c n := by
  by_contra! d
  choose z e w n l b h m using d
  obtain ⟨c,k,T,u,t⟩ := SummableOrbit.compact_exceptional.tendsto_subseq e
  have o : c ∉ neutral := by
    refine away k.1 v (fun _ q p _ x y ↦ ?_)
    have s := ((cont_defect q).tendsto (c,x)).comp (t.prodMk_nhds tendsto_const_nhds)
    refine ge_of_tendsto s ?_
    filter_upwards [u.tendsto_atTop.eventually (eventually_ge_atTop q)] with i r
    exact w (T i) q p r x y
  have j : (0:ℂ) ∉ closure (post c) := by
    intro y
    obtain ⟨x,⟨i,rfl⟩,g⟩ := Metric.mem_closure_iff.mp y δ a
    simp only [dist_zero_left,critical_eq] at g
    have p := (((point_continuous i).tendsto (c,c)).comp (t.prodMk_nhds t)).norm
    obtain ⟨r,s,u₀⟩ := ((p.eventually_lt_const g).and
      (u.tendsto_atTop.eventually (eventually_gt_atTop i))).exists
    have y₀ := h (T r) i (u₀.trans_le (l _))
    rw [critical_eq] at y₀
    exact s.not_ge y₀
  obtain ⟨N,f⟩ := uniform_near (nonrecurrent k.1 (repelling_of_exceptional k o) j) a
  obtain ⟨i,p,r⟩ := ((u.tendsto_atTop.eventually (eventually_ge_atTop N)).and
    (t.eventually f)).exists
  exact m (T i) (r (e _) _ (p.trans (l _)) (b _) (h _))

/-- The cutoff is a function of a proposed positive sequence and
lower bound on the early critical orbit moduli. -/
@[expose] public def threshold (v : ∀ q, 0 < τ q) (a : 0 < δ) :=
  (eventually_covered v a).choose

public theorem quantitative (v : ∀ q, 0 < τ q) (a : 0 < δ)
    (s : c ∈ exceptional) (p : Margin c τ (threshold v a)) (l : threshold v a ≤ n)
    (t : HasLevel c (n+1)) (w : clearance c n δ) :
    ∃ H : ↑components, period H = n+1 ∧
      dist c (central H).val^2 * π ≤ 4608^2 * volume.real H.val :=
  Expansion.area ((eventually_covered v a).choose_spec c s p n l t w)

public theorem ample (v : ∀ q, 0 < τ q) (s : c ∈ exceptional)
    (h : ∃ᶠ n : ℕ in atTop, HasLevel c (n+1) ∧
      ∃ δ : ℝ, ∃ a : 0 < δ, Margin c τ (threshold v a) ∧
        threshold v a ≤ n ∧ clearance c n δ) : Ample c := by
  apply Expansion.frequent
  refine h.mono ?_
  rintro n ⟨t,_,a,w,l,r⟩
  exact (eventually_covered v a).choose_spec c s w n l t r

end
end MandelbrotArea.Periods.Renorm.Recurrence.Fatou
