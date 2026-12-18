module

public import MandelbrotArea.JuliaExclusion
public import MandelbrotArea.NearRepeat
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
# Shrinking of arbitrary high-period levels near a nonrecurrent Julia critical point

Both the parameter neighborhood and the period cutoff are uniform
over the choice of the quadratic-like restriction. No disjointness
of its translates, a priori bounds, real symmetry or quantitative
shape assumption is needed.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip
variable {p a₀ c' : ℂ} {m : ℕ} {L : ℝ} {G H : ℂ → ℂ}
variable {k : ℕ}

public theorem shrink_near (h : Recurrence.Nonrecurrent c) (p : 0 < R) :
    ∃ N, ∀ᶠ a in 𝓝 c, ∀ q ≥ N, ∀ U V, Level a q U V →
      ∀ z ∈ filled ((quad a)^[q]) U, ‖z‖ < R := by
  let covers (S : Set ℂ) := ∃ O : Set ℂ, IsOpen O ∧ S ⊆ O ∧
    ∃ N, ∀ᶠ a in 𝓝 c, ∀ q ≥ N, ∀ U V, Level a q U V →
      ∀ z ∈ O, z ∉ filled ((quad a)^[q]) U
  have k := (body_compact h.mem).diff (show IsOpen (ball (0:ℂ) R) from isOpen_ball)
  have w : covers (body c \ ball 0 R) := by
    apply k.induction_on (p:=covers)
    · exact ⟨∅,isOpen_empty,Subset.rfl,0,Eventually.of_forall (by simp)⟩
    · rintro _ _ t ⟨O,u,v,d⟩
      exact ⟨O,u,t.trans v,d⟩
    · rintro _ _ ⟨A,u,r,i,d⟩ ⟨B,v,s,j,f⟩
      refine ⟨A ∪ B,u.union v,union_subset_union r s,max i j,?_⟩
      filter_upwards [d,f] with a g t q l U V h x y using
        y.elim (g q (le_max_left _ _ |>.trans l) U V h x)
          (t q (le_max_right _ _ |>.trans l) U V h x)
    · rintro x ⟨m,d⟩
      obtain ⟨O,o,i,t⟩ := exclude h m (fun a ↦ d (a.symm ▸ mem_ball_self p))
      exact ⟨interior O,mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr o),
        interior O,isOpen_interior,Subset.rfl,i,t.mono
          fun a g q l U V h y r ↦ g q l U V h y (interior_subset r)⟩
  obtain ⟨O,u,v,i,d⟩ := w
  have b : body c ⊆ ball 0 R ∪ O :=
    fun _ m ↦ or_iff_not_imp_left.mpr fun t ↦ v ⟨m,t⟩
  have m : ∀ᶠ a in 𝓝 c, ∀ z ∈ body a, z ∈ ball 0 R ∪ O :=
    transfer fun z t ↦ continuous_snd.continuousAt.eventually
      ((isOpen_ball.union u).eventually_mem (b t))
  refine ⟨i,?_⟩
  filter_upwards [m,d] with a w g q l U V h z t
  exact mem_ball_zero_iff.mp ((w z (level_bound h t)).resolve_right fun v ↦ g q l U V h z v t)

public theorem uniform_near (h : Recurrence.Nonrecurrent c) (a : 0 < δ) :
    ∃ N, ∀ᶠ z in 𝓝 c, z ∈ exceptional →
      ∀ n ≥ N, HasLevel z (n+1) → (∀ i < n, δ ≤ ‖critical i z‖) → Close z n := by
  have w : 0 < δ/5 := by positivity
  obtain ⟨N,k⟩ := h.active.cover w
  obtain ⟨T,l⟩ := shrink_near h w
  refine ⟨max N T,?_⟩
  filter_upwards [k,l] with c h g m n d u t
  obtain ⟨U,V,s⟩ := u
  apply h m n (by omega) _ (Clear.of_level s w _ _)
  · exact fun z hz ↦ (g _ (by omega) U V s z hz).le
  · intro i hi
    linarith [t i hi]

public theorem component_near (h : Recurrence.Nonrecurrent c) (a : 0 < δ) :
    ∃ N, ∀ᶠ z in 𝓝 c, z ∈ exceptional →
      ∀ n ≥ N, HasLevel z (n+1) → (∀ i < n, δ ≤ ‖critical i z‖) →
        ∃ C : ↑components, period C = n+1 ∧
          dist z (central C).val^2*π ≤ 4608^2 * volume.real C.val := by
  obtain ⟨N,k⟩ := uniform_near h a
  refine ⟨N,?_⟩
  filter_upwards [k] with z m h n v d p using Expansion.area (m h n v d p)

public theorem shrink (h : ReturnJet.finiteCritical c) (e : c ∉ centers) (p : 0 < R) :
    ∃ N, ∀ᶠ a in 𝓝 c, ∀ q ≥ N, ∀ U V, Level a q U V →
      ∀ z ∈ filled ((quad a)^[q]) U, ‖z‖ < R :=
  shrink_near (finite_nonrecurrent h e) p

public theorem uniform (h : ReturnJet.finiteCritical c) (e : c ∉ centers) (a : 0 < δ) :
    ∃ N, ∀ᶠ z in 𝓝 c, z ∈ exceptional →
      ∀ n ≥ N, HasLevel z (n+1) → (∀ i < n, δ ≤ ‖critical i z‖) → Close z n :=
  uniform_near (finite_nonrecurrent h e) a

public theorem component (h : ReturnJet.finiteCritical c) (e : c ∉ centers) (a : 0 < δ) :
    ∃ N, ∀ᶠ z in 𝓝 c, z ∈ exceptional →
      ∀ n ≥ N, HasLevel z (n+1) → (∀ i < n, δ ≤ ‖critical i z‖) →
        ∃ C : ↑components, period C = n+1 ∧
          dist z (central C).val^2*π ≤ 4608^2 * volume.real C.val :=
  component_near (finite_nonrecurrent h e) a

end
end MandelbrotArea.Periods.Renorm.Julia
