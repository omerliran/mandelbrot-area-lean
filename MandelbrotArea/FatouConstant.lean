module

public import MandelbrotArea.FatouInverse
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
# Every limit on a returning Fatou component at the critical value is constant
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Recurrence.Fatou
noncomputable section

open Expansion Julia Envelope

variable {c x y z a b : ℂ} {n m k q i j : ℕ} {r R B ε δ : ℝ} {U V S : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {Y : ι → ℂ → ℂ} {L : Ultrafilter ι}

variable {N : ι → ℕ}

/-- A limiting iterate is constant on any returning open connected
set in the bounded-orbit interior containing the critical value.
Only the critical value needs to return to this set. -/
public theorem constant (a : c ∈ M) (o : IsOpen U) (b : IsPreconnected U)
    (p : c ∈ U) (s : U ⊆ interior (body c))
    (t : Tendsto N (L : Filter ι) atTop)
    (u : AnalyticOnNhd ℂ h U)
    (v : ∀ x ∈ U, Tendsto (fun i ↦ (quad c)^[N i] x) (L : Filter ι) (𝓝 (h x)))
    (w : ∀ i, (quad c)^[N i] c ∈ U) :
    ∀ x ∈ U, h x = h c := by
  rcases u.is_constant_or_isOpen b with ⟨y,k⟩|f
  · exact fun x e ↦ (k x e).trans (k c p).symm
  have j := f U (Subset.rfl) o
  have q : h '' U ⊆ interior (body c) := by
    refine j.subset_interior_iff.mpr ?_
    rintro _ ⟨x,e,rfl⟩
    exact (body_compact a).isClosed.mem_of_tendsto (v x e)
      (Eventually.of_forall fun i ↦ forward (interior_subset (s e)) (N i))
  obtain ⟨g,l,r⟩ := right_inverse t v s
  have d : EqOn (fun z ↦ quad c (g z)) id (h '' U) := by
    rintro _ ⟨x,e,rfl⟩
    exact r x e (q (mem_image_of_mem _ e))
  obtain ⟨i,m⟩ := ((v c p).eventually (j.mem_nhds (mem_image_of_mem _ p))).exists
  have h₀ : AnalyticOnNhd ℂ (fun z ↦ quad c (g z)) U :=
    fun y z ↦ ((l _ (s z)).pow 2).add analyticAt_const
  have h₁ := h₀.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id b (w i)
    (d.eventuallyEq_of_mem (j.mem_nhds m))
  exact (no_inverse (l c (s p)) (h₁.eventuallyEq_of_mem (o.mem_nhds p))).elim

/-- If positive iterates indexed by N return the critical value and U
contains a fixed positive iterate of it, the limit is periodic. -/
public lemma periodic_limit (a : c ∈ M) (o : IsOpen U) (b : IsPreconnected U)
    (p : c ∈ U) (s : U ⊆ interior (body c))
    (t : Tendsto N (L : Filter ι) atTop) (w : ∀ i, (quad c)^[N i] c ∈ U)
    (d : point c c q ∈ U) :
    ∃ y, point c y q = y ∧ Tendsto (fun i ↦ point c c (N i)) (L : Filter ι) (𝓝 y) := by
  obtain ⟨h,u,_,v,_⟩ := family (Y:=fun i ↦ (quad c)^[N i]) L o
    (fun _ ↦ (iterate_entire _ _).mono (subset_univ _))
    (fun _ _ l ↦ interior_subset (s l) _)
  refine ⟨h c,?_,v c p⟩
  have j := (cont_point c q).tendsto (h c) |>.comp (v c p)
  have e : point c (h c) q = h (point c c q) := by
    refine tendsto_nhds_unique j ((v _ d).congr' ?_)
    refine Eventually.of_forall fun i ↦ ?_
    change (quad c)^[N i] ((quad c)^[q] c) = (quad c)^[q] ((quad c)^[N i] c)
    rw [← iterate_add_apply,← iterate_add_apply,Nat.add_comm]
  exact e.trans (constant a o b p s t u v w _ d)

end
end MandelbrotArea.Periods.Renorm.Recurrence.Fatou
