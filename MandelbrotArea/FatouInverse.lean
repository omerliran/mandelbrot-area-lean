module

public import MandelbrotArea.FatouLimit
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
# A limiting return would create a local inverse at the critical value
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Recurrence.Fatou
noncomputable section

open Expansion Julia Envelope

variable {c x y z a b : ℂ} {n m k q i j : ℕ} {r R B ε δ : ℝ} {U V S : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {Y : ι → ℂ → ℂ} {L : Ultrafilter ι}

variable {N : ι → ℕ}

/-- Factor each limiting iterate after skipping any fixed length and
saving the final quadratic step. -/
public lemma skip_tail (t : Tendsto N (L : Filter ι) atTop)
    (v : ∀ x ∈ U, Tendsto (fun i ↦ (quad c)^[N i] x) (L : Filter ι) (𝓝 (h x)))
    (s : U ⊆ interior (body c)) (n : ℕ) :
    ∃ g, AnalyticOnNhd ℂ g (interior (body c)) ∧ (∀ z ∈ interior (body c), ‖g z‖ ≤ 2) ∧
      ∀ x ∈ U, quad c (g ((quad c)^[n] x)) = h x := by
  obtain ⟨g,u,b,d,_⟩ := family (Y:=fun i ↦ (quad c)^[N i-(n+1)]) L
    (U:=interior (body c)) isOpen_interior
    (fun _ ↦ (iterate_entire _ _).mono (subset_univ _))
    (fun _ _ l ↦ interior_subset l _)
  refine ⟨g,u,b,fun x e ↦ ?_⟩
  have p := d _ (interior_forward (s e) n)
  have a : Continuous (quad c) := cont_point c 1
  refine tendsto_nhds_unique ((a.tendsto _).comp p) ?_
  apply (v x e).congr'
  filter_upwards [t.eventually (eventually_ge_atTop (n+1))] with j l
  change _ = quad c ((quad c)^[N j-(n+1)] ((quad c)^[n] x))
  rw [← iterate_add_apply,← iterate_succ_apply' (quad c),show (N j-(n+1)+n).succ = N j by omega]


/-- A limiting map that enters the Fatou set factors through an analytic
right inverse of the quadratic on that part of its image. -/
public theorem right_inverse (t : Tendsto N (L : Filter ι) atTop)
    (v : ∀ x ∈ U, Tendsto (fun i ↦ (quad c)^[N i] x) (L : Filter ι) (𝓝 (h x)))
    (s : U ⊆ interior (body c)) :
    ∃ g, AnalyticOnNhd ℂ g (interior (body c)) ∧
      ∀ x ∈ U, h x ∈ interior (body c) → quad c (g (h x)) = h x := by
  choose G a b m using fun i ↦ skip_tail t v s (N i)
  obtain ⟨g,u,_,_,w⟩ := family L isOpen_interior a b
  refine ⟨g,u,fun x e d ↦ ?_⟩
  have j : Continuous (quad c) := cont_point c 1
  have r := (j.tendsto _).comp (w (h x) d _ (v x e))
  exact tendsto_nhds_unique r (tendsto_const_nhds.congr'
    (Eventually.of_forall fun i ↦ (m i x e).symm))

public theorem no_inverse (d : AnalyticAt ℂ g c)
    (e : (fun x ↦ quad c (g x)) =ᶠ[𝓝 c] id) : False := by
  have v : g c ^ 2 + c = c := e.eq_of_nhds
  have j : g c = 0 := pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp (by linear_combination v)
  have u := (d.differentiableAt.hasDerivAt.pow 2).add_const c
  have z := u.unique ((hasDerivAt_id c).congr_of_eventuallyEq e)
  simp [j] at z

end
end MandelbrotArea.Periods.Renorm.Recurrence.Fatou
