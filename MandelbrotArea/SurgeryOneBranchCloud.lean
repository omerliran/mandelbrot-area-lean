module

public import MandelbrotArea.SurgeryOneBranchNumber
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# One controlled choice implies a uniform contact bound on a smaller disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace OneBranch

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity


public theorem cloud (q : ℕ) (p : 0 < δ) (t : δ ≤ 1) (b : 1 ≤ B) (k : 1 ≤ K) :
    ∃ n : ℕ, ∀ {c H m}, c ∉ attracting → Phase c H m δ →
      Shield c H m B → Pick c H m δ K q → Cloud c H m (δ/4) n := by
  obtain ⟨C,v,h⟩ := spread q p t b k
  obtain ⟨n,w⟩ := number p (show 0 < 1+C by linarith only [v])
  refine ⟨n,?_⟩
  intro c H m s U₀ z y
  let d := dist c (central H).val
  have D : 0 < d := center_dist_pos s _
  have o : 0 < (1+δ/4)*d := by positivity
  have r : ball c ((1+δ/4)*d) ⊆ ball c ((1+δ)*d) :=
    ball_subset_ball (by linarith only [mul_pos p D])
  have e : Schottky.clear c ((1+δ/4)*d) (period H-1) :=
    fun _ l ↦ U₀.initial _ (r l)
  refine ⟨U₀.short,U₀.nearest,e,?_⟩
  intro i l g j
  have u : i ≤ period H-1 := by have := U₀.short; omega
  obtain ⟨G,P,a⟩ := moving U₀.initial u (j.ends c (mem_ball_self o)) (by unfold d at D; positivity)
  have f : Pull c ((1+δ/4)*d) i G := ⟨P.ana.mono r,fun _ t ↦ P.ends _ (r t)⟩
  have T := f.unique j e u (mem_ball_self o) a
  obtain ⟨F,A,E,L,J,Q,_⟩ := U₀.stage.profile s p l P (h s U₀ z y i l G P)
  let I := ((Cluster.cutoff (period H+m)).image (fun V ↦ (central V).val)).filter
    (fun x ↦ x ∈ ball c ((1+δ/4)*d) ∧ critical (period H) x = g x)
  refine ⟨I,w D (dist_comm _ _) A E L J I ?_ ?_,?_⟩
  · intro x hx
    obtain ⟨a,b⟩ := (Finset.mem_filter.mp hx).2
    exact Q x (b.trans (T a).symm) (r a)
  · exact fun x hx ↦ (mem_ball.mp (Finset.mem_filter.mp hx).2.1).le
  intro x a b
  apply Finset.mem_filter.mpr
  refine ⟨?_,a,b⟩
  obtain ⟨V,t,v⟩ := exact_period U₀.short e l j a b
  exact Finset.mem_image.mpr ⟨V,Cluster.mem_cutoff.mpr (by omega),v⟩

end OneBranch

end
end MandelbrotArea.Periods.Surgery
