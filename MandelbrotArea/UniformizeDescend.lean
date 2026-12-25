module

public import MandelbrotArea.UniformizeDeck
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# An even analytic disk function factors through squaring
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Extremal
open Renorm Renorm.Recurrence
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {ι : Type} {L : Filter ι} [NeBot L] {F G : ι → ℂ → ℂ}

/-- Every even holomorphic disk function descends through the square.
Local inverse branches suffice away from zero. -/
public lemma descends (d : AnalyticOnNhd ℂ f Renorm.disk)
    (s : ∀ x ∈ Renorm.disk, f (-x) = f x) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g Renorm.disk ∧ ∀ z ∈ Renorm.disk, f z = g (z^2) := by
  choose q l using (fun z : ℂ ↦ IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2))
  let g := f ∘ q
  have v (z) (i : z ∈ Renorm.disk) : f z = g (z^2) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (l (z^2)) with e|e
    · simp [g,e]
    simp only [g,comp_apply,e,s z i]
  have a (z) (i : z ∈ Renorm.disk) (n : z ≠ 0) : AnalyticAt ℂ g z := by
    have b : q z ∈ Renorm.disk := disk_unsquare (by rw [l];exact i)
    have y : q z ≠ 0 := fun h ↦ n (by rw [← l z,h];simp)
    let H := fun t : ℂ ↦ t^2
    have A : AnalyticAt ℂ H (q z) := analyticAt_id.fun_pow 2
    have B : deriv H (q z) ≠ 0 := by simp [H,y]
    obtain ⟨G,c,r,w⟩ : ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧ G z = q z ∧
        ∀ᶠ t in 𝓝 z, H (G t) = t := by
      have h₀ : H (q z) = z := l z
      have h₁ : ∃ G : ℂ → ℂ, AnalyticAt ℂ G (H (q z)) ∧ G (H (q z)) = q z ∧
          ∀ᶠ t in 𝓝 (H (q z)), H (G t) = t :=
        ⟨_,A.analyticAt_localInverse B,(A.hasStrictDerivAt.eventually_left_inverse B).self_of_nhds,
          A.hasStrictDerivAt.eventually_right_inverse B⟩
      rwa [h₀] at h₁
    apply ((d _ b).comp_of_eq c r).congr
    filter_upwards [c.continuousAt.eventually
      (isOpen_ball.eventually_mem (show G z ∈ Renorm.disk by rw [r];exact b)),w] with t ht et
    exact (v _ ht).trans (congrArg g et)
  refine ⟨g,?_,v⟩
  intro z i
  by_cases n : z = 0
  · subst z
    have q₀ : q 0 = 0 := sq_eq_zero_iff.mp (l 0)
    have j : ContinuousAt q 0 := by
      rw [Metric.continuousAt_iff]
      intro ε p
      refine ⟨ε^2,sq_pos_of_pos p,fun t h ↦ ?_⟩
      rw [q₀,dist_zero_right]
      rw [dist_zero_right] at h
      exact lt_of_pow_lt_pow_left₀ 2 p.le (by rw [← norm_pow,l];exact h)
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
      ((d 0 Charts.center_mem).continuousAt.comp_of_eq j q₀)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds i)] with y n h
    exact (a _ h n).differentiableAt
  exact a z i n

public theorem Pairing.target (p : Pairing f g) (e : f '' Renorm.disk = U) :
    ∃ φ, DiskMap φ U ∧ ∀ z ∈ Renorm.disk, f z = φ (z^2) := by
  have h (x) (i : x ∈ Renorm.disk) : f (-x) = f x := by
    exact ((p.fiber x i _ (Charts.neg_mem i)).mpr (Or.inr (p.sign _ i).symm)).symm
  obtain ⟨φ,d,v⟩ := descends p.analytic h
  refine ⟨φ,DiskMap.of_bij d ⟨?_,?_,?_⟩,v⟩
  · intro x i
    obtain ⟨y,rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
    rw [← v _ (disk_unsquare i),← e]
    exact mem_image_of_mem _ (disk_unsquare i)
  · intro x i y j k
    obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
    obtain ⟨w,rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (by decide : 0 < 2)
    have a := disk_unsquare i
    have b := disk_unsquare j
    rcases (p.fiber z a w b).mp ((v _ a).trans (k.trans (v _ b).symm)) with l|l
    · rw [l]
    rw [l,p.sign _ a,neg_sq]
  intro x i
  rw [← e] at i
  obtain ⟨z,m,rfl⟩ := i
  exact ⟨z^2,disk_square m,(v z m).symm⟩

end Extremal
end
end MandelbrotArea.Periods.Parapuzzle
