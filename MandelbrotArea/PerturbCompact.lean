module

public import MandelbrotArea.PerturbFamily
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A compact region for marked orbits with strict margins at attracting cycles
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

@[expose] public def target : Set (ℂ × ℂ × ℂ) :=
  {p | ‖p.1‖ < 1 ∧ p.2.1 = 0 ∧ ‖p.2.2‖ < 1}

@[expose] public def solutions (T : ℂ → ℂ × ℂ → ℂ) (k : ℕ) :=
  {p | Stays T k p ∧ system T k p ∈ target}

@[expose] public def exactSet (T : ℂ → ℂ × ℂ → ℂ) (k : ℕ) : Set (ℂ × ℂ × ℂ) :=
  {p | ‖p.1‖ < 1 ∧ Inside (T p.1) k p.2.1 p.2.2}

public lemma in_target :
    system T k p ∈ target ↔
      ‖p.1‖ < 1 ∧ orbitAt T k p = p.2.2 ∧ ‖multiplier T k p‖ < 1 := by
  change (‖p.1‖ < 1 ∧ orbitAt T k p-p.2.2 = 0 ∧ ‖multiplier T k p‖ < 1) ↔ _
  rw [sub_eq_zero]

public lemma solves (h : p ∈ exactSet T k) : p ∈ solutions T k :=
  ⟨⟨h.1.le,h.2.param,fun i _ ↦ h.2.bound i⟩,in_target.mpr ⟨h.1,h.2.fixed,h.2.attracting⟩⟩

namespace Deformation
variable (d : Deformation T)
include d

public lemma closed (k : ℕ) : IsClosed {p | Stays T k p} := by
  induction k with
  | zero =>
    have e : {p | Stays T 0 p} =
        {p : ℂ × ℂ × ℂ | ‖p.1‖ ≤ 1} ∩ {p | ‖p.2‖ ≤ 5} := by
      ext p
      simp only [mem_ofPred_eq,mem_inter_iff,Prod.norm_def,max_le_iff]
      exact ⟨fun h ↦ ⟨h.disk,h.param,h.iter 0 le_rfl⟩,
        fun h ↦ ⟨h.1,h.2.1,fun i hi ↦ by rw [Nat.eq_zero_of_le_zero hi];exact h.2.2⟩⟩
    rw [e]
    exact (isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_le continuous_snd.norm continuous_const)
  | succ k ih =>
    have e : {p | Stays T (k+1) p} =
        {p | p ∈ {z | Stays T k z} ∧ ‖orbitAt T (k+1) p‖ ≤ 5} := by
      ext p
      constructor
      · intro l
        exact ⟨⟨l.disk,l.param,fun i hi ↦ l.iter i (by omega)⟩,l.iter _ le_rfl⟩
      · rintro ⟨h,v⟩
        change Stays T k p at h
        refine ⟨h.disk,h.param,fun i hi ↦ ?_⟩
        rcases Nat.eq_or_lt_of_le hi with rfl|l
        · exact v
        exact h.iter i (by omega)
    have v : ContinuousOn (orbitAt T (k+1)) {p | Stays T k p} :=
      fun _ hp ↦ (d.iterate hp le_rfl).continuousAt.continuousWithinAt
    rw [e]
    exact ih.isClosed_le v.norm continuousOn_const

public lemma compact (k : ℕ) : IsCompact {p | Stays T k p} := by
  refine (isCompact_closedBall (0:ℂ × ℂ × ℂ) 5).of_isClosed_subset (d.closed k) ?_
  intro p h
  rw [mem_closedBall_zero_iff,Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  exact ⟨h.disk.trans (by norm_num),h.param,h.iter 0 (Nat.zero_le _)⟩

public lemma interior_stays (h : p ∈ exactSet T k) : ∀ᶠ q in 𝓝 p, Stays T k q := by
  have s := (solves h).1
  have e : ∀ᶠ q in 𝓝 p, ∀ i ∈ Iic k, ‖orbitAt T i q‖ < 5 := by
    apply (eventually_all_finite (finite_Iic _)).mpr
    intro i hi
    exact (d.iterate s ((mem_Iic.mp hi).trans (Nat.le_succ _))).continuousAt.norm.eventually_lt
      continuousAt_const ((h.2.shift i).tight.trans (by norm_num))
  have a : ‖p.2.1‖ < 5 := h.2.capture.1.interior.trans (by norm_num)
  have v : ContinuousAt (fun z : ℂ × ℂ × ℂ ↦ z.2.1) p :=
    (continuous_fst.comp continuous_snd).continuousAt
  filter_upwards [e,continuous_fst.continuousAt.norm.eventually_lt continuousAt_const h.1,
    v.norm.eventually_lt continuousAt_const a] with q hq t u
  exact ⟨t.le,u.le,fun i hi ↦ (hq i hi).le⟩

end Deformation

end
end MandelbrotArea.Periods.Perturbation
