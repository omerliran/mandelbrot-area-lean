module

public import MandelbrotArea.RealResponse
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible

/-!
A real coverage test using only the two endpoint orbits. All
sign, preimage and phase hypotheses are consequences of the levels.
A failure of coverage would force an explicit quotient to diverge
on all sufficiently large levels.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

open Renorm Renorm.RealBounds

variable {a c : ℝ} {r : ℝ} {n i j q : ℕ} {g : ℂ → ℂ}
variable {z : ℂ} {K η : ℝ}

namespace Shadow

@[expose] public def loss (a c : ℝ) (q : ℕ) (z : ℂ) :=
  Real.exp (3/2 * drift a c z (q-1)) / (1+response a c z (q-1))

variable (h : Shadow c q z) (w : Row c q)
include h w

public lemma loss_pos : 0 < loss w.record.root c q z :=
  div_pos (Real.exp_pos _) (h.response_pos w)

public theorem covered : ∃ C : ↑components,
    Periods.period C = q ∧ (central C).val = (w.record.root:ℂ) ∧
    score c C ≤ (256 * loss w.record.root c q z)^2 := by
  obtain ⟨l,d⟩ := w.record.hit.complex
  have b : Balanced w.record.root c z (q-1) (drift w.record.root c z (q-1))
      (1+response w.record.root c z (q-1)) :=
    ⟨l,d,le_rfl,by linarith⟩
  obtain ⟨C,v,e,k⟩ := b.score_bound h.ends (fun _ ↦ h.nonzero) (h.response_pos w) (h.phase w)
  rw [Nat.sub_add_cancel w.pos] at v
  exact ⟨C,v,e,k.trans_eq (by unfold loss; ring)⟩

public theorem bound (u : loss w.record.root c q z ≤ K) : ∃ C : ↑components,
    Periods.period C = q ∧ score c C ≤ (256*K)^2 := by
  obtain ⟨C,v,_,d⟩ := h.covered w
  exact ⟨C,v,d.trans (pow_le_pow_left₀ (mul_nonneg (by norm_num) (h.loss_pos w).le)
    (mul_le_mul_of_nonneg_left u (by norm_num)) _)⟩

end Shadow

public theorem endpoint_coverage (p : ∃ᶠ q : ℕ in atTop, ∃ w : Row c q, ∃ z, Shadow c q z ∧
    Shadow.loss w.record.root c q z ≤ K) : (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  obtain ⟨q,m,t⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp p)
  have a := (t 0).choose.infinite.infinite.exceptional_mem
  have s (i) : ∃ C, Periods.period C = q i ∧ score c C ≤ (256*K)^2 := by
    obtain ⟨v,_,b,e⟩ := t i
    exact b.bound v e
  choose C u k using s
  have d : Injective C := fun i j e ↦ m.injective ((u i).symm.trans
    ((congrArg Periods.period e).trans (u j)))
  exact ⟨a,ample_of_scores C d (show 0 < (256*K)^2+1 by positivity)
    fun j ↦ (k j).trans ((le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (by simp)))⟩

public theorem loss_diverges (u : ¬ Ample (c:ℂ)) (K : ℝ) :
    ∀ᶠ q in atTop, ∀ w : Row c q, ∃! z, Shadow c q z ∧ K < Shadow.loss w.record.root c q z := by
  have a : ∀ᶠ q : ℕ in atTop, ¬ ∃ w : Row c q, ∃ z, Shadow c q z ∧
      Shadow.loss w.record.root c q z ≤ K :=
    not_frequently.mp (fun h ↦ u (endpoint_coverage h).2)
  filter_upwards [a] with q h w
  obtain ⟨x,b,y⟩ := distinguished w
  exact ⟨x,⟨b,lt_of_not_ge (fun e ↦ h ⟨w,x,b,e⟩)⟩,fun z e ↦ y z e.1⟩

end
end MandelbrotArea.Rigidity
