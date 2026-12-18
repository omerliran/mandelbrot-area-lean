module

public import MandelbrotArea.BackwardStep
public import MandelbrotArea.PhaseCrossing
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
A finite list of error inequalities constructs the full inverse
branch on a parameter disk and keeps track of every visit.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

namespace Backward

variable {a c z t : ℂ} {r R K : ℝ} {i n q : ℕ}
    {g f : ℂ → ℂ} {x v : ℕ → ℂ} {E : ℕ → ℝ}

public structure Motion (c : ℂ) (r : ℝ) (n : ℕ) (x v : ℕ → ℂ) (E : ℕ → ℝ)
    (g : ℂ → ℂ) : Prop extends Tube c r x v E 0 g where
  ends : ∀ t ∈ ball c r, (quad t)^[n] (g t) = 0
  tracks : ∀ t ∈ ball c r, ∀ i < n, ‖(quad t)^[i] (g t)-x i-v i*(t-c)‖ ≤ E i

public lemma Motion.follows (b : Motion c r n x v E g) (t) (ht : t ∈ ball c r)
    (i) (l : i < n) : ‖(quad t)^[i] (g t)-x i‖ ≤ size r v E i := by
  have u := norm_sub_norm_le ((quad t)^[i] (g t) - x i) (v i * (t-c))
  rw [norm_mul,← dist_eq_norm t c] at u
  unfold size
  linarith [b.tracks t ht i l,
    mul_le_mul_of_nonneg_left (mem_ball.mp ht).le (norm_nonneg (v i))]

namespace Plan
variable (h : Plan c r n x v E)
include h

public lemma lift (k : i ≤ n) :
    ∃ g, Tube c r x v E i g ∧ ∀ t ∈ ball c r,
      (quad t)^[n-i] (g t) = 0 ∧
      ∀ j < n-i, ‖(quad t)^[j] (g t)-x (i+j)-v (i+j)*(t-c)‖ ≤ E (i+j) := by
  induction k using Nat.decreasingInduction with
  | self =>
    exact ⟨_,h.start,by simp⟩
  | of_succ i k ih =>
    obtain ⟨g,u,w⟩ := ih
    obtain ⟨f,d,e⟩ := h.down k u
    refine ⟨f,d,fun t ht ↦ ⟨?_,?_⟩⟩
    · rw [show n-i = n-(i+1)+1 by omega,iterate_succ_apply,e _ ht]
      exact (w _ ht).1
    · rintro (_ | j) hj
      · exact d.error t ht
      · rw [iterate_succ_apply,e _ ht,show i+(j+1) = i+1+j by omega]
        exact (w _ ht).2 j (by omega)

public theorem motion : ∃ g, Motion c r n x v E g := by
  obtain ⟨g,u,w⟩ := h.lift (Nat.zero_le _)
  refine ⟨g,u,fun _ b ↦ (w _ b).1,?_⟩
  intro t b i l
  simpa using (w t b).2 i l

public lemma orbit_eq (k : i ≤ n) : (quad c)^[i] (x 0) = x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply',ih (Nat.le_of_succ_le k),quad,h.visit _ k]

variable (b : Motion c r n x v E g)
include b

public theorem hits (t : a ∈ ball c r) (w : g a = a) :
    critical n a = 0 ∧ ∀ i < n, critical i a ≠ 0 := by
  constructor
  · rw [critical_eq]
    simpa only [w] using b.ends _ t
  · intro i k e
    have l := b.follows _ t i k
    rw [w,← critical_eq,e,zero_sub,norm_neg] at l
    exact (h.small _ k).not_ge l

public theorem jacobian (t : a ∈ ball c r) (w : g a = a) :
    centerDerivative a n = 2 * dyn a n ^ 2 * (1 - deriv g a) := by
  obtain ⟨s,y,v⟩ := Metric.isOpen_iff.mp isOpen_ball a t
  have u : Pull a s n g := ⟨b.ana.mono v,fun z hz ↦ b.ends _ (v hz)⟩
  have k := u.crossing_at (k := 0) y w (by rw [Nat.zero_add]; exact (h.hits b t w).2)
  simp only [Nat.zero_add,critical,deriv_id] at k
  rw [show dyn a 0 = 1 by rfl,one_mul] at k
  rw [centerDerivative,k]
  ring

end Plan

end Backward

end
end MandelbrotArea.Rigidity
