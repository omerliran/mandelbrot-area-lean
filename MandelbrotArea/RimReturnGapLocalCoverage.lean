module

public import MandelbrotArea.RimReturnGapLocalDescent
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Coverage tests using derivatives in one shrinking disk
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

namespace Local
open Rescaling Rescaling.Growth
variable {ι σ γ : ℝ}

public theorem coverage (s : c ∈ exceptional) (a : 1 ≤ A) (b : 0 < B)
    (p : 0 < ε) (h : ∀ K : ℝ, 1 ≤ K → ∃ᶠ n in atTop,
      ‖dyn c (n+1)‖ ≤ B ∧ Scaled c (n+1) A K ∧ ε ≤ Contacts.gain c n) :
    Ample c := by
  by_contra d
  obtain ⟨K,k,w⟩ := quiet_scaled a p
  obtain ⟨_,⟨u,v,x⟩,t⟩ := ((h K k).and_eventually (w s d b)).exists
  exact x.not_gt (t u v)

/-- For a fixed relative radius, returns with sufficiently small
derivatives cannot realize a fixed gain at a local record. -/
public theorem relative (s : c ∈ exceptional) (e : ¬Ample c) (a : 1 ≤ A)
    (p : 0 < ε) (r : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ‖dyn c (n+1)‖ ≤ δ → ε ≤ Contacts.gain c n →
        ∃ i < n+1, A*‖dyn c i‖ < ‖dyn c (n+1)‖ ∧
          dist (critical i c) (critical (n+1) c) ≤ R * ‖critical n c‖^2 := by
  obtain ⟨K,k,w⟩ := quiet_scaled a p
  have L := one_pos.trans_le k
  have q := div_pos r L
  refine ⟨R/K,q,?_⟩
  filter_upwards [w s e q] with n v
  intro b y
  have J : ¬Scaled c (n+1) A K := fun f ↦ y.not_gt (v b f)
  unfold Scaled at J
  push Not at J
  obtain ⟨i,l,u,g⟩ := J
  have z := l.lt_of_ne (fun t ↦ by
    rw [t] at g
    exact g.not_ge (le_mul_of_one_le_left (norm_nonneg _) a))
  refine ⟨i,z,g,?_⟩
  rw [square_distance] at u
  linarith only [u,mul_le_mul_of_nonneg_right ((le_div_iff₀' L).mp b)
    (sq_nonneg ‖critical n c‖)]

public theorem relative_coverage (s : c ∈ exceptional) (a : 1 ≤ A) (p : 0 < ε)
    (r : 0 < R) (h : ∀ δ : ℝ, 0 < δ → ∃ᶠ n in atTop,
      ‖dyn c (n+1)‖ ≤ δ ∧ ε ≤ Contacts.gain c n ∧
        ∀ i < n+1, dist (critical i c) (critical (n+1) c) ≤ R*‖critical n c‖^2 →
          ‖dyn c (n+1)‖ ≤ A*‖dyn c i‖) : Ample c := by
  by_contra e
  obtain ⟨δ,q,b⟩ := relative s e a p r
  obtain ⟨_,⟨u,v,w⟩,t⟩ := ((h δ q).and_eventually b).exists
  obtain ⟨i,l,x,y⟩ := t u v
  exact x.not_ge (w i l y)

end Local

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
