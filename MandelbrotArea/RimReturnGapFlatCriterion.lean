module

public import MandelbrotArea.RimReturnGapFlatVacant
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# Exclusion of small phase flips at a strict suffix record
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
namespace PhaseFlat
open Rescaling Rescaling.Span RootRing SignCross
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem criterion (b : 1 ≤ A) (t : 1 ≤ B) (η : ℝ)
    (p : 0 < δ) (r : 2*δ ≤ 1) (q : 0 < d) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c a x : ℂ} {n k i : ℕ} {L R : ℝ} {Y : ℂ → ℂ},
      Scene c n k L η A R Y → NoShort c k →
      ∀ {r : ℝ}, Vacant c k r (floorCost A B) d Y → i < k → Suffix c k i 1 →
        T*L < ‖critical i c‖ → (1+2*δ)*dist a c < r → dist x a ≤ d*dist (Y a) a →
        (quad a)^[i] x ≠ -critical i a := by
  let C := 2*10^60*stretch (1-η)^2
  obtain ⟨M,o,H⟩ := disjoint p r (floorCost_pos b t) q (A*C^2)
  let T := 1+M*A
  have u := one_pos.trans_le b
  have y : 1 ≤ T := by unfold T; linarith only [mul_pos o u]
  refine ⟨T,y,?_⟩
  intro c a x n k i L R Y s G r W l z m v j
  have D := s.guided.pos
  refine H W l ?_ ?_ v j
  · have F : L*‖dyn c i‖ ≤ C := z.uniform G l s.guided
    linarith only [mul_le_mul_of_nonneg_right s.mark.close (sq_nonneg (‖dyn c i‖)),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) F 2) u.le]
  apply lt_of_le_of_lt _ (pow_lt_pow_left₀ m
    (mul_nonneg (zero_le_one.trans y) D.le) (by decide : 2 ≠ 0))
  rw [mul_pow]
  have J : M*A ≤ T^2 := (le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ y (by norm_num : 2 ≠ 0))
  exact (mul_le_mul_of_nonneg_left s.mark.close o.le).trans
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right J (sq_nonneg _))

public lemma confluence (s : Scene c n k L η A R Y) (p : a ∈ ball c R)
    (l : j < i) (u : i < k) (e : critical j a = -(quad a)^[j] (Y a)) :
    ∃ X, Pull c R k X ∧ X a = a ∧ ∀ x ∈ ball c R,
      (quad x)^[i] (X x) = (quad x)^[i] (Y x) := by
  have w := SignCross.once e (l.trans u)
  rw [critical_eq,s.pull.ends _ p] at w
  obtain ⟨X,F,E⟩ := Punctures.extend s.free p le_rfl w
  refine ⟨X,F,E,?_⟩
  exact Pull.unique (Coupled.shift F u.le) (Coupled.shift s.pull u.le) s.free (Nat.sub_le _ _) p
    (by rw [E,← critical_eq];exact SignCross.once e l)

end PhaseFlat
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
