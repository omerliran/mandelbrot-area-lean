module

public import MandelbrotArea.RimReturnGapHullHeight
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
# Propagation of size bounds past a shielded phase circuit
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
namespace PhaseHull
open Rescaling Rescaling.Span Rescaling.Growth Preimages PhaseTube Envelope
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public structure Frame (c : ℂ) (k : ℕ) (r T η : ℝ) (S : Set ℂ) : Prop where
  base : c ∈ S
  conn : IsPreconnected S
  clean : S ⊆ PhaseTube.region c (k+1) T η (r^2)

public lemma standard (s : c ∉ attracting) (b : 1 ≤ B) (h : Shielded c k B) :
    PhaseTube.Scale c k (‖critical k c‖^2) B 1 :=
  ⟨sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero s k)),b,le_rfl,
    by rintro _ ⟨i,l,e⟩;exact h i l _ e,by rw [one_mul]⟩

public theorem carry (b : 1 ≤ B) (t : 1 ≤ T) (q : 0 < η) (u : η ≤ 1) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c x a : ℂ} {n i : ℕ} {r : ℝ} {S : Set ℂ},
      c ∉ attracting → Shielded c n B → r = ‖critical n c‖ →
      Frame c n r T η S → a ∈ S → x ∈ S → i ≤ n →
      ‖(quad c)^[i] a‖ ≤ A*r → ‖(quad c)^[i] x‖ ≤ C*r := by
  have X := one_pos.trans_le b
  have Z := one_pos.trans_le t
  have Y := one_pos.trans_le Span.scale_one
  let V := (η/2)/(T+1)/(64*(B*scaleCost))
  have V₀ : 0 < V := by unfold V;positivity
  obtain ⟨C,o,J⟩ := transfer T (show 0 < η/8 by positivity)
    (show 0 < 1/V by positivity) A
  refine ⟨C,o,?_⟩
  rintro c x a n i _ S s h rfl g m l v z
  let r := ‖critical n c‖
  have p : 0 < r := norm_pos_iff.mpr (LocalSize.no_zero s n)
  apply J p g.conn m l (fun _ e ↦ (g.clean e).1) (iterate_entire c i) _ z
  intro y w h' e
  have W := PhaseTube.enlarge u (sq_pos_of_pos p) (g.clean w) (x:=h')
    (by linarith only [mem_ball.mp e,mul_pos q (sq_pos_of_pos p)])
  have P : ∀ i < n+1, 32*(r/(32*(B*scaleCost))) ≤ ‖critical i c‖ := by
    intro j j'
    have F := (standard s b h).floor s (Nat.le_of_lt_succ j')
    rwa [Real.sqrt_sq (norm_nonneg _)] at F
  have K := earlier_lower (half_pos q) (by linarith only [u,t] : η/2 ≤ T+1)
    (sq_pos_of_pos p) W (by positivity) P (Nat.lt_succ_of_le v)
  rw [one_div,lt_inv_mul_iff₀ V₀]
  apply lt_of_lt_of_le _ K
  exact lt_of_lt_of_eq (lt_add_of_pos_right _ (mul_pos V₀ p)) (by unfold V; ring)

end PhaseHull
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
