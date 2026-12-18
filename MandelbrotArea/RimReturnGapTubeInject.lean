module

public import MandelbrotArea.RimReturnGapTubeSpeed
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
# A disk of injectivity at an accessible phase point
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
namespace PhaseTube
open Rescaling Rescaling.Span Rescaling.Growth RootRing Preimages
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma inside (h : Growth.Crossing S δ a z) (e : z ≠ a) : z ∈ S :=
  (h (fun x ↦ x = a ∨ x ∈ S) (Or.inl rfl) (fun _ _ _ m _ _ ↦ Or.inr m)).resolve_left e

public theorem injective (b : 1 ≤ K) (B : ℝ) (t : 1 ≤ T) (q : 0 < η) (r : η ≤ 1) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {c x : ℂ} {k : ℕ} {d : ℝ}, Scale c k d K B →
      c ∉ attracting → x ≠ c →
      Growth.Crossing (region c k T η d) ((η/2)/8*d) c x →
      InjOn ((quad c)^[k]) (ball x (d/M)) := by
  obtain ⟨C,v,F⟩ := derivative b B (show 1 ≤ T+1 by linarith only [t]) (half_pos q)
    (by linarith only [r])
  let M := max C (16/η)
  have u : 1 ≤ M := v.trans (le_max_left _ _)
  have a := one_pos.trans_le u
  refine ⟨M,u,?_⟩
  intro c x k d h s e g
  have o := h.pos
  have Z : region c k T η d ⊆ region c k (T+1) (η/2) d :=
    fun z m ↦ enlarge r o m (by rw [dist_self];positivity)
  have A := Z (inside g.reverse e.symm)
  have E := inside g e
  have δ : d/M ≤ η/2/8*d := by
    have X := (div_le_iff₀ q).mp (show 16/η ≤ M from le_max_right _ _)
    rw [div_le_iff₀ a]
    linarith only [mul_le_mul_of_nonneg_right X o.le]
  have L (z) (l : z ∈ ball x (d/M)) : z ∈ region c k (T+1) (η/2) d :=
    enlarge r o E (by linarith only [mem_ball.mp l,δ,mul_pos q o])
  apply inject_slow (div_pos o a) (fun _ j z l ↦ free o (half_pos q) (L z l) j)
  intro i j z l
  have P : Growth.Crossing (region c k (T+1) (η/2) d) (η/2/8*d) c z :=
    fun p r u ↦ u x (Z E) z (L z l)
      ((dist_comm x z).trans_le ((mem_ball.mp l).le.trans δ)) (g.mono Z p r u)
  rw [div_mul_eq_mul_div,div_le_iff₀ a,one_mul]
  exact (F h s j A (L z l) P).trans (le_max_left _ _)

end PhaseTube
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
