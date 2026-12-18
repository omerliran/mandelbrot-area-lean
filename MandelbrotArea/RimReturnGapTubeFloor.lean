module

public import MandelbrotArea.RimReturnGapTubeMark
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
# A common lower bound in the enlarged tube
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

@[expose] public def region (c : ℂ) (k : ℕ) (Q η d : ℝ) :=
  Tube c {y | Earlier c k y} Q η d

public lemma enlarge (r : η ≤ 1) (p : 0 < d)
    (u : z ∈ region c k T η d) (m : dist x z ≤ η/2*d) :
    x ∈ region c k (T+1) (η/2) d := by
  refine ⟨?_,?_⟩
  · linarith only [dist_triangle x z c,u.1,m,mul_le_mul_of_nonneg_right r p.le,p]
  intro y v
  linarith only [u.2 _ v,dist_triangle_left z y x,m]

public theorem floor (b : 1 ≤ K) (t : 1 ≤ T) (q : 0 < η) (r : η ≤ 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ {c z : ℂ} {k i : ℕ} {B d : ℝ}, Scale c k d K B →
      c ∉ attracting → i < k → z ∈ region c k (T+1) (η/2) d →
      d < M*‖(quad c)^[i] z‖^2 := by
  let L := (η/2)/(T+1)/(32*(K*scaleCost))
  have K₀ := one_pos.trans_le b
  have T₀ := one_pos.trans_le t
  have H := one_pos.trans_le Span.scale_one
  have U : 0 < L := by unfold L;positivity
  refine ⟨2/L^2,by positivity,?_⟩
  intro c z k i B d h s l v
  have o := h.pos
  have J := earlier_lower (half_pos q) (by linarith only [r,t] : η/2 ≤ T+1)
    o v (by positivity : 0 < Real.sqrt d/(32*(K*scaleCost))) (fun _ e ↦ h.floor s e.le) l
  have X : L * Real.sqrt d ≤ ‖(quad c)^[i] z‖ := by
    exact le_of_eq_of_le (by unfold L;ring) J
  have e := pow_le_pow_left₀ (by positivity) X 2
  rw [mul_pow,Real.sq_sqrt o.le] at e
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
  linarith only [e,mul_pos (sq_pos_of_pos U) o]

public lemma free (p : 0 < d) (t : 0 < η)
    (u : z ∈ region c k T η d) (l : i < k) : (quad c)^[i] z ≠ 0 := by
  intro e
  have M := u.2 _ ⟨i,l,e⟩
  rw [dist_self] at M
  exact (mul_pos t p).not_ge M

end PhaseTube
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
