module

public import MandelbrotArea.RimReturnGapRigidLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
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
# At most one prefix can approach the critical value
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
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

namespace Extension
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

public lemma omitted (h : Guided c n k L η) (p : 0 < i) (u : i ≤ k) :
    (L^2/4)*‖dyn c i‖/4 ≤ dist (critical i c) c := by
  by_contra! t
  have w : c ∈ ball ((quad c)^[i] c) ((L^2/4)*‖deriv ((quad c)^[i]) c‖/4) := by
    rw [mem_ball,dist_comm,(state c c i).2.deriv,← critical_eq]
    exact t
  obtain ⟨y,e,F⟩ := koebe_quarter' ((iterate_entire c i).mono (subset_univ _))
    ((Rotor.clear h).injective u) w
  rw [← Nat.sub_add_cancel p,iterate_succ_apply',quad] at F
  have Z := add_right_cancel (F.trans (zero_add c).symm)
  exact (Rotor.clear h).avoids (i-1) (by omega) y e (eq_zero_of_pow_eq_zero Z)

public lemma escape (h : Guided c n k L η) (p : 0 < i) (u : i ≤ k)
    (e : dist x c ≤ L^2/128) :
    L^2/2 ≤ dist ((quad c)^[i] x) c := by
  have P := h.pos
  have G := (physical_growth ((iterate_entire c i).mono (subset_univ _))
    ((Rotor.clear h).injective u) (z:=x)
    (by linarith only [e,sq_pos_of_pos P])).1
  rw [(state c c i).2.deriv,← critical_eq] at G
  change _ ≤ 2*dist x c*‖dyn c i‖ at G
  have V : L^2 ≤ dist (critical i c) c := by
    rw [← Nat.sub_add_cancel p,square_distance]
    exact pow_le_pow_left₀ P.le (h.earlier _ (by omega)) 2
  linarith only [G,V,dist_triangle_left (critical i c) c ((quad c)^[i] x),
    mul_le_mul_of_nonneg_right e (norm_nonneg (dyn c i)),omitted h p u,sq_nonneg L]

public lemma unique (h : Guided c n k L η) (a : q ≤ k+1)
    (p : i < q) (u : j < q)
    (e : dist ((quad c)^[q-i] x) c ≤ L^2/128)
    (f : dist ((quad c)^[q-j] x) c ≤ L^2/128) : i = j := by
  have R (i j : ℕ) (t : i < j) (y : j < q)
      (m : dist ((quad c)^[q-i] x) c ≤ L^2/128)
      (l : dist ((quad c)^[q-j] x) c ≤ L^2/128) : False := by
    have V := escape h (Nat.sub_pos_of_lt t) (by omega) l
    rw [← iterate_add_apply,show j-i+(q-j)=q-i by omega] at V
    linarith only [V,m,sq_pos_of_pos h.pos]
  exact le_antisymm (le_of_not_gt (fun t ↦ R _ _ t p f e))
    (le_of_not_gt (fun t ↦ R _ _ t u e f))

end Extension

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
