module

public import MandelbrotArea.RimReturnGapVisitOrder
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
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
# A single disk of injectivity at the critical value for all earlier iterates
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
namespace ContactsAtScale
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma central (p : 0 < ρ) (q : 0 < d)
    (H : ∀ x : ℂ, x ≠ c → dist x c ≤ d → InjOn f (ball x ρ)) :
    InjOn f (ball c (ρ/2)) := by
  let e := min (ρ/2) d
  have y : 0 < e := lt_min (half_pos p) q
  let x := c + (e:ℂ)
  have E : dist x c = e := by
    rw [dist_eq_norm,show x = c+(e:ℂ) from rfl,add_sub_cancel_left,Complex.norm_real,
      Real.norm_of_nonneg y.le]
  apply (H x (dist_pos.mp (by rw [E];exact y)) (E.trans_le (min_le_right _ _))).mono
  intro z a
  rw [mem_ball]
  linarith only [mem_ball.mp a,dist_triangle_right z x c,E.trans_le (min_le_left (ρ/2) d)]

public theorem injective (b : 1 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℂ} {n i : ℕ}, c ∉ attracting → Shielded c n B →
      i ≤ n → InjOn ((quad c)^[i]) (ball c (δ*‖critical n c‖^2)) := by
  let η := 1/(2*B)
  have t := one_pos.trans_le b
  have p : 0 < η := by unfold η;positivity
  have v : η ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [b])
  obtain ⟨M,m,H⟩ := PhaseTube.injective b 1 (le_refl (1:ℝ)) p v
  have k := one_pos.trans_le m
  refine ⟨1/M/2,by positivity,?_⟩
  intro c n i s h l
  have U := PhaseHull.standard s b h
  have D := U.pos
  have V (x) (e : dist x c ≤ η/2/8*‖critical n c‖^2) :
      x ∈ PhaseTube.region c n 1 η (‖critical n c‖^2) := by
    have G : 2*(η*‖critical n c‖^2) = ‖critical n c‖^2/B := by
      unfold η;ring
    refine ⟨by linarith only [e,mul_le_mul_of_nonneg_right v D.le,D],?_⟩
    rintro z ⟨j,u,r⟩
    have W := (div_le_iff₀' t).mpr (h j u.le _ r)
    linarith only [G,e,dist_triangle z x c,dist_comm x z,W,mul_pos p D]
  have Y : InjOn ((quad c)^[n]) (ball c (1/M/2*‖critical n c‖^2)) := by
    rw [show 1/M/2*‖critical n c‖^2 = ‖critical n c‖^2/M/2 by ring]
    apply central (by positivity) (by positivity : 0 < η/2/8*‖critical n c‖^2)
    intro x y z
    apply H U s y
    exact fun _ m o ↦ o c (V c (by rw [dist_self];positivity)) x (V _ z)
      (by rwa [dist_comm]) m
  intro x y z w a
  apply Y y w
  rw [← Nat.sub_add_cancel l,iterate_add_apply,iterate_add_apply,a]

end ContactsAtScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
