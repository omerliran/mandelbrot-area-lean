module

public import MandelbrotArea.RimReturnGapBranchesVisit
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
# Local bounds for a first encounter over a small disk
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

namespace Sweep
open Extension ContactsAtScale
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

namespace Branches
open Packet
variable {l₀ a₁ a₂ : ℕ}

public lemma floor (s : c ∉ attracting) (a : ContactsAtScale.Hit c n m R g v)
    (b : δ ≤ 1-‖v‖) : δ*R ≤ 16*(‖critical n c‖+R)^2*‖dyn c m‖ := by
  have p := a.chart.pos
  have V : ball v δ ⊆ Renorm.disk := by
    apply ball_subset_ball'
    rw [dist_zero_right]
    linarith only [b]
  have A := a.chart.slope a.inside
  rw [a.reaches] at A
  change ‖dyn c m‖*‖deriv g v‖ = R at A
  by_contra! B
  let D := ‖critical n c‖+R
  have d : 0 < D := by unfold D;positivity
  have M : (2*D)^2 < δ*‖deriv g v‖/4 := by
    apply lt_of_mul_lt_mul_right _ (norm_nonneg (dyn c m))
    unfold D
    linarith only [B,congrArg (fun t : ℝ ↦ δ*t) A]
  apply s (mem_iUnion.mpr ⟨m+1,disk_attracts (z:=0) (r:=D) (R:=2*D)
    d (by linarith only [d]) ?_⟩)
  intro z e
  have Q : quad c z ∈ ball (g v) (δ*‖deriv g v‖/4) := by
    rw [mem_ball,a.reaches,quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp e).le 2).trans_lt M
  obtain ⟨w,l,E⟩ := koebe_quarter' (a.chart.ana.mono V) (a.chart.inj.mono V) Q
  rw [mem_closedBall,dist_zero_right,iterate_succ_apply,← E,a.chart.solves _ (V l)]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
  exact add_le_add_right (mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp (V l))).le _

public lemma cap (H : Base c k L) (l : n ≤ k) (A : ContactsAtScale.Hit c n m R g v) :
    L^2*‖dyn c m‖ < 64*R := by
  have p := H.pos
  have b := A.prior
  have V : L^2/8 ≤ dist (g 0) c := by
    rw [A.base,show n-m=n-m-1+1 by omega,square_distance]
    have a := pow_le_pow_left₀ p.le (H.earlier (n-m-1) (by omega)) 2
    linarith only [a,sq_nonneg L]
  have I := H.clear.injective (show m ≤ k by omega)
  have U := (Rescaling.crossing A.chart ⟨v,A.inside,A.reaches⟩ (show 0 < L^2/8 by positivity)
    (I.mono (ball_subset_ball (by linarith only [sq_nonneg L]))) V).2
  linarith only [U]

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
