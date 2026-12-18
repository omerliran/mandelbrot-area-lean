module

public import MandelbrotArea.RimReturnGapPowerDiaEncounter
public import MandelbrotArea.RimReturnGapCoupledSlope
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
# Transport to another endpoint, up to the first change of sign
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

namespace Power
variable {u₀ b₁ γ : ℝ}

namespace Diameter
open Contact
variable {N : ℕ}

public lemma coordinate (p : 0 < R) (b : dist z x ≤ (1-δ)*R) :
    ‖coord x R z‖ ≤ 1-δ := by
  rwa [coord,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_le_iff₀ p,← dist_eq_norm]

public lemma coordinate_dist (p : 0 < R) (x y z : ℂ) :
    dist (coord x R y) (coord x R z) * R = dist y z := by
  rw [dist_eq_norm,coord,coord,← sub_div,sub_sub_sub_cancel_right,norm_div,
    Complex.norm_real,Real.norm_of_nonneg p.le,div_mul_cancel₀ _ p.ne',dist_eq_norm]

public lemma speed (h : Expansion.Pullback c x m R g) (l : m ≤ n) (o : 0 < m)
    (v : u ∈ Renorm.disk) (t : quad c (g u) = quad c (critical (n-m) c)) :
    ‖dyn c n‖ * ‖deriv g u‖ = R*‖dyn c (n-m)‖ := by
  have y := h.slope v
  rw [Coupled.same t o] at y
  rw [Visits.chain_rule (Nat.sub_le n m),Nat.sub_sub_self l,norm_mul,mul_right_comm,y]

public lemma scale (h : Expansion.Pullback c x m R g) (o : 0 < m)
    (v : ‖u‖ ≤ 1-δ) :
    δ*‖deriv g u‖ ≤ 4*‖g u‖ := by
  have U : ball u δ ⊆ Renorm.disk := ball_subset_ball' (by rw [dist_zero_right];linarith only [v])
  by_contra! e
  apply Backward.omit_origin h o
  apply image_mono U
  apply koebe_quarter' (h.ana.mono U) (h.inj.mono U)
  rw [mem_ball,dist_zero_left]
  linarith only [e]

@[expose] public def Similar (c : ℂ) (n i m : ℕ) (z : ℂ) (R δ C : ℝ) : Prop :=
  ‖dyn c (i-m)‖*‖dyn c n‖ ≤ C*‖dyn c (n-m)‖*‖dyn c i‖ ∧
  ‖dyn c (n-m)‖*‖dyn c i‖ ≤ C*‖dyn c (i-m)‖*‖dyn c n‖ ∧
  dist (critical (i-m) c) z * ‖dyn c n‖ ≤ C*dist (critical i c) (critical n c)*‖dyn c (n-m)‖ ∧
  δ*R*‖dyn c (n-m)‖ ≤ 4*‖critical (n-m) c‖*‖dyn c n‖

public theorem shift (d : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c x : ℂ} {n i m : ℕ} {R : ℝ} {g : ℂ → ℂ},
      Window c x i m R δ g → 0 < m → m ≤ i → m ≤ n →
      dist (critical n c) x ≤ (1-δ)*R →
      quad c (g (coord x R (critical n c))) = quad c (critical (n-m) c) →
      Similar c n i m (g (coord x R (critical n c))) R δ C := by
  obtain ⟨C,b,W⟩ := transport d
  refine ⟨C,b,?_⟩
  intro c x n i m R g h o l t e k
  let u := coord x R (critical i c)
  let v := coord x R (critical n c)
  have p := h.chart.pos
  have a : ‖u‖ ≤ 1-δ := coordinate p h.endpt
  have w : ‖v‖ ≤ 1-δ := coordinate p e
  have A := speed h.chart l o (mem_ball_zero_iff.mpr (show ‖u‖ < 1 by linarith only [a,d]))
    (congrArg (quad c) h.base)
  have B := speed h.chart t o (mem_ball_zero_iff.mpr (show ‖v‖ < 1 by linarith only [w,d])) k
  have y : ‖g v‖ = ‖critical (n-m) c‖ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (g v)^2 = (critical (n-m) c)^2 from
      add_right_cancel k) with z|z
    · rw [z]
    rw [z,norm_neg]
  have L := scale h.chart o w
  rw [y] at L
  have T : dist (g u) (g v) ≤ C*‖deriv g v‖*dist u v := by
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_closedBall (0:ℂ) (1-δ)).norm_image_sub_le_of_norm_deriv_le
      (fun z r ↦ (h.chart.ana _ (closedBall_subset_ball (show 1-δ < 1 by
        linarith only [d]) r)).differentiableAt)
      (fun _ r ↦ W h.chart.ana h.chart.inj (mem_closedBall_zero_iff.mp r) w)
      (mem_closedBall_zero_iff.mpr w) (mem_closedBall_zero_iff.mpr a)
  rw [show g u = _ from h.base] at T
  refine ⟨?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ p
    rw [← mul_assoc,← A]
    linarith only [mul_le_mul_of_nonneg_right (W h.chart.ana h.chart.inj a w)
      (show 0 ≤ ‖dyn c n‖*‖dyn c i‖ by positivity),
      congrArg (fun x ↦ C*x*‖dyn c i‖) B]
  · apply le_of_mul_le_mul_left _ p
    rw [← mul_assoc,← B]
    linarith only [mul_le_mul_of_nonneg_right (W h.chart.ana h.chart.inj w a)
      (show 0 ≤ ‖dyn c n‖*‖dyn c i‖ by positivity),
      congrArg (fun x ↦ C*x*‖dyn c n‖) A]
  · rw [← coordinate_dist p x (critical i c) (critical n c)]
    linarith only [mul_le_mul_of_nonneg_right T (norm_nonneg (dyn c n)),
      congrArg (fun x ↦ C*x*dist u v) B]
  linarith only [mul_le_mul_of_nonneg_right L (norm_nonneg (dyn c n)),
    congrArg (fun x ↦ δ*x) B]

end Diameter

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
