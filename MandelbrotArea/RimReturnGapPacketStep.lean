module

public import MandelbrotArea.RimReturnGapPacketSide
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
# Preserving the side of zero at a weak return or a blocked inverse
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

namespace Packet
variable {i₀ j₀ : ℕ}

public lemma earlier (B : Base c k L) (S : InfiniteReturns c) (u : n ≤ k+1)
    (t : 1 ≤ T) (a : 16*T*‖dyn c n‖ ≤ 1) (y : dist (critical n c) c ≤ T*L^2) :
    ∃ m, 0 < m ∧ m < n ∧ ‖dyn c m‖ ≤ 8*‖dyn c n‖ ∧
      separation c L m n ≤ 8*T*‖dyn c n‖*L^2 := by
  have e : 16*‖dyn c n‖ ≤ 1 := by
    linarith only [a,mul_le_mul_of_nonneg_right t (norm_nonneg (dyn c n))]
  have i : 0 < n := by
    by_contra! d
    rw [Nat.eq_zero_of_le_zero d] at e
    norm_num [dyn,mulAt,orbit] at e
  let R := 4*‖c‖*‖dyn c n‖+1
  have p₀ : 0 < R := by unfold R; positivity
  have F : ¬ Backward.Inverse c (critical n c) c n R := by
    intro Q
    have Z : 4*‖c‖*‖dyn c n‖+1 ≤ 4*‖c‖*‖dyn c n‖ := Q.slope i
    linarith only [Z]
  have s := no_short S n
  obtain ⟨m,l,D,f,g,v,_,Q,w,q,z,Y,b⟩ := obstruction s p₀ F
  have U := stop_distance Q q z
  have N : ‖dyn c m‖ ≤ 8*‖dyn c n‖ := by
    have W := slope_compare s ⟨f,Y,b⟩ l one_pos le_rfl (by rw [U];simp)
    norm_num at W
    exact W
  have J : 0 < m := by
    by_contra! d
    rw [Nat.eq_zero_of_le_zero d] at N
    have H : ‖dyn c 0‖ = 1 := by simp [dyn,orbit]
    linarith only [e,N,H]
  have G : dist (critical m c) (critical n c) ≤ 8*T*‖dyn c n‖*L^2 := by
    rw [U,← chart_size Y b]
    linarith only [mul_le_mul_of_nonneg_left (short_radius s e Y b) (norm_nonneg (dyn c n)),
      mul_le_mul_of_nonneg_left y (norm_nonneg (dyn c n))]
  exact ⟨m,J,l,N,(side ⟨l,Q,w,q,z⟩ B.pos J (B.earlier _ (by omega))
    (by linarith only [G,mul_le_mul_of_nonneg_right a (sq_nonneg L),sq_pos_of_pos B.pos])).trans G⟩

public lemma blocked (B : Base c k L) (p : 0 < R) (d : R ≤ L^2)
    (a : i ≤ k+1) (b : 0 < m) (e : m < i)
    (t : ¬ Backward.Inverse c (critical i c) (critical m c) (i-m) R) :
    ∃ j, 0 < j ∧ j < i-m ∧ separation c L j i < R ∧ L^2*‖dyn c j‖ < 64*R := by
  have r := B.pos
  obtain ⟨j,l,g,v,H⟩ := ContactsAtScale.first (c:=c) p (Nat.sub_le i m)
    (by rwa [Nat.sub_sub_self e.le])
  have P : 0 < j := by
    by_contra! A
    have G := H.interior
    rw [Nat.eq_zero_of_le_zero A,show critical 0 c = c by rfl,dist_comm,
      ← Nat.sub_add_cancel (Nat.zero_lt_of_lt e),square_distance] at G
    exact G.not_ge (d.trans (pow_le_pow_left₀ r.le (B.earlier _ (by omega)) 2))
  have V : L^2/8 ≤ dist (g 0) c := by
    rw [H.base,show i-j=i-j-1+1 by omega,square_distance]
    have A := pow_le_pow_left₀ r.le (B.earlier (i-j-1) (by omega)) 2
    linarith only [A,sq_nonneg L]
  have I := B.clear.injective (show j ≤ k by omega)
  obtain ⟨W,U⟩ := Rescaling.crossing H.chart ⟨v,H.inside,H.reaches⟩ (show 0 < L^2/8 by positivity)
    (I.mono (ball_subset_ball (by linarith only [sq_nonneg L]))) V
  exact ⟨j,P,l,(side H r P (B.earlier _ (by omega)) (W.trans_le d)).trans_lt W,
    by linarith only [U]⟩

end Packet

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
