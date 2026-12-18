module

public import MandelbrotArea.RimReturnGapExtendBase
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
# A label bound from a common lower bound on earlier critical values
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

public lemma Base.spacing (h : Base c k L) (p : i < j) (u : j ≤ k+1)
    (a : (quad c)^[i] x = 0) (b : (quad c)^[j] y = 0) :
    L ≤ 4*‖mulAt c y j‖*dist x y := by
  obtain ⟨f,Q,o⟩ := land h.pos b (fun l v ↦ by rw [dist_zero_right];exact h.earlier _ (by omega))
  have V : x ∉ f '' disk := by
    rintro ⟨w,U,rfl⟩
    have H := Backward.through Q (Nat.sub_le j i)
    rw [show j-(j-i)=i by omega] at H
    exact Backward.omit_origin H (Nat.sub_pos_of_lt p) ⟨w,U,a⟩
  have B := (show Sheet f from ⟨Q.ana,Q.inj⟩).quarter V
  have D := Q.slope origin
  rw [o] at B D
  rw [dist_comm]
  linarith only [D,mul_le_mul_of_nonneg_left B (norm_nonneg (mulAt c y j))]

public theorem Base.label_ceiling (p : 0 < κ) (u : κ < 1) :
    ∃ M : ℕ, ∀ {c : ℂ} {k : ℕ} {L : ℝ} {I : Finset ℕ},
      Base c k L → InfiniteReturns c → (∀ q ∈ I, Label c k L κ q) →
      I.card < M := by
  have U := one_pos.trans_le (stretch_one p u)
  have G : 0 < Rotor.slope κ := by unfold Rotor.slope Rotor.span;positivity
  obtain ⟨M,t⟩ := capacity (Rotor.span κ) (show 0 < 1/(4*Rotor.slope κ) by positivity)
  refine ⟨M+1,?_⟩
  intro c k L I h s y
  choose X e b d using fun i : I ↦ (y i i.property).root s
  have q (i j : I) (v : i.val < j.val) : 1/(4*Rotor.slope κ)*L ≤ dist (X i) (X j) := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀' (by positivity)]
    linarith only [h.spacing v (y j j.property).2.1 (b i) (b j),
      mul_le_mul_of_nonneg_right (d j) (dist_nonneg (x:=X i) (y:=X j))]
  have m := t X (a:=0) h.pos (fun i ↦ by rw [dist_zero_right];exact e i)
    (fun i j a ↦ (lt_or_gt_of_ne (show i.val ≠ j.val from fun f ↦ a (Subtype.ext f))).elim
      (q i j) (fun v ↦ by rw [dist_comm];exact q j i v))
  simpa only [Fintype.card_coe] using Nat.lt_succ_of_le m

public lemma Base.label (f : Drop c i m ε) (h : Base c k L) (s : InfiniteReturns c)
    (a : i ≤ k+1) (b : 16*‖dyn c i‖ ≤ 1)
    (u : dist (critical i c) c ≤ T*L^2)
    (p : 0 < κ) (q : 32768*κ ≤ 1) (v : 1024*κ*T ≤ 1) :
    Label c k L κ (i-m) := by
  have j := f.short
  obtain ⟨B,z,t⟩ := f.toStableDrop.guided (no_short s _) b u h.pos
    (fun _ l ↦ h.earlier _ (by omega)) p q v
  exact ⟨by omega,by omega,i,B,z,t⟩

public theorem Base.blocked (h : Base c k L) (p : 0 < R)
    (a : i ≤ k+1) (b : 0 < m) (e : m < i)
    (t : ¬ Backward.Inverse c (critical i c) (critical m c) (i-m) R) :
    ∃ j < i-m, dist (critical j c) (critical i c) < R ∧
      L^2*‖dyn c j‖ < 64*R := by
  have r := h.pos
  by_contra! u
  have Z : ∀ j ≤ i-m, Backward.Inverse c (critical i c) (critical (i-j) c) j R := by
    intro j
    induction j with
    | zero =>
      intro _
      exact Backward.trivial_inverse _ p
    | succ j ih =>
      intro l
      obtain ⟨g,q,w⟩ := ih (by omega)
      apply Backward.advance q
      · rw [w,show i-j=i-(j+1)+1 by omega]
        rfl
      intro v
      have V : L^2/8 ≤ dist (g 0) c := by
        rw [w,show i-j=i-j-1+1 by omega,square_distance]
        have A := pow_le_pow_left₀ r.le (h.earlier (i-j-1) (by omega)) 2
        linarith only [A,sq_nonneg L]
      have I := h.clear.injective (show j ≤ k by omega)
      obtain ⟨H,U⟩ := Rescaling.crossing q v (show 0 < L^2/8 by positivity)
        (I.mono (ball_subset_ball (by linarith only [sq_nonneg L]))) V
      linarith only [u j (by omega) H,U]
  apply t
  simpa only [Nat.sub_sub_self e.le] using Z (i-m) le_rfl

end Extension

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
