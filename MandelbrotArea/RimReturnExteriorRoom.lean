module

public import MandelbrotArea.RimReturnExteriorPass
public import MandelbrotArea.QuadTrackLevel
public import MandelbrotArea.QuadFlightFit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
# Deep landing coordinates and pullbacks close to the critical value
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

namespace Exterior
open Expansion Envelope Rescaling.Span
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

public structure Room (c : ℂ) (n : ℕ) (K r T : ℝ) : Prop where
  scale : Scale c n ‖critical n c‖ K
  land : DeepLanding c n r (T*‖critical n c‖)
  size : 32*K^2 ≤ r/‖critical n c‖^2

public lemma room (s : Scale c n ‖critical n c‖ K) (a : 32*K^3 ≤ T)
    (h : Contacts.Deep c n (1000*T)) : ∃ r, Room c n K r T := by
  have k := s.one
  have p := norm_pos_iff.mpr s.nz
  have u : 1 ≤ T := by linarith only [a,one_le_pow₀ k (n:=3)]
  obtain ⟨r,y⟩ := Powers.chart s.nz u h
  have z := y.radius
  refine ⟨r,s,y,(le_div_iff₀ (by positivity)).mpr ?_⟩
  have m := pos_of_mul_pos_right (y.width.trans_eq y.size.symm) z.le
  apply le_of_mul_le_mul_right _ m
  rw [y.size]
  linarith only [mul_le_mul_of_nonneg_right (s.dyn.trans_le s.upper)
    (by positivity : 0 ≤ 32*K^2*‖critical n c‖),mul_le_mul_of_nonneg_right a p.le]

namespace Room
variable (H₁ : Room c n K r T)
include H₁

public lemma large : 32*K^2*‖critical n c‖^2 ≤ r :=
  (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr H₁.scale.nz))).mp H₁.size

public lemma small : r ≤ K*T*‖critical n c‖^2 := by
  have u : 1 ≤ K*(‖dyn c n‖*‖critical n c‖) := by rw [H₁.scale.dyn]; exact H₁.scale.lower
  linarith only [mul_le_mul_of_nonneg_left u H₁.land.radius.le,
    congrArg (fun d : ℝ ↦ K*‖critical n c‖*d) H₁.land.size]

public lemma lift (v : A*‖critical n c‖^2 ≤ r)
    (y : dist z (critical n c) < A*‖critical n c‖^2*‖dyn c n‖/4) :
    ∃ x : ℂ, dist x c < A*‖critical n c‖^2 ∧ (quad c)^[n] x = z := by
  have b : ball c (A*‖critical n c‖^2) ⊆ ball c (64*r) :=
    ball_subset_ball (by linarith only [v,H₁.land.radius])
  have j : z ∈ ball ((quad c)^[n] c) ((A*‖critical n c‖^2)*‖deriv ((quad c)^[n]) c‖/4) := by
    rw [mem_ball,(state c c n).2.deriv,← critical_eq]
    exact y
  obtain ⟨x,p,u⟩ := koebe_quarter' ((iterate_entire c n).mono (subset_univ _))
    ((H₁.land.injective le_rfl).mono b) j
  exact ⟨x,mem_ball.mp p,u⟩

public lemma upper (u : dist x c ≤ r) (v : dist y c ≤ r) :
    dist ((quad c)^[n] y) ((quad c)^[n] x) ≤ 2*‖dyn c n‖*dist y x := by
  rw [dist_eq_norm,dist_eq_norm]
  apply (convex_closedBall c r).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (iterate_entire c n _ (mem_univ z)).differentiableAt) _
    (mem_closedBall.mpr u) (mem_closedBall.mpr v)
  intro z w
  rw [(state c z n).2.deriv]
  exact (H₁.land.move le_rfl w).2

end Room

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
