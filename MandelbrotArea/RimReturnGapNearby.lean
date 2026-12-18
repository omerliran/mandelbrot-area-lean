module

public import MandelbrotArea.RimReturnGapShift
import Ray.Analytic.Log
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
# From an isolated obstruction to a comparable landing near the critical value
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

/-- At scale L the start is in a square-scale disk about the critical value,
the derivative is at most D/L, and all earlier iterates avoid the disk of radius L/T. -/
@[expose] public def Nearby (c : ℂ) (k : ℕ) (L C D T : ℝ) : Prop :=
  ∃ z : ℂ, (quad c)^[k] z = 0 ∧ dist z c ≤ C*L^2 ∧ L*‖mulAt c z k‖ ≤ D ∧
    ∀ i < k, L ≤ T*‖(quad c)^[i] z‖

public lemma excludes (s : InfiniteReturns c) (h : Missing c)
    (p : 0 ≤ C) (q : 0 ≤ D) (t : 1 ≤ T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k L}, 0 < L → L < δ → ¬ Nearby c k L C D T := by
  obtain ⟨δ,r,M⟩ := h.factor s one_lt_two (2*T*(1+C)) (show 0 < D+1 by positivity)
  have o := one_pos.trans_le t
  refine ⟨δ,r,?_⟩
  rintro k L a b ⟨z,e,d,v,u⟩
  let R := L/(2*T)
  have A : 0 < R := by unfold R; positivity
  have B : R ≤ L := div_le_self a.le (by linarith only [t])
  have Z : L = 2*T*R := (mul_div_cancel₀ L (by positivity : 2*T ≠ 0)).symm
  have K : dist z c ≤ (2*T*(1+C)*R)^2 := by
    apply d.trans
    rw [show 2*T*(1+C)*R=(1+C)*L by rw [Z];ring,mul_pow]
    exact mul_le_mul_of_nonneg_right (by linarith only [p,sq_nonneg C]) (sq_nonneg _)
  have F (i) (l : i < k) : 2*R ≤ ‖(quad c)^[i] z‖ := by
    apply le_of_mul_le_mul_left _ o
    linarith only [Z,u i l]
  have U := M A (B.trans_lt b) (x:=z) (m:=k) (by rw [e,norm_zero]; exact A.le) F K
  linarith only [U,v,mul_le_mul_of_nonneg_right B (norm_nonneg (mulAt c z k))]

public theorem nearby_clear (s : NoShort c n) (a : 0 < η) (b : η < 1)
    (l : m < n) (p : 0 < L) (j : d = R*‖v‖)
    (Y : Expansion.Pullback c (critical n c) n d f) (z : f 0 = c)
    (Q : Expansion.Pullback c (critical n c) m R g) (w : g 0 = critical (n-m) c)
    (v₀ : v ∈ disk) (e : g v = c)
    (H : Expansion.Pullback c (critical m c) m (4096*η*d) G) (q : G 0 = c)
    (A₀ : ∀ i < n-m-1, L ≤ ‖critical i c‖)
    (V : ‖deriv G 0‖ = 64*L^2) (W : ‖dyn c m‖*(64*L^2) = 4096*η*d)
    (J : ‖dyn c n‖ ≤ A*‖dyn c m‖) (N : ‖dyn c m‖ ≤ 8*K*‖dyn c n‖) :
    Nearby c (n-m-1) L (9*(K/η^3)+16) (16*(1024*A/η)) (9*stretch (1-η)) := by
  obtain ⟨u,U,F,x,X,M,P⟩ := slide a b l Y z Q w v₀ e j H q
  let k := n-m-1
  have O : n-m=k+1 := by unfold k; omega
  have I : k+1 ≤ n := by omega
  rw [O] at P
  have E := P
  rw [iterate_succ_apply'] at E
  obtain ⟨t,r⟩ := crossing_size H q p V M E
  have Z := approach_slope s a l O Y z H q U F X M P t J
  have L₀ := approach_size s a Y z U F W N
  obtain ⟨y,D₀,D₁,D₂,D₃⟩ := shift (s.weaken I) p A₀ rfl r
  refine ⟨y,D₀,?_,?_,?_⟩
  · linarith only [D₁,L₀]
  · linarith only [Z,mul_le_mul_of_nonneg_left D₂ p.le]
  intro i t₀
  have Z₀ := before Y U (t₀.trans_le (Nat.le_of_succ_le I))
  rw [z,← critical_eq,F] at Z₀
  exact (A₀ i t₀).trans (Z₀.trans
    ((mul_le_mul_of_nonneg_left (D₃ _ t₀) (show 0 ≤ stretch (1-η) from sq_nonneg _)).trans_eq
      (by ring)))

public theorem nearby (s : NoShort c n) (a : 0 < η) (b : η < 1)
    (l : m < n) (p : 0 < L) (j : d = R*‖v‖)
    (Y : Expansion.Pullback c (critical n c) n d f) (z : f 0 = c)
    (Q : Expansion.Pullback c (critical n c) m R g) (w : g 0 = critical (n-m) c)
    (v₀ : v ∈ disk) (e : g v = c)
    (H : Expansion.Pullback c (critical m c) m (4096*η*d) G) (q : G 0 = c)
    (B₀ : ∀ i < n, i ≠ m → 4096*η*d ≤ dist (critical i c) (critical m c))
    (V : ‖deriv G 0‖ = 64*L^2) (W : ‖dyn c m‖*(64*L^2) = 4096*η*d)
    (J : ‖dyn c n‖ ≤ A*‖dyn c m‖) (N : ‖dyn c m‖ ≤ 8*K*‖dyn c n‖) :
    Nearby c (n-m-1) L (9*(K/η^3)+16) (16*(1024*A/η)) (9*stretch (1-η)) :=
  nearby_clear s a b l p j Y z Q w v₀ e H q (central_clear H q p V B₀) V W J N

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
