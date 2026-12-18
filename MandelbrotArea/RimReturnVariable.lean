module

public import MandelbrotArea.RimReturnDepthOrder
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
# A uniform bound on connected sets covered by varying first entrances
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

/-- Both the iteration time and the target radius can vary from point
to point. There is no regularity requirement on the choices. -/
public theorem Missing.variable_diameter (a : Missing c) (s : InfiniteReturns c)
    (u : r < 1) (k : 0 < C) (b : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R S}, 0 < R → R < δ → IsPreconnected S →
      (∀ x ∈ S, ∃ j : Overlap.Lift c R, x ∈ j.g '' ball 0 r) →
      (∃ x ∈ S, dist x c ≤ (C*R)^2) → Narrow S (ε*R^2) := by
  let α := (1+r)/2
  have p : r < α := by unfold α;linarith only [u]
  have q : α < 1 := by unfold α;linarith only [u]
  obtain ⟨δ,d,h⟩ := a.group p q
  obtain ⟨η,e,w⟩ := a.diameter s q C (show 0 < ε/(2*1024^2) by positivity)
  refine ⟨min δ (η/1024),lt_min d (by positivity),?_⟩
  rintro R S o t P H ⟨x,x₀,m⟩
  have L (y : ℂ) (y₀ : y ∈ S) : dist x y < ε/(2*1024^2) * (1024*R)^2 := by
    obtain ⟨I,W,_,A,B,E,F⟩ := Overlap.finite_link (V:=fun j : Overlap.Lift c R ↦ j.g '' ball 0 r)
      (P:=fun _ ↦ True) P x₀ y₀ (by
        intro z z₀
        obtain ⟨j,f⟩ := H z z₀
        exact ⟨j,trivial,f,Overlap.inner_open j.branch.source u,
          (convex_ball _ _).isPreconnected.image _ (j.branch.source.ana.continuousOn.mono
            (ball_subset_ball u.le))⟩)
    obtain ⟨i,_,J⟩ := h (I:=I) o (lt_min_iff.mp t).1 A ⟨x,B⟩ (by
      intro z z₀
      obtain ⟨j,f,g⟩ := mem_iUnion₂.mp (F z₀)
      exact mem_iUnion₂.mpr ⟨j,f,image_mono ball_subset_closedBall g⟩)
    have i₀ := o.trans_le i.lower
    have M : i.d < η := by linarith only [i.upper,(lt_min_iff.mp t).2]
    have N := w i₀ M i₀ le_rfl i.branch i.guard J
      ⟨x,B,m.trans (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left i.lower k.le) 2)⟩
    exact (N _ B _ E).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ i₀.le i.upper 2) (by positivity))
  intro y a z b
  linarith only [L _ a,L _ b,dist_triangle_left y z x]

public theorem Missing.varying_entry (a : Missing c) (s : InfiniteReturns c) (t : 1 < A) :
    ∃ δ r : ℝ, 0 < δ ∧ r < 1 ∧ ∀ {R m x d}, 0 < R → R < δ → R ≤ d → d ≤ 256*R →
      ‖(quad c)^[m] x‖ ≤ d → (∀ j < m, A*d ≤ ‖(quad c)^[j] x‖) →
        ∃ j : Overlap.Lift c R, x ∈ j.g '' ball 0 r := by
  let B := min 2 ((A+1)/2)
  have p : 1 < B := lt_min one_lt_two (by linarith only [t])
  have y := one_pos.trans p
  have z : B < A := (min_le_right _ _).trans_lt (by linarith only [t])
  have e : B ≤ 2 := min_le_left _ _
  let α := (B+1)/(2*B)
  let r := (3+B)/(2*(B+1))
  have u : r < 1 := (div_lt_one (by positivity)).mpr (by linarith only [p])
  have k : α < 1 := (div_lt_one (by positivity)).mpr (by linarith only [p])
  have Q : (0:ℝ) < α := by unfold α; positivity
  have j : α * B = (B+1)/2 := by unfold α;field_simp
  obtain ⟨δ,q,h⟩ := a.entry s ((one_lt_div y).mpr z) u Q k
  refine ⟨δ/512,r,by positivity,u,?_⟩
  intro R m x d o b L U H P
  have W := o.trans_le L
  have X := mul_pos y W
  have J : B*d < δ := by linarith only [b,mul_le_mul_of_nonneg_right e W.le,U]
  let v := (quad c)^[m] x / ((α*(B*d):ℝ):ℂ)
  have d₀ := mul_pos Q X
  have w : ‖v‖ < r := by
    rw [show v = (quad c)^[m] x / ((α*(B*d):ℝ):ℂ) from rfl,norm_div,Complex.norm_real,
      Real.norm_of_nonneg d₀.le,div_lt_iff₀ d₀,← mul_assoc α,j]
    have f : r * ((B+1)/2*d) = (3+B)/4*d := by
      have J₀ : 0 < B+1 := by positivity
      unfold r
      field_simp
      ring
    rw [f]
    exact H.trans_lt (lt_mul_of_one_lt_left W (by linarith only [p]))
  obtain ⟨g,f,M,N⟩ := h X J w.le (show (quad c)^[m] x = linear (α*(B*d)) v by
    rw [linear];unfold v; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr d₀.ne')])
    (fun i l ↦ by rw [← mul_assoc,div_mul_cancel₀ _ y.ne']; exact P i l)
  have Z : α*(B*d) ≤ B*d := mul_le_of_le_one_left X.le k.le
  refine ⟨⟨_,m,g,?_,?_,f,fun i l ↦ Z.trans (N i l)⟩,v,mem_ball_zero_iff.mpr w,M⟩
  · rw [← mul_assoc,j]
    exact L.trans (le_mul_of_one_le_left W.le (by linarith only [p]))
  exact Z.trans (by linarith only [U,o,mul_le_mul_of_nonneg_right e W.le])

/-- A connected set near the critical value is small if each of its
points makes some strict first entrance at one of the given scales. -/
public theorem Missing.varying (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < A) (k : 0 < C) (b : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R S}, 0 < R → R < δ → IsPreconnected S →
      (∀ x ∈ S, ∃ m d, R ≤ d ∧ d ≤ 256*R ∧ ‖(quad c)^[m] x‖ ≤ d ∧
        ∀ j < m, A*d ≤ ‖(quad c)^[j] x‖) →
      (∃ x ∈ S, dist x c ≤ (C*R)^2) → Narrow S (ε*R^2) := by
  obtain ⟨δ,r,d,u,h⟩ := a.varying_entry s t
  obtain ⟨η,e,w⟩ := a.variable_diameter s u k b
  refine ⟨min δ η,lt_min d e,?_⟩
  intro R S o j p H y
  apply w o (lt_min_iff.mp j).2 p _ y
  intro x z
  obtain ⟨m,L,f,g,k,v⟩ := H _ z
  exact h o (lt_min_iff.mp j).1 f g k v

/-- One and the same point enters all the indicated disks by their
peripheral annuli. The final landing gives an upper bound on each
of these times. -/
public theorem Missing.all_rims (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < A) (k : 0 < C) (b : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R S m}, 0 < R → R < δ → IsPreconnected S →
      MapsTo ((quad c)^[m]) S (closedBall 0 R) →
      (∃ x ∈ S, dist x c ≤ (C*R)^2) → ¬Narrow S (ε*R^2) →
      ∃ x ∈ S, ∀ d ∈ Icc R (256*R), ∃ i < m, d < ‖(quad c)^[i] x‖ ∧
        ‖(quad c)^[i] x‖ < A*d ∧ ∀ j < i, A*d ≤ ‖(quad c)^[j] x‖ := by
  classical
  obtain ⟨δ,e,w⟩ := a.varying s t k b
  refine ⟨δ,e,?_⟩
  intro R S m o h p M y v
  by_contra! H
  apply v
  apply w o h p _ y
  intro x z
  obtain ⟨d,D,Y⟩ := H x z
  have L := o.trans_le D.1
  have Q : ‖(quad c)^[m] x‖ ≤ d := (mem_closedBall_zero_iff.mp (M z)).trans D.1
  have V : ∃ i, ‖(quad c)^[i] x‖ < A*d :=
    ⟨m,Q.trans_lt (lt_mul_of_one_lt_left L t)⟩
  let i := Nat.find V
  have I : i ≤ m := Nat.find_min' V (Q.trans_lt (lt_mul_of_one_lt_left L t))
  have Z : ∀ j < i, A*d ≤ ‖(quad c)^[j] x‖ :=
    fun j l ↦ le_of_not_gt (Nat.find_min V l)
  refine ⟨i,d,D.1,D.2,?_,Z⟩
  rcases I.eq_or_lt with e|l
  · rw [e]
    exact Q
  by_contra! U
  obtain ⟨j,J,B⟩ := Y i l U (Nat.find_spec V)
  exact (Z j J).not_gt B

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
