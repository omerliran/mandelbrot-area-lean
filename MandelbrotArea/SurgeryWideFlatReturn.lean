module

public import MandelbrotArea.SurgeryWideFlatBlocks
public import MandelbrotArea.LocalCubicTargetGain
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A fixed relative disk of near identity from a weak visit to an omitted target
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace WideFlat

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ShortLift MassLift LocalCubic.Target
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}

public lemma from_region {M₀ : ℕ} (h : Packed M₀ ε) (f : Region c n i N r A)
    (s : NoShort c (n+1)) (w : Start c y m R) (e : 10000000000*r ≤ R)
    (g : 2*dist (critical n c) y ≤ r) (v : 0 < m) (z : n+1 ≤ q*m)
    (p : 0 < N) (d : 128*(q:ℝ)^2*(q*(64*((M₀:ℝ)+1))^2+1) < N) :
    Return c y m R ε := by
  by_contra t
  have l := f.time
  have q₀ : 0 < q := Nat.pos_of_ne_zero fun o ↦ by simp [o] at z
  have x := norm_pos_iff.mpr (s.weaken (show i ≤ n+1 by omega)).nonzero
  have r₀ : 0 < r := by
    linarith only [f.room,f.pos,dist_nonneg (x:=critical i c) (y:=critical n c)]
  have r₁ : 0 < R := by linarith only [e,r₀]
  have a : Start c (critical n c) m r := by
    intro k u
    linarith only [w k u,e,g,r₀,dist_triangle (critical k c) (critical n c) y]
  have b := f.geometry
  have u := count_bound (s.weaken (Nat.succ_le_succ l)) (f.start a)
    f.pos b.1 v (by linarith only [f.pos,b.1,b.2.2]) b.2.2 f.width
  have Y := large_count q₀ p d (relative_time z l) u
  have K := h.blocks (N:=N) (q:=q) (I:=hits c (critical i c) i A) r₁ (half_pos x) w t
    (fun j k ↦ by
      linarith only [(f.close k).2.1,e,g,r₀,dist_triangle (critical j c) (critical n c) y])
    (fun _ j ↦ f.range j) (fun j k ↦ (Nat.lt_succ_of_le ((f.close k).1.trans l)).trans_le z)
  have U : (M₀:ℝ) ≤ (64*((M₀:ℝ)+1))^2 := by
    linarith only [sq_nonneg (M₀:ℝ),Nat.cast_nonneg (α:=ℝ) M₀]
  apply Y.not_ge
  refine le_trans (Nat.cast_le.mpr K) ?_
  rw [Nat.cast_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left U (by positivity)) (by positivity)

public theorem weak_return (q : ℕ) (e : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c y : ℂ} {n m : ℕ} {R r : ℝ},
      NoShort c (n+1) → 0 < r → r ≤ ‖critical n c‖ → 10000000000*r ≤ R →
      2*dist (critical n c) y ≤ r → 0 < m → n+1 ≤ q*m →
      Start c y m R → C*‖critical n c‖*‖dyn c (n+1)‖ ≤ r → Return c y m R ε := by
  obtain ⟨M₀,h⟩ := packed e
  obtain ⟨N,p,d⟩ := LocalCubic.Target.choose_scale q ((M₀:ℝ)+1)
  refine ⟨2*(N:ℝ)^4,by positivity,?_⟩
  intro c y n m R r s a t f g v z w l
  obtain ⟨i,A,u⟩ := LocalCubic.Target.region s a t p l
  exact from_region h u s w f g v z p d

public theorem gain_return (s : c ∈ exceptional) (u : ¬Ample c) (p : 0 < δ)
    (a : 0 < A) (q : ℕ) (e : 0 < ε) (g : 0 < α) (l : α ≤ 1) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ Contacts.gain c n →
      ∀ m : ℕ, n+1 ≤ q*m → Start c (critical n c) m (α*‖critical n c‖) →
        Return c (critical n c) m (α*‖critical n c‖) ε := by
  obtain ⟨C,d,h⟩ := weak_return q e
  have z : 0 < α/10000000000 := by positivity
  filter_upwards [LocalCubic.Target.witness s u p a d z (by linarith only [l])] with n f
  intro b r m v t
  obtain ⟨i,k,o,w,x⟩ := f b r
  have y := norm_pos_iff.mpr (LocalSize.no_zero s.2 n)
  have j : 0 < m := Nat.pos_of_ne_zero fun k ↦ by simp [k] at v
  exact h (no_short_of_out s.2 _) (mul_pos z y) o (by exact le_of_eq (by ring)) w j (by omega) t x

end WideFlat

end
end MandelbrotArea.Periods.Surgery
