module

public import MandelbrotArea.SurgeryShortLiftStop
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
# Bounded propagation from a small orbit value using only an initial fraction
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShortLift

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

public lemma Control.next (F : Control q K C) (k : 1 ≤ K)
    (p : 0 < ε) (u : ε ≤ 1/8) (a : 256*ε*C^2 < 1)
    (v : 5*K ≤ H) (w : 128*K < H*(ε/2)^(q+1))
    (e : B = 65536*((q+1:ℕ):ℝ)^3) :
    Control (q+1) K (32*B*H) := by
  have j : 1 ≤ B := by
    rw [e]
    linarith only [one_le_pow₀ (by exact_mod_cast Nat.succ_pos q : 1 ≤ ((q+1:ℕ):ℝ)) (n:=3)]
  have o : 1 ≤ H := by linarith only [k,v]
  have g : 3*H ≤ 32*B*H := by
    linarith only [o,le_mul_of_one_le_left (zero_le_one.trans o) j]
  intro c z x n m r d s P D t W l Y E
  let L := H*r
  have y := one_pos.trans_le o
  have h : 0 < L := mul_pos y P
  have g' : r ≤ L := le_mul_of_one_le_left P.le o
  have f (i) (u : i < m) : 32*B*L ≤ ‖critical i c‖ := by
    unfold L
    rw [← mul_assoc]
    exact Y i u
  have X := central s h l (Nat.succ_pos _) e f (E.trans g')
  rcases lift p u X h l rfl with Z|Z
  · have Q (i) (_z' : i < n) (l' : dist (critical i c) ((quad c)^[n] z) < L) :
        n ≤ q*m+(i+1) := by
      have i' : m ≤ i := by
        by_contra! v
        have B₀ := dist_triangle (critical i c) ((quad c)^[n] z) 0
        rw [dist_zero_right,dist_zero_right] at B₀
        linarith only [f i v,h,le_mul_of_one_le_left h.le j,l',B₀,E,g']
      rw [Nat.succ_mul] at l
      omega
    obtain ⟨d',w'⟩ := F.stop s D t (fun i b ↦ W i b.le) X p u a Z Q
    have U := dist_triangle ((quad c)^[n] x) ((quad c)^[n] z) 0
    rw [dist_zero_right,dist_zero_right] at U
    have W' : 3*L ≤ 32*B*H*r := by
      unfold L
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right g P.le
    exact ⟨by linarith only [U,d',E,g',W'],by linarith only [w',h,W']⟩
  have Q : 128*K*‖(quad c)^[n] z‖ < L*(ε/2)^(q+1) := by
    unfold L
    linarith only [mul_lt_mul_of_pos_right w P,
      mul_le_mul_of_nonneg_left E (by positivity : 0 ≤ 128*K)]
  obtain ⟨x',z'⟩ := free k D t W Z Q
  exact ⟨by linarith only [x',mul_le_mul_of_nonneg_left E (zero_le_one.trans k),
    mul_le_mul_of_nonneg_right v P.le,mul_le_mul_of_nonneg_right g P.le,mul_pos y P],
    by linarith only [z',E,mul_le_mul_of_nonneg_right g P.le,
      mul_le_mul_of_nonneg_right v P.le,le_mul_of_one_le_left P.le k,P]⟩

public lemma fraction (b : 1 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/8 ∧ 256*ε*C^2 < 1 := by
  have h := one_pos.trans_le b
  refine ⟨1/(512*C^2),by positivity,?_,?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [one_le_pow₀ b (n:=2)]
  field_simp
  norm_num

public theorem control (k : 1 ≤ K) (q : ℕ) :
    ∃ C, 1 ≤ C ∧ Control q K C := by
  induction q with
  | zero => exact ⟨2*K,by linarith only [k],start k⟩
  | succ q ih =>
    obtain ⟨C,b,F⟩ := ih
    obtain ⟨ε,p,u,a⟩ := fraction b
    let H := max (5*K) ((128*K+1)/(ε/2)^(q+1))
    have v : 5*K ≤ H := le_max_left _ _
    have w : 128*K < H*(ε/2)^(q+1) :=
      (lt_add_one _).trans_le ((div_le_iff₀ (by positivity)).mp (le_max_right _ _))
    refine ⟨32*(65536*((q+1:ℕ):ℝ)^3)*H,?_,F.next k p u a v w rfl⟩
    have y : 1 ≤ H := by linarith only [v,k]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by norm_num : (1:ℝ) ≤ 32) (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 65536)
        (one_le_pow₀ (by exact_mod_cast Nat.succ_pos q : 1 ≤ ((q+1:ℕ):ℝ))))) y

end ShortLift

end
end MandelbrotArea.Periods.Surgery
