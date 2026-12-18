module

public import MandelbrotArea.FailedSplit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Successive critical values along a single backward orbit

At each depth retain the current disk until a critical value actually
occurs on this sheet. At that step the new radius is exactly the
modulus of the corresponding return.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

variable {X : ℕ → ℂ}

public inductive Trail (c : ℂ) (R τ : ℝ) (X : ℕ → ℂ) : ℕ → ℝ → Prop
| start : Trail c R τ X 0 (128*R)
| skip {i : ℕ} {r : ℝ} : Trail c R τ X i r → Trail c R τ X (i+1) r
| drop {i : ℕ} {r : ℝ} : Trail c R τ X i r → Hit c R τ X i r → Trail c R τ X (i+1) ‖critical i c‖

public lemma Trail.high (h : Trail c R τ X i r) : r ≤ 128*R := by
  induction h with
  | start => exact le_rfl
  | skip _ ih => exact ih
  | drop _ b ih => exact b.lt.le.trans ih

@[expose] public def Reached (c : ℂ) (R τ : ℝ) (X : ℕ → ℂ) (i : ℕ) (S : Set ℂ) :=
  ∃ r, Trail c R τ X i r ∧
    (r < 64*R ∨ 64*R ≤ r ∧ ∃ g, Pullback c 0 i r g ∧ (S ∩ (g '' disk)).Nonempty)

public lemma extend (p : 0 < R)
    (k : X (i+1) ∈ S) (a : Pullback c 0 i r g)
    (t : quad c '' S ⊆ g '' closedBall 0 (1/64))
    (v : MapsTo ((quad c)^[i]) (quad c '' S) (ball 0 R))
    (z : 64*R ≤ ρ) (l : ρ ≤ r) (w : Trail c R τ X (i+1) ρ)
    (u : c ∈ g '' disk → ρ ≤ ‖critical i c‖) :
    Reached c R τ X (i+1) S := by
  obtain ⟨f,d,o,j⟩ := restrict_disk a (by linarith : 0 < ρ) l
  have m : c ∉ f '' disk := by
    intro e
    have y := u (o e)
    obtain ⟨x,s,rfl⟩ := e
    have q := center_eq d s
    rw [← critical_eq] at q
    exact y.not_gt (q.trans_lt (mul_lt_of_lt_one_right d.pos (mem_ball_zero_iff.mp s)))
  have H := mem_image_of_mem (quad c) k
  have C : closedBall (0:ℂ) (1/64) ⊆ disk := closedBall_subset_ball (by norm_num)
  obtain ⟨G,D,E⟩ := next d m (j _ (image_mono C (t H))
    ((mem_ball_zero_iff.mp (v H)).trans_le (by linarith)))
  exact ⟨ρ,w,.inr ⟨z,_,D,_,k,E⟩⟩

public lemma reached (p : 0 < R) (q : τ ≤ 1/8)
    (s : IsPreconnected S) (v : MapsTo ((quad c)^[n]) S (ball 0 R))
    (x : Backward c X n) (m : X n ∈ S) (b : ¬Split c R n S) :
    Reached c R τ X n S := by
  induction n generalizing S with
  | zero =>
    obtain ⟨g,a,t⟩ := start (c:=c) (show 0 < 128*R by positivity)
      (ball_subset_ball (by linarith : R ≤ 128*R) (v m))
    exact ⟨_,.start,.inr ⟨by linarith,_,a,_,m,t⟩⟩
  | succ i ih =>
    have z : IsPreconnected (quad c '' S) :=
      s.image _ (entire c 1).continuous.continuousOn
    have k : MapsTo ((quad c)^[i]) (quad c '' S) (ball 0 R) := by
      rintro _ ⟨y,u,rfl⟩
      exact v u
    have w : X i ∈ quad c '' S := ⟨_,m,x _ i.lt_succ_self⟩
    obtain ⟨r,h,d|⟨a,g,y,e⟩⟩ := ih z k (fun _ t ↦ x _ (Nat.lt_succ_of_lt t))
      w (fun d ↦ b d.prepend)
    · exact ⟨_,h.skip,.inl d⟩
    have t := small_piece y a z k e
    by_cases o : c ∈ g '' disk
    · have j : ∃ u ∈ quad c '' S, τ*R^2 ≤ dist u c := by
        by_contra! H
        refine b ⟨0,i,rfl,fun u l ↦ ?_,r,g,a,h.high,y,t⟩
        have A := H _ (mem_image_of_mem _ l)
        rw [dist_eq_norm,quad,add_sub_cancel_right,norm_pow] at A
        change u ∈ ball 0 (R/2)
        rw [mem_ball_zero_iff]
        nlinarith [mul_le_mul_of_nonneg_right q (sq_nonneg R)]
      obtain ⟨u,l,f⟩ := j
      have j : Hit c R τ X i r := ⟨a,h.high,g,y,o,t w,u,t l,f⟩
      rcases lt_or_ge ‖critical i c‖ (64*R) with D|D
      · exact ⟨_,h.drop j,.inl D⟩
      exact extend p m y t k D j.lt.le (h.drop j) (fun _ ↦ le_rfl)
    exact extend p m y t k a le_rfl h.skip (fun v ↦ (o v).elim)

end
end MandelbrotArea.Periods.Renorm.Contraction
