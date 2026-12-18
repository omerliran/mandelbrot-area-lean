module

public import MandelbrotArea.BoundaryPullbacks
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
# A universal lower bound on inverse derivative mass

At arbitrarily small radii r the univalent returns to B(0,r)
carry at least a constant times r in inverse derivative. Both the
constant and the eligible times are independent of the restrictions
used to witness infinite renormalization.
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

public theorem Gate.shrinking (s : Gate c τ δ R U) : Shrinking c := by
  have h := s.control.returns.exceptional_mem.1
  refine ⟨h,fun y ↦ ?_⟩
  by_cases a : y ∈ body c
  · obtain ⟨r,p,t⟩ := s.shrink_at (y:=y) ⟨subset_closure a,by rw [s.empty]; simp⟩
    exact ⟨r,p,t⟩
  obtain ⟨r,p,m⟩ := (Recurrence.region h).empty a
  refine ⟨r/4096,by positivity,fun ε t ↦ ?_⟩
  filter_upwards [(Recurrence.region h).large h a (2*r/ε) (by positivity)] with n q S k b x w z l
  obtain ⟨g,d,e⟩ := free p m (x:=x) (n:=n)
    (ball_subset_ball (by linarith : r/4096 ≤ r) (b w))
  exact d.diameter (mem_ball_self (by positivity)) k b ⟨x,w,e⟩ t q w l

public theorem Gate.impossible (s : Gate c τ δ R U) : False := by
  have h := s.control.returns
  obtain ⟨q,⟨A,B,d⟩,e⟩ := ((infinite_iff.mp h).and_eventually
    (shrinking_turn s.shrinking s.empty s.pos)).exists
  have t := tile_conn d 1
  have k : c ∈ tile c q A 1 := ⟨0,d.critical,by simp [quad]⟩
  have narrow (r : ℝ) (a : 0 < r) (u : r ≤ R)
      (w : ∀ x ∈ filled ((quad c)^[q]) A, ‖x‖ < r) :
      ∀ x ∈ filled ((quad c)^[q]) A, ‖x‖ < r/2 := by
    intro x j
    have v : MapsTo ((quad c)^[q-1]) (tile c q A 1) (ball 0 r) :=
      fun _ h ↦ mem_ball_zero_iff.mpr (w _ (wrap h d.pos))
    have g := mem_closedBall.mp (s.control.contract a (u.trans s.le) t.2 v k
      (show quad c x ∈ tile c q A 1 from ⟨_,j,rfl⟩))
    rw [dist_eq_norm,quad,add_sub_cancel_right,norm_pow] at g
    nlinarith [mul_le_mul_of_nonneg_right s.control.small (sq_nonneg r)]
  have f (i : ℕ) : ∀ x ∈ filled ((quad c)^[q]) A, ‖x‖ < R*(1/2)^i := by
    induction i with
    | zero => simpa using e _ _ d
    | succ i ih =>
      rw [pow_succ,← mul_assoc,← div_eq_mul_one_div]
      exact narrow _ (by have := s.pos; positivity)
        (mul_le_of_le_one_right s.pos.le (pow_le_one₀ (by norm_num) (by norm_num))) ih
  have l := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul R)
  rw [mul_zero] at l
  have w : ‖(quad c)^[q] 0‖ ≤ 0 :=
    ge_of_tendsto l (Eventually.of_forall fun i ↦ (f i _ (Level.advance d.critical)).le)
  rw [← Nat.sub_add_cancel d.pos,zero_start] at w
  exact (norm_pos_iff.mpr (h.no_center _)).not_ge w

public theorem heavy :
    ∃ L : ℝ, 0 < L ∧ ∀ c, InfiniteReturns c → ∀ δ : ℝ, 0 < δ → ¬ Light c L δ := by
  obtain ⟨I,d⟩ := net
  let τ : ℝ := 1/(8*10^I.card)
  have p : 0 < τ := by unfold τ; positivity
  have a : τ ≤ 1/8 := by
    unfold τ
    exact one_div_le_one_div_of_le (by norm_num) (by
      linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10) (n:=I.card)])
  let L := 50000/τ
  have l : 0 < L := by unfold L; positivity
  have w : 49152 < L*τ := by rw [show L = 50000/τ from rfl,div_mul_cancel₀ _ p.ne']; norm_num
  refine ⟨L,l,fun c h δ u g ↦ ?_⟩
  have m : 0 < δ/128 := by positivity
  have k : Small c τ (δ/128) :=
    of_light h l p a w m (by rwa [mul_div_cancel₀ _ (by norm_num : (128:ℝ) ≠ 0)])
  obtain ⟨_,s⟩ := gate k m le_rfl ⟨I,d,by
    unfold τ
    field_simp
    norm_num⟩
  exact s.impossible

public theorem inverse_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ c, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
      ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ ∃ I : Finset ℕ,
        (∀ i ∈ I, Eligible c i ∧ ‖critical i c‖ ≤ r) ∧
        C*r < ∑ i ∈ I, ‖(dyn c i)⁻¹‖ := by
  obtain ⟨L,a,h⟩ := heavy
  refine ⟨1/(2*L),by positivity,fun c s δ t ↦ ?_⟩
  have p := h c s δ t
  unfold Light at p
  push Not at p
  obtain ⟨r,d,e,I,k,v⟩ := p
  refine ⟨r,d,e,I,k,?_⟩
  rw [one_div,inv_mul_lt_iff₀ (by positivity : 0 < 2*L)]
  exact v

end
end MandelbrotArea.Periods.Renorm.Contraction
