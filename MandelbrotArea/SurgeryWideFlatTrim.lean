module

public import MandelbrotArea.SurgeryWideFlatReturn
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
# Localize possible singularities to returns near the critical value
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
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}

/-- All critical images returning to the indicated scale by time q have index at most k.
The injectivity requirement in Base stops at k, which can be much smaller than q. -/
public structure Trim (c : ℂ) (k q : ℕ) (L T : ℝ) : Prop where
  core : Extension.Base c k L
  late : ∀ j ≤ q, (dist (critical j c) c ≤ (T+1)*L^2) → j ≤ k

public lemma Trim.index (h : Trim c k q L T) (z : dist x c ≤ T*L^2) (l : i < q)
    (b : dist (critical i c) x ≤ L^2) : i ≤ k :=
  h.late _ l.le (by linarith only [z,b,dist_triangle (critical i c) x c])

public lemma Trim.last (h : Trim c k q L T) (u : 0 < q) (t : 1 ≤ T) :
    L^2 ≤ dist (critical q c) c := by
  by_contra! d
  have e := h.late q le_rfl (d.le.trans (le_mul_of_one_le_left (sq_nonneg _)
    (by linarith only [t])))
  apply d.not_ge
  rw [← Nat.sub_add_cancel u,square_distance]
  exact pow_le_pow_left₀ h.core.pos.le (h.core.earlier _ (by omega)) 2

@[expose] public def NearIndex (c x : ℂ) (q k i : ℕ) (L : ℝ) :=
  i < q ∧ i ≤ k ∧ dist ((quad c)^[q-i] x) c ≤ L^2/128

public lemma NearIndex.unique (h : Extension.Base c k L) (a : NearIndex c x q k i L)
    (b : NearIndex c x q k j L) : i = j := by
  have f (i j : ℕ) (r : i < j) (u : NearIndex c x q k i L)
      (v : NearIndex c x q k j L) : False := by
    have l := v.1
    have w := v.2.1
    have y := Extension.escape h (Nat.sub_pos_of_lt r) (by omega) v.2.2
    rw [← iterate_add_apply,show j-i+(q-j)=q-i by omega] at y
    linarith only [y,u.2.2,sq_pos_of_pos h.pos]
  exact le_antisymm (le_of_not_gt fun r ↦ f _ _ r b a)
    (le_of_not_gt fun r ↦ f _ _ r a b)

public lemma Trim.obstacle (h : Trim c k q L T) (o : Extension.Free c x q L δ)
    (a : dist x c ≤ T*L^2) (b : δ ≤ 1)
    (p : 0 < R) (v : R ≤ δ*L^2/4096) (e : Attached c x z q L δ)
    (w : ¬Backward.Inverse c ((quad c)^[q] z) z q R) :
    ∃ i, NearIndex c x q k i L ∧ dist (critical i c) ((quad c)^[q] z) < R := by
  have P := h.core.pos
  by_contra! A
  have Z : ∀ j ≤ q, Backward.Inverse c ((quad c)^[q] z) ((quad c)^[q-j] z) j R := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      exact Backward.trivial_inverse _ p
    | succ j ih =>
      intro l
      obtain ⟨g,F,t⟩ := ih (by omega)
      apply Backward.advance F
      · rw [t,show q-j=q-(j+1)+1 by omega,iterate_succ_apply']
      rintro ⟨r,f,r₀⟩
      have d := mem_ball.mp (coord_at F f).1
      rw [r₀,← critical_eq] at d
      have n : dist (critical j c) x ≤ δ*L^2/1024 := by
        linarith only [d,e.value,v,p,dist_triangle (critical j c) ((quad c)^[q] z) x]
      have J : j < q := by omega
      have y : δ < ‖dyn c j‖ := by
        by_contra! Y
        linarith only [o _ J Y,n,p,v]
      have m := h.index a J (by
        linarith only [n,mul_le_mul_of_nonneg_right b (sq_nonneg L),sq_nonneg L])
      have U : dist ((quad c)^[q-j] z) c < L^2/128 := by
        by_contra! Y
        have H := (Rescaling.crossing F ⟨r,f,r₀⟩ (show 0 < L^2/128 by positivity)
          ((h.core.clear.injective m).mono (ball_subset_ball (by linarith only [sq_nonneg L])))
          (by rwa [t])).2
        linarith only [mul_lt_mul_of_pos_right y (sq_pos_of_pos P),H,p,v]
      exact d.not_ge (A j ⟨J,m,e.transfer h.core m J y n U⟩)
  apply w
  simpa only [Nat.sub_self,iterate_zero_apply] using Z q le_rfl

public theorem Trim.avoiding (h : Trim c k q L T) (o : Extension.Free c x q L δ)
    (a : dist x c ≤ T*L^2) (b : δ ≤ 1) : ∃ y, Avoiding c x y q L δ := by
  by_cases m : ∃ i, NearIndex c x q k i L
  · obtain ⟨i,t⟩ := m
    refine ⟨critical i c,?_⟩
    intro z R e p v D
    by_contra W
    obtain ⟨j,l,G⟩ := h.obstacle o a b p v e W
    rw [NearIndex.unique h.core t l] at D
    exact D.not_gt G
  refine ⟨c,?_⟩
  intro z R e p v _
  by_contra W
  obtain ⟨j,l,_⟩ := h.obstacle o a b p v e W
  exact m ⟨j,l⟩

end WideFlat

end
end MandelbrotArea.Periods.Surgery
