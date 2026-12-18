module

public import MandelbrotArea.BandCoverage
public import MandelbrotArea.RealLevels
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Common signs along all noncentral real translates

If two real points of a translate enclose zero, the gap argument
applied to that translate forces zero to lie on it. The singleton
intersection would then make zero periodic.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace Level

variable {c : ℝ} {q i : ℕ} {U V : Set ℂ} (h : Level (c:ℂ) q U V)
include h

public lemma no_cross (z : UnboundedLevels (c:ℂ)) (p : 0 < i) (l : i < q)
    {a b : ℝ} (u : a ≤ 0) (v : 0 ≤ b)
    (r : (a:ℂ) ∈ (quad (c:ℂ))^[i] '' filled ((quad (c:ℂ))^[q]) U)
    (t : (b:ℂ) ∈ (quad (c:ℂ))^[i] '' filled ((quad (c:ℂ))^[q]) U) : False := by
  let K := filled ((quad (c:ℂ))^[q]) U
  let L := (quad (c:ℂ))^[i] '' K
  have co : Continuous ((quad (c:ℂ))^[i]) := continuous_iff_continuousAt.mpr fun w ↦
    (iterate_entire _ _ _ (mem_univ _)).continuousAt
  have d : IsCompact L := h.restriction.compact.image co
  have a1 : IsPreconnected L := h.connected.isPreconnected.image _ co.continuousOn
  obtain ⟨B,g⟩ := orbit_bound (c := (c:ℂ)) h.pos h.restriction.relatively_compact
  have b1 : ∃ B : ℝ, ∀ x ∈ L, ∀ k : ℕ, ‖(quad (c:ℂ))^[k] x‖ ≤ B := by
    refine ⟨B,?_⟩
    rintro _ ⟨w,hw,rfl⟩ k
    rw [← iterate_add_apply]
    exact g w (fun j ↦ subset_closure (hw j)) _
  have m : (L ∩ K).Subsingleton := by
    rw [inter_comm]; exact h.thin _ p l
  have e : ((0:ℝ):ℂ) ∈ L := by
    apply trace_between h.restriction.compact.isClosed r t _ m ⟨u,v⟩
      (by rw [Complex.ofReal_zero]; exact h.critical)
    intro x hx k n
    exact stable_interior h.restriction.open_source h.restriction.compact
      (Barrier.stable (c := c) d a1 b1 r t hx.1 hx.2 n) k
  rw [Complex.ofReal_zero] at e
  exact z.no_repeat 0 h.pos (h.common p l h.critical e)

public theorem same_direction (z : UnboundedLevels (c:ℂ)) (p : 0 < i) (l : i < q)
    (k : ℕ) :
    ‖(quad (c:ℂ))^[i] 0 + (quad (c:ℂ))^[i+q*k] 0‖ =
    ‖(quad (c:ℂ))^[i] 0‖ + ‖(quad (c:ℂ))^[i+q*k] 0‖ := by
  have a := h.visit i
  have b := h.visit (i+q*k)
  rw [Nat.mod_eq_of_lt l] at a
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l] at b
  obtain ⟨x,hx⟩ := Doubling.real_orbit c i
  obtain ⟨y,hy⟩ := Doubling.real_orbit c (i+q*k)
  rw [hx] at a
  rw [hy] at b
  rw [hx,hy,← Complex.ofReal_add,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_add_eq_add_abs_iff]
  rcases le_total 0 x with j|j <;> rcases le_total 0 y with r|r
  · exact Or.inl ⟨j,r⟩
  · exact (h.no_cross z p l r j b a).elim
  · exact (h.no_cross z p l j r a b).elim
  · exact Or.inr ⟨j,r⟩

end Level

/-- Earlier translates point far enough from the negative of the
first visit. This is automatic on the real line at a true level. -/
@[expose] public def Aligned (c : ℂ) (q Q : ℕ) :=
  ∀ i : ℕ, 0 < i → q*i < Q → ∀ k n : ℕ,
    49/50 * (‖(quad c)^[q*i] 0‖ + ‖(quad c)^[Q*n] 0‖) ≤
      ‖(quad c)^[q*i] 0 + (quad c)^[q*i+Q*k] 0‖

public theorem HasLevel.aligned {c : ℝ} {Q q : ℕ} (h : HasLevel (c:ℂ) Q)
    (u : UnboundedLevels (c:ℂ)) (p : 0 < q) : Aligned (c:ℂ) q Q := by
  intro i a b k n
  have t := Doubling.strict_visits u h (dvd_mul_right Q n) (show ¬Q ∣ q*i + Q*k by
    rw [Nat.dvd_add_left (dvd_mul_right Q k)]
    exact fun d ↦ b.not_ge (Nat.le_of_dvd (Nat.mul_pos p a) d))
  obtain ⟨_,_,g⟩ := h
  rw [g.same_direction u (Nat.mul_pos p a) b]
  unfold Doubling.distance at t
  linarith [norm_nonneg ((quad (c:ℂ))^[q*i] 0),norm_nonneg ((quad (c:ℂ))^[Q*n] 0)]

end
end MandelbrotArea.Periods.Renorm
