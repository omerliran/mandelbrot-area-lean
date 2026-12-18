module

public import MandelbrotArea.DiskJetCritical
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
# The integer sign test controls the full complex disk of a tail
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

open Renorm.RealBounds Segment.Radical
variable {s t D₀ : ℝ} {σ : ℕ → ℝ}

public lemma radical_weight (e : Signs σ) (b : valid σ n t) :
    mulAt t (Segment.Radical.pull σ n t) n ^ 2 = ↑(Segment.Radical.weight σ n t) := by
  induction n with
  | zero =>
    change (1:ℂ)^2 = _
    simp [Segment.Radical.weight]
  | succ n ih =>
    have g := pull_eq e (b n (by omega))
    have a : quad (t:ℂ) ↑(Segment.Radical.pull σ (n+1) t) =
        ↑(Segment.Radical.pull σ n t) := by
      rw [quad,← Complex.ofReal_pow,← Complex.ofReal_add,← g]
    have l := ih (fun j m ↦ b j (by omega))
    rw [NeutralCycle.weight_add]
    change (mulAt (t:ℂ) (quad t ↑(Segment.Radical.pull σ (n+1) t)) n *
      (2 * ↑(Segment.Radical.pull σ (n+1) t) * 1))^2 = _
    rw [a,mul_pow,l,Segment.Radical.weight_succ,Segment.Radical.phase,g,add_sub_cancel_right]
    push_cast
    ring

public lemma approach (p : 0 < R) :
    ∃ᶠ x in 𝓝[≠] (t:ℂ), ∃ s : ℝ, s < t ∧ (s:ℂ) ∈ ball (t:ℂ) R ∧ x = ↑s := by
  have a : Tendsto Complex.ofReal (𝓝[<] t) (𝓝 (t:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.continuousWithinAt
  have b : Tendsto Complex.ofReal (𝓝[<] t) (𝓝[≠] (t:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨a,?_⟩
    filter_upwards [self_mem_nhdsWithin] with u l
    exact fun h ↦ (show u < t from l).ne (Complex.ofReal_injective h)
  apply b.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,a (ball_mem_nhds _ p)] with s l h
  exact ⟨s,l,h,rfl⟩

public theorem radical_reach (h : Row t q) (l : 0 < i) (b : i < q)
    (d : t < D₀) (u : D₀ ≤ 0)
    (v : ∀ x < D₀, valid (word h.record.root q) i x)
    (e : OneSign (letters h.record.root q) i) :
    D₀-t ≤ reach t (Segment.mark q i t) i := by
  have y := e.real
  rw [signs_letters] at y
  obtain ⟨G,g,k⟩ := disk_reciprocal v u y
  have a := radical_steps (word_signs _ _) (v t d)
  rw [match_pull h b] at a
  apply protected_reach h.infinite.infinite a l
    (g.mono (fun _ z ↦ disk_to_left z)) (by norm_num : (4:ℂ)^i ≠ 0)
  intro r f p _ w m
  apply (approach p).mono
  rintro _ ⟨s,j,b',rfl⟩
  rw [real_value h w b m b' (j.trans h.record.leg.lt).le,
    radical_weight (word_signs _ _) (v _ (j.trans d))]
  exact k _ (j.trans d)

end Landing

end
end MandelbrotArea.Periods.Ramified
