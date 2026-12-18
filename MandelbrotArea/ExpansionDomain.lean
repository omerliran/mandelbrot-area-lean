module

public import MandelbrotArea.EscapeExpansion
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Inverse contraction away from the postcritical set

The divergence of all preimage multipliers propagates through any
connected region avoiding the closed postcritical set. The conclusion
is locally uniform in the target.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Expansion
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}

public structure Region (c : ℂ) (P : Set ℂ) : Prop where
  closed : IsClosed P
  connected : IsPreconnected Pᶜ
  orbit : ∀ i, critical i c ∈ P
  exterior : (5:ℂ) ∉ P

public lemma carry (p : 0 < R) (m : misses c y R) (a : Large c y)
    (b : 0 < B) : ∀ᶠ n in atTop, ∀ x, dist ((quad c)^[n] x) y < R/4 → B < ‖mulAt c x n‖ := by
  filter_upwards [a (16*B) (by positivity)] with n hn x hx
  have o : misses c ((quad c)^[n] x) (R/2) := by
    intro i t
    exact m _ (mem_ball.mpr ((dist_triangle _ _ _).trans_lt (by linarith [mem_ball.mp t])))
  obtain ⟨u,e,h⟩ := compare (half_pos p) o
    (show dist y ((quad c)^[n] x) ≤ (R/2)/2 by rw [dist_comm]; linarith) (x:=x) rfl
  exact lt_of_mul_lt_mul_left ((hn _ e).trans_le h) (by norm_num)

public lemma transport (p : 0 < R) (m : misses c y R) (l : dist z y < R/4) :
    Large c y ↔ Large c z := by
  constructor
  · intro a B b
    filter_upwards [carry p m a b] with n hn x hx using hn _ (by rwa [hx])
  · intro a B b
    filter_upwards [a (16*B) (by positivity)] with n hn x hx
    obtain ⟨u,e,h⟩ := compare p m (show dist z y ≤ R/2 by linarith) hx
    exact lt_of_mul_lt_mul_left ((hn _ e).trans_le h) (by norm_num)

namespace Region
variable (s : Region c P)
include s

public lemma empty (hz : z ∉ P) : ∃ R, 0 < R ∧ misses c z R := by
  obtain ⟨R,p,b⟩ := Metric.isOpen_iff.mp s.closed.isOpen_compl z hz
  exact ⟨R,p,fun i t ↦ b t (s.orbit i)⟩

public theorem large (h : c ∈ M) (hz : z ∉ P) : Large c z := by
  have v (x : ℂ) (hx : x ∈ Pᶜ) :
      ∀ᶠ y in 𝓝[Pᶜ] x, (Large c x → Large c y) ∧ (Large c y → Large c x) := by
    obtain ⟨r,p,b⟩ := s.empty hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x
      (show 0 < r/4 by positivity))] with y hy using
      ⟨(transport p b (mem_ball.mp hy)).mp,(transport p b (mem_ball.mp hy)).mpr⟩
  exact s.connected.induction₂' (fun x y ↦ Large c x → Large c y) v
    (fun _ _ _ _ _ _ a b ↦ b ∘ a) s.exterior hz (five h)

public theorem uniform (h : c ∈ M) (hz : z ∉ P) (b : 0 < B) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ x, dist ((quad c)^[n] x) z < r → B < ‖mulAt c x n‖ := by
  obtain ⟨r,p,m⟩ := s.empty hz
  exact ⟨r/4,by positivity,carry p m (s.large h hz) b⟩

end Region

@[expose] public def post (c : ℂ) := range (fun i ↦ critical i c)

public lemma finite_region (f : ReturnJet.finiteCritical c) : Region c (post c) := by
  have s : (post c).Finite := f.subset (by
    rintro _ ⟨i,rfl⟩
    exact ⟨i+1,zero_start _ _⟩)
  have d : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  refine ⟨s.isClosed,(s.countable.isConnected_compl_of_one_lt_rank d).2,
    fun i ↦ ⟨i,rfl⟩,?_⟩
  rintro ⟨i,e⟩
  have u := critical_bound f.mem i
  change critical i c = 5 at e
  rw [e] at u
  norm_num at u

end
end MandelbrotArea.Periods.Renorm.Expansion
