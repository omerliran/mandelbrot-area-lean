module

public import MandelbrotArea.MarkedJoinBasic
import MandelbrotArea.MarkedJoinSkipsBasic
import MandelbrotArea.PrimaryLiftSame
import Mathlib.Topology.Path

/-!
# Splicing two marked homotopies

The common endpoint stays fixed and unmarked throughout both homotopies.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {M : Set ℂ} {γ η ρ τ : C(I,ℂ)}

private lemma splice_congr {q : γ 1 = η 0} {e : ρ 1 = τ 0} (a : γ = ρ) (b : η = τ) :
    splice γ η q = splice ρ τ e := by
  subst ρ τ
  rfl

public theorem Same.splice (v : Same M γ ρ) (w : Same M η τ)
    (q : γ 1 = η 0) (e : ρ 1 = τ 0) (k : γ 1 ∉ M) :
    Same M (Windows.splice γ η q) (Windows.splice ρ τ e) := by
  obtain ⟨A,ha⟩ := v
  obtain ⟨B,hb⟩ := w
  have p (s : I) : A s 1 = B s 0 := (ha s).2.1.trans (q.trans (hb s).1.symm)
  let U (s : I) : Path (A s 0) (A s 1) := ⟨A s,rfl,rfl⟩
  let V (s : I) : Path (A s 1) (B s 1) := ⟨B s,(p s).symm,rfl⟩
  let F (z : I × I) := Windows.splice (A z.1) (B z.1) (p z.1) z.2
  have c : Continuous F := Path.trans_continuous_family U
    (continuous_eval.comp ((A.continuous.comp continuous_fst).prodMk continuous_snd)) V
    (continuous_eval.comp ((B.continuous.comp continuous_fst).prodMk continuous_snd))
  refine same_square F c ?_ ?_ ?_ ?_ ?_
  · exact fun t ↦ DFunLike.congr_fun (splice_congr (q := p 0) (e := q) A.source B.source) t
  · exact fun t ↦ DFunLike.congr_fun (splice_congr (q := p 1) (e := e) A.target B.target) t
  · exact fun s ↦ (splice_zero (p s)).trans ((ha s).1.trans (splice_zero q).symm)
  · exact fun s ↦ (splice_one (p s)).trans ((hb s).2.1.trans (splice_one q).symm)
  · intro z
    have h : A z.1 1 ∉ M := by rwa [(ha z.1).2.1]
    exact splice_avoids (ha z.1).2.2 (hb z.1).2.2 (p z.1) h z.2

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
