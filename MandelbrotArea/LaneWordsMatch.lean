module

public import MandelbrotArea.LaneWordsBasic

/-!
# Comparing two words with the same sequence of representatives
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {U : Set ℂ} {w w' : List C(I,ℂ)}

public theorem MatchWord.compare (u : MatchWord U w w') {w'' : List C(I,ℂ)}
    (v : MatchWord U w'' w') : MatchWord U w w'' := by
  unfold MatchWord at u v ⊢
  induction u generalizing w'' with
  | nil =>
    cases v
    exact .nil
  | cons h _ ih =>
    cases v with
    | cons k l => exact .cons (h.trans k.symm) (ih l)

public theorem MatchWord.terminal (u : MatchWord U w w') :
    w.map (fun τ => τ 1) = w'.map (fun τ => τ 1) := by
  unfold MatchWord at u
  induction u with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, h.one, ih]

public theorem MatchWord.initial (u : MatchWord U w w') :
    w.map (fun τ => τ 0) = w'.map (fun τ => τ 0) := by
  unfold MatchWord at u
  induction u with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, h.zero, ih]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
