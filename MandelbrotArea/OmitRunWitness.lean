module

public import MandelbrotArea.OmitRunBasic

/-!
# A physical sheet over the prescribed starting label
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {i : Idx} {L : ℝ → ℂ} {J : Set ℝ} {r : ℝ}
  {τ : C(I,ℂ)} {m j : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ}

public theorem CappedRun.witness (v : CappedRun S (P ∘ quad x)^[j] L J τ)
    (c : Cycles m x P) (e : S.marks = labels m x)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (w : (P ∘ quad x)^[j] (τ 0) = S.chart i 0) (p : 0 < r) (q : r < 1/2) :
    ∃ (X Y : Side S) (G : ℂ → ℂ), X.atLabel i ∧ PhysicalSheet S (P ∘ quad x)^[j] G ∧
      FullClass (P ∘ quad x)^[j] G X Y r τ := by
  obtain ⟨_,_,η,_,_,_,_,_,_,k,_,_,_,a,l,u,rfl⟩ := v
  obtain ⟨G,_,h⟩ := rim_lift_exists c e a
  obtain ⟨X,Y,_,_,_,_,f⟩ := h.capped (push_cont x P j) k l u
  have b := f r p
  obtain ⟨i',_,m,_,t⟩ := b.project h.sheet d q.le
  have label : i' = i := Layout.label_center d
    (t.ends.1.symm.trans ((project_iterate x P j k.path 0).trans w))
  exact ⟨X,Y,G,label ▸ m,h.sheet,b⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
