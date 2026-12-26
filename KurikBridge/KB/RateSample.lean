module

public import KB.RateTests
public import KB.RateLimitObserver
public import KB.PhaseAddressSelection
public import KB.PhaseInverseScale

/-!
# The observer data in the failure of the record estimate

The originating times remain unconstrained, including the possibility
that they stay bounded. The depth of each mass test tends to infinity.
-/

@[expose] public section
noncomputable section
open Set Metric Function Filter MeasureTheory
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c)

structure Sample where
  d : ℕ → ℕ
  growth : StrictMono d
  test : ∀ i : ℕ, P.Test (d i)
  A : Set ℂ
  q : ℂ → ℂ
  lim : ObserverLimit (fun i => marks c (P.p (test i).n))
    (fun i => (test i).z) (fun i => (test i).Q) (fun i => (test i).D) A q

theorem sample_of_no_records (hf : ¬ P.HasRecords) : Nonempty P.Sample := by
  obtain ⟨t⟩ := P.tests_of_no_records hf
  obtain ⟨φ, A, q, hs, hl⟩ := P.observer_limit
    (N := fun i => (t i).n) (T := fun i => P.p ((t i).n + i) - P.p (t i).n)
    (L := fun i => (t i).L) (z := fun i => (t i).z) (δ := fun i => (1/2:ℝ)^i)
    (Q := fun i => (t i).Q) (D := fun i => (t i).D)
    (fun i => (t i).witness) (fun i => (t i).integrable)
    (fun i => (t i).defect) (fun i => (t i).obs)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  exact ⟨⟨φ, hs, fun i => t (φ i), A, q, hl⟩⟩

end MandelbrotArea.Kurik.Rate.Phases
