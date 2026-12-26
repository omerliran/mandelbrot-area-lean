module

public import KB.RateBase

/-!
# Nested phase partitions of one physical critical orbit

The constants are allowed to depend on the parameter. Only the compact
continua carry the geometry. Their postcritical subsets supply the marks.
-/

@[expose] public section
noncomputable section

open Set Function Metric
open scoped Classical

namespace MandelbrotArea.Kurik.Rate

structure Phases (c : ℂ) where
  p : ℕ → ℕ
  X : ℕ → ℕ → Set ℂ
  b : ℕ
  A : ℝ
  δ : ℝ
  h : ℕ
  start : p 0 = 1
  lt : ∀ n, p n < p (n+1)
  dvd : ∀ n, p n ∣ p (n+1)
  bdd : ∀ n, p (n+1) ≤ b * p n
  congr : ∀ n i j, i % p n = j % p n → X n i = X n j
  compact : ∀ n i, IsCompact (X n i)
  conn : ∀ n i, IsConnected (X n i)
  size : ∀ n i, 0 < diam (X n i)
  mem : ∀ n i, x c i ∈ X n i
  image : ∀ n i, MLC.f c '' X n i = X n (i+1)
  sub : ∀ n i, X (n+1) i ⊆ X n i
  pos : 0 < δ
  sep : ∀ n i j, i % p n ≠ j % p n →
    ∀ z ∈ X n i, ∀ w ∈ X n j, δ * max (diam (X n i)) (diam (X n j)) ≤ ‖z - w‖
  one : 1 ≤ A
  step : ∀ n i, diam (X n i) ≤ A * diam (X (n+1) i)
  decay : ∀ l ≥ h, ∀ n i, diam (X (n+l) i) ≤ (1/2 : ℝ) * diam (X n i)

end MandelbrotArea.Kurik.Rate
