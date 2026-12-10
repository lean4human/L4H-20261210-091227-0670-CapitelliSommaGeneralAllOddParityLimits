import Mathlib

open Filter Topology
open scoped BigOperators

def CapitelliSommaGeneralParity.legalMoves (S : Finset ℕ) (n : ℕ) : Finset ℕ :=
  S.filter fun s => 0 < s ∧ s ≤ n

noncomputable def CapitelliSommaGeneralParity.winProb (S : Finset ℕ) (n : ℕ) : ℝ :=
  if h : (legalMoves S n).Nonempty then
    1 - (∑ s ∈ (legalMoves S n).attach, winProb S (n - s.1)) / (legalMoves S n).card
  else 0
termination_by n
decreasing_by
  have hs := (Finset.mem_filter.mp s.2).2
  omega

noncomputable def CapitelliSommaGeneralParity.b (S : Finset ℕ) (n : ℕ) : ℝ :=
  (-1)^n * (1 - 2 * winProb S n)

noncomputable def CapitelliSommaGeneralParity.signedPrefixMean (S : Finset ℕ) : ℝ :=
  (∑ s ∈ S, ∑ r ∈ Finset.range s, b S r) / (∑ s ∈ S, (s : ℝ))

def CapitelliSommaGeneralParity.signedWinProbRat (S : Finset ℕ) (n : ℕ) : ℚ :=
  if (legalMoves S n).Nonempty then
    (∑ s ∈ (legalMoves S n).attach, signedWinProbRat S (n - s.1)) / (legalMoves S n).card
  else (-1 : ℚ) ^ n
termination_by n
decreasing_by
  have hs := (Finset.mem_filter.mp s.2).2
  omega

def CapitelliSommaGeneralParity.signedPrefixMeanRat (S : Finset ℕ) : ℚ :=
  (∑ s ∈ S, ∑ r ∈ Finset.range s, signedWinProbRat S r) / (∑ s ∈ S, (s : ℚ))

open CapitelliSommaGeneralParity (winProb signedPrefixMean signedPrefixMeanRat)

def wishpool_target_prop : Prop :=
  ∀ S : Finset ℕ, (∀ s ∈ S, Odd s) → S.gcd id = 1 →
    (Tendsto (fun n : ℕ => winProb S (2 * n)) atTop (𝓝 ((1 - signedPrefixMean S) / 2)) ∧
      Tendsto (fun n : ℕ => winProb S (2 * n + 1)) atTop (𝓝 ((1 + signedPrefixMean S) / 2))) ∧
      (signedPrefixMeanRat S : ℝ) = signedPrefixMean S
