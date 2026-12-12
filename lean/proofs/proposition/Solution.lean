-- trureturing-ref: be8eb694f6dca314c6079d297ed6aa45725b698a
import Target
import D5.S3.Combinatorics.Games.CapitelliSommaParityLimits

open Filter Topology
open scoped BigOperators
open D5.S3.Combinatorics.Games

namespace CapitelliSommaGeneralParity

-- Compare the recurrences on strictly smaller piles.
private theorem winProb_eq_upstream (S : Finset ℕ) (n : ℕ) :
    winProb S n = CapitelliSommaAllOddNonconvergence.winProb S n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hsum :
        (∑ s ∈ (legalMoves S n).attach, winProb S (n - s.1)) =
          ∑ s ∈ (legalMoves S n).attach,
            CapitelliSommaAllOddNonconvergence.winProb S (n - s.1) := by
      apply Finset.sum_congr rfl
      intro s _
      have hs := (Finset.mem_filter.mp s.2).2
      exact ih _ (by omega)
    rw [winProb, CapitelliSommaAllOddNonconvergence.winProb, hsum] <;> rfl

private theorem b_eq_upstream (S : Finset ℕ) (n : ℕ) :
    b S n = CapitelliSommaAllOddNonconvergence.b S n := by
  simp only [b, CapitelliSommaAllOddNonconvergence.b, winProb_eq_upstream]

private theorem signedPrefixMean_eq_upstream (S : Finset ℕ) :
    signedPrefixMean S = CapitelliSommaParityLimits.signedPrefixMean S := by
  simp only [signedPrefixMean, CapitelliSommaParityLimits.signedPrefixMean, b_eq_upstream]

private theorem signedValue_eq_average {S : Finset ℕ} (hOdd : ∀ s ∈ S, Odd s) (n : ℕ) :
    b S n = if (legalMoves S n).Nonempty then
      (∑ s ∈ legalMoves S n, b S (n - s)) / (legalMoves S n).card
      else (-1 : ℝ) ^ n := by
  simp only [b_eq_upstream]
  split_ifs with hn
  · have hnUpstream : (CapitelliSommaAllOddNonconvergence.legalMoves S n).Nonempty := hn
    have hc : ((legalMoves S n).card : ℝ) ≠ 0 := by
      exact_mod_cast Finset.card_ne_zero.mpr hn
    exact (eq_div_iff hc).2 ((mul_comm _ _).trans
      (CapitelliSommaAllOddNonconvergence.b_recurrence hOdd hnUpstream))
  · have hnUpstream : ¬ (CapitelliSommaAllOddNonconvergence.legalMoves S n).Nonempty := hn
    simp [CapitelliSommaAllOddNonconvergence.b, CapitelliSommaAllOddNonconvergence.winProb_eq,
      hnUpstream]

-- The target's rational recurrence computes the signed real value at each pile.
private theorem signedWinProbRat_cast {S : Finset ℕ} (hOdd : ∀ s ∈ S, Odd s) (n : ℕ) :
    (signedWinProbRat S n : ℝ) = b S n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [signedWinProbRat, signedValue_eq_average hOdd n]
    split_ifs
    · rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_sum]
      congr 1
      calc
        (∑ s ∈ (legalMoves S n).attach, (signedWinProbRat S (n - s.1) : ℝ)) =
            ∑ s ∈ (legalMoves S n).attach, b S (n - s.1) := by
          apply Finset.sum_congr rfl
          intro s _
          have hs := (Finset.mem_filter.mp s.2).2
          exact ih _ (by omega)
        _ = ∑ s ∈ legalMoves S n, b S (n - s) :=
          Finset.sum_attach (legalMoves S n) (fun s => b S (n - s))
    · simp only [Rat.cast_pow, Rat.cast_neg, Rat.cast_one]

end CapitelliSommaGeneralParity

theorem wishpool_solution : wishpool_target_prop := by
  intro S hOdd hgcd
  have hLimits := (CapitelliSommaParityLimits.parityLimits_and_rational_prefix hOdd hgcd).1
  refine ⟨?_, ?_⟩
  · simpa only [CapitelliSommaGeneralParity.winProb_eq_upstream,
      CapitelliSommaGeneralParity.signedPrefixMean_eq_upstream] using hLimits
  · simp only [CapitelliSommaGeneralParity.signedPrefixMeanRat,
      CapitelliSommaGeneralParity.signedPrefixMean, Rat.cast_div, Rat.cast_sum,
      Rat.cast_natCast, CapitelliSommaGeneralParity.signedWinProbRat_cast hOdd]
