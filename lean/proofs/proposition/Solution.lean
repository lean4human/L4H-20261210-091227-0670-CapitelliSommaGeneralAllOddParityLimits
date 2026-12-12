-- trureturing-ref: be8eb694f6dca314c6079d297ed6aa45725b698a
import Target
import D5.S3.Combinatorics.Games.CapitelliSommaParityLimits

open scoped BigOperators
open D5.S3.Combinatorics.Games
open CapitelliSommaGeneralParity

theorem wishpool_solution : wishpool_target_prop := by
  intro S hOdd hgcd

  -- Compare the recurrences on strictly smaller piles.
  have winProb_eq_upstream (n : ℕ) :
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

  have b_eq_upstream (n : ℕ) : b S n = CapitelliSommaAllOddNonconvergence.b S n := by
    simp only [b, CapitelliSommaAllOddNonconvergence.b, winProb_eq_upstream]

  have signedPrefixMean_eq_upstream :
      signedPrefixMean S = CapitelliSommaParityLimits.signedPrefixMean S := by
    simp only [signedPrefixMean, CapitelliSommaParityLimits.signedPrefixMean, b_eq_upstream]

  refine ⟨?_, ?_⟩
  · have hLimits := (CapitelliSommaParityLimits.parityLimits_and_rational_prefix hOdd hgcd).1
    simpa only [winProb_eq_upstream, signedPrefixMean_eq_upstream] using hLimits
  · have signedValue_eq_average (n : ℕ) :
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

    -- The rational recurrence computes the signed real value at each pile.
    have signedWinProbRat_cast (n : ℕ) : (signedWinProbRat S n : ℝ) = b S n := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        rw [signedWinProbRat, signedValue_eq_average n]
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

    simp only [signedPrefixMeanRat, signedPrefixMean, Rat.cast_div, Rat.cast_sum,
      Rat.cast_natCast, signedWinProbRat_cast]
