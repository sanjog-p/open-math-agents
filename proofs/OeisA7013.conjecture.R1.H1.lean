import OMAReductions.R_OeisA7013_conjecture_R1
import Mathlib.NumberTheory.LucasLehmer

theorem OMA.solution : OMA.R_OeisA7013_conjecture_R1.H1 := by
  intro n hn
  interval_cases n
  · exact Nat.prime_two
  · exact Nat.prime_three
  · norm_num [OeisA7013.a]
  · norm_num [OeisA7013.a]
  · show (mersenne 127).Prime
    exact lucas_lehmer_sufficiency 127 (by norm_num) (by norm_num)
