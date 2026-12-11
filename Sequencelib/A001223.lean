/-
Copyright (c) 2025 Walter Moreira, Joe Stubbs. All rights reserved.
Released under CC BY-SA 4.0 license as described in the file LICENSE.
Authors: Krishiv Das
-/

import Sequencelib.primes

/-! A001223: Gaps between consecutive primes -/

/-!

This file formalizes OEIS A001223, the differences between consecutive prime numbers.
The first terms are `1, 2, 2, 4, 2, 4, ...`.

-/

namespace Sequence

/-- OEIS A001223 definition: the difference between the next prime and the current prime,
starting at index 1. -/
@[OEIS := A001223, offset := 1]
noncomputable def primeGap (n : ℕ) : ℕ :=
  Primes (n + 1) - Primes n

/-- Every value in the existing prime-number sequence is prime. -/
theorem primes_isPrime (n : ℕ) : Nat.Prime (Primes n) := by
  unfold Primes
  exact Nat.prime_nth_prime (n - 1)

/-- The prime enumeration increases strictly on indices starting at 1. -/
theorem primes_strictMono_of_one_le (m n : ℕ)
    (hm : 1 ≤ m) (hmn : m < n) :
    Primes m < Primes n := by
  unfold Primes
  exact Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)

/-! Initial values -/
theorem primeGap_one : primeGap 1 = 1 := by
  simp [primeGap, Primes_one, Primes_two]

theorem primeGap_two : primeGap 2 = 2 := by
  simp [primeGap, Primes_two, Primes_three]

theorem primeGap_three : primeGap 3 = 2 := by
  simp [primeGap, Primes_three, Primes_four]

theorem primeGap_four : primeGap 4 = 4 := by
  simp [primeGap, Primes_four, Primes_five]

/-- Every prime gap in A001223 is positive. -/
theorem primeGap_pos (n : ℕ) (hn : 1 ≤ n) :
    0 < primeGap n := by
  have h : Primes n < Primes (n + 1) :=
    primes_strictMono_of_one_le n (n + 1) hn (by omega)
  unfold primeGap
  omega

/-- Every prime after the first prime (2) is odd. -/
theorem primes_odd_of_gt_one (n : ℕ) (hn : 1 < n) :
    Odd (Primes n) := by
  have h : Primes 1 < Primes n :=
    primes_strictMono_of_one_le 1 n (by omega) hn
  rw [Primes_one] at h
  exact (primes_isPrime n).odd_of_ne_two (by omega)

/-- All gaps after the first are even. -/
theorem primeGap_even_of_ge_two (n : ℕ) (hn : 2 ≤ n) :
    Even (primeGap n) := by
  change Even (Primes (n + 1) - Primes n)
  exact Nat.Odd.sub_odd
    (primes_odd_of_gt_one (n + 1) (by omega))
    (primes_odd_of_gt_one n (by omega))

/-- All gaps after the first are at least 2. -/
theorem primeGap_ge_two (n : ℕ) (hn : 2 ≤ n) :
    2 ≤ primeGap n := by
  have hpos := primeGap_pos n (by omega)
  obtain ⟨k, hk⟩ := primeGap_even_of_ge_two n hn
  omega

/-- Only the first gap equals 1. -/
theorem primeGap_eq_one_iff_one (n : ℕ) (hn : 1 ≤ n) :
    primeGap n = 1 ↔ n = 1 := by
  constructor
  · intro h
    by_contra hne
    have htwo : 2 ≤ n := by omega
    have hgap := primeGap_ge_two n htwo
    omega
  · intro h
    subst n
    exact primeGap_one

/-- Adding a gap to its starting prime produces the next prime. -/
theorem primeGap_add_Primes (n : ℕ) (hn : 1 ≤ n) :
    primeGap n + Primes n = Primes (n + 1) := by
  have h : Primes n < Primes (n + 1) :=
    primes_strictMono_of_one_le n (n + 1) hn (by omega)
  unfold primeGap
  omega

/-- The first n prime gaps sum to the (n + 1)-st prime minus 2. -/
theorem sum_primeGaps (n : ℕ) :
    (∑ k ∈ Finset.range n, primeGap (k + 1)) =
      Primes (n + 1) - 2 := by
  induction n with
  | zero =>
      simp [Primes_one]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hbridge := primeGap_add_Primes (n + 1) (by omega)
      have htwo : 2 ≤ Primes (n + 1) :=
        (primes_isPrime (n + 1)).two_le
      omega

end Sequence
