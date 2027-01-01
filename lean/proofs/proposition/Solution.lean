import Target
import Mathlib.RingTheory.PowerSeries.Basic

private lemma geom_coeff (s : ℤ) (e t : ℕ) :
    PowerSeries.coeff t (tripodGeometric s e) = if e ∣ t then s ^ (t / e) else 0 := by
  simp [tripodGeometric]

private lemma rescale_geom_even (s : ℤ) {e : ℕ} (he : Even e) :
    PowerSeries.rescale (-1 : ℤ) (tripodGeometric s e) = tripodGeometric s e := by
  ext t
  rw [PowerSeries.coeff_rescale, geom_coeff]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    have ht : Even t := by rw [hk]; exact he.mul_right k
    rw [ht.neg_one_pow, one_mul]
  · simp

private lemma rescale_geom_odd {e : ℕ} (he : Odd e) :
    PowerSeries.rescale (-1 : ℤ) (tripodGeometric 1 e) = tripodGeometric (-1) e := by
  ext t
  rw [PowerSeries.coeff_rescale, geom_coeff, geom_coeff]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    have hdiv : t / e = k := by rw [hk, Nat.mul_div_cancel_left k he.pos]
    rw [one_pow, mul_one, hdiv]
    rcases Nat.even_or_odd k with hk' | hk'
    · rw [hk'.neg_one_pow]
      have ht : Even t := by rw [hk]; exact hk'.mul_left e
      rw [ht.neg_one_pow]
    · rw [hk'.neg_one_pow]
      have ht : Odd t := by rw [hk]; exact he.mul hk'
      rw [ht.neg_one_pow]
  · simp

private lemma rescale_X_pow_even (k : ℕ) :
    PowerSeries.rescale (-1 : ℤ) ((PowerSeries.X : PowerSeries ℤ) ^ (2 * k)) =
      (PowerSeries.X : PowerSeries ℤ) ^ (2 * k) := by
  rw [map_pow, PowerSeries.rescale_X, mul_pow, ← map_pow]
  have : ((-1 : ℤ) ^ (2 * k)) = 1 := (even_two_mul k).neg_one_pow
  rw [this, map_one, one_mul]

theorem wishpool_solution : wishpool_target_prop := by
  intro a b ha hb n
  unfold tripodCoeff tripodTrunc
  have key : PowerSeries.rescale (-1 : ℤ)
      (∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 2 * k) *
        (∏ j ∈ Finset.range m, tripodGeometric a (2 * (j + 1))) *
        (∏ j ∈ Finset.range k, tripodGeometric b (2 * (j + 1))) *
        (∏ j ∈ Finset.range (n + 1), tripodGeometric 1 (2 * (m + k + j) + 1))) =
      (∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 2 * k) *
        (∏ j ∈ Finset.range m, tripodGeometric a (2 * (j + 1))) *
        (∏ j ∈ Finset.range k, tripodGeometric b (2 * (j + 1))) *
        (∏ j ∈ Finset.range (n + 1), tripodGeometric (-1) (2 * (m + k + j) + 1))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_mul, map_mul]
    have hx : 2 * m + 2 * k = 2 * (m + k) := by ring
    rw [hx, rescale_X_pow_even]
    have hL : PowerSeries.rescale (-1 : ℤ) (∏ j ∈ Finset.range m, tripodGeometric a (2 * (j + 1))) =
        ∏ j ∈ Finset.range m, tripodGeometric a (2 * (j + 1)) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ => rescale_geom_even a ⟨j + 1, by ring⟩
    have hR : PowerSeries.rescale (-1 : ℤ) (∏ j ∈ Finset.range k, tripodGeometric b (2 * (j + 1))) =
        ∏ j ∈ Finset.range k, tripodGeometric b (2 * (j + 1)) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ => rescale_geom_even b ⟨j + 1, by ring⟩
    have hT : PowerSeries.rescale (-1 : ℤ)
        (∏ j ∈ Finset.range (n + 1), tripodGeometric 1 (2 * (m + k + j) + 1)) =
        ∏ j ∈ Finset.range (n + 1), tripodGeometric (-1) (2 * (m + k + j) + 1) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ => rescale_geom_odd ⟨m + k + j, by ring⟩
    rw [hL, hR, hT]
  have hc := congrArg (PowerSeries.coeff n) key
  rw [PowerSeries.coeff_rescale] at hc
  linarith [hc]
