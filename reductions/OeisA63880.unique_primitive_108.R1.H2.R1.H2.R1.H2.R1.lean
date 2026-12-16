import OMAReductions.R_OeisA63880_unique_primitive_108_R1_H2_R1_H2_R1
import Mathlib

open OeisA63880
open scoped ArithmeticFunction.sigma

-- Reduction OeisA63880.unique_primitive_108.R1.H2.R1.H2.R1.H2.R1
-- The 12103/12200 branch cannot have a single prime factor: the limiting ratio is below 127/126 < 12200/12103.

namespace OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H2_R1_H2_R1

private theorem splitUnitary {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) :
    unitaryDivisors (m * q) = unitaryDivisors m ∪ (unitaryDivisors m).image (· * q) := by
  have hq0 := hq.pos
  ext d
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, hcd⟩
    obtain ⟨t, ht⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_mul_pos_right (ht ▸ Nat.mul_pos hm hq0)
    rw [ht, Nat.mul_div_cancel_left _ hd0] at hcd
    have hqt : q ∣ d * t := ht ▸ dvd_mul_left q m
    rcases (hcd.isPrimePow_dvd_mul hq).1 hqt with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have he : m = b * t := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      have hb : 0 < b := Nat.pos_of_mul_pos_left hd0
      exact Or.inr ⟨b, ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hb] using (Nat.coprime_mul_iff_left.1 hcd).2⟩, mul_comm ..⟩
    · have he : m = d * b := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      exact Or.inl ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hd0] using (Nat.coprime_mul_iff_right.1 hcd).2⟩
  · rintro (⟨⟨⟨t, rfl⟩, -⟩, hcd⟩ | ⟨b, ⟨⟨⟨t, rfl⟩, -⟩, hcd⟩, rfl⟩)
    · have hd := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hd] at hcd
      refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right d t) q, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_assoc, Nat.mul_div_cancel_left _ hd]
      exact hcd.mul_right (Nat.coprime_mul_iff_right.1 hc).1.symm
    · have hb := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hb] at hcd
      refine ⟨⟨mul_dvd_mul (dvd_mul_right b t) dvd_rfl, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_right_comm b t q, Nat.mul_div_cancel_left _ (Nat.mul_pos hb hq0)]
      exact hcd.mul_left (Nat.coprime_mul_iff_right.1 hc).2

private theorem unitarySum {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) : usigma (m * q) = usigma m * (q + 1) := by
  have dis : Disjoint (unitaryDivisors m) ((unitaryDivisors m).image (· * q)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hd'
    have dvd : b * q ∣ m := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1
    exact hq.ne_one (hc.eq_one_of_dvd ((dvd_mul_left q b).trans dvd))
  unfold usigma
  rw [splitUnitary hm hq hc, Finset.sum_union dis,
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h),
    ← Finset.sum_mul, mul_add, mul_one, add_comm]

private lemma usigma_prod_primeFactors {d : ℕ} (hd0 : 0 < d) :
    usigma d = ∏ p ∈ d.primeFactors, (p ^ d.factorization p + 1) := by
  classical
  have key : ∀ (s : Finset ℕ) (e : ℕ → ℕ),
      (∀ p ∈ s, p.Prime) → (∀ p ∈ s, 1 ≤ e p) →
      usigma (∏ p ∈ s, p ^ e p) = ∏ p ∈ s, (p ^ e p + 1) := by
    intro s
    induction s using Finset.induction with
    | empty =>
        intro e _ _
        simp [show usigma 1 = 1 by decide]
    | insert q s hqs ih =>
        intro e hpr he
        have hqp : q.Prime := hpr q (Finset.mem_insert_self q s)
        have hsq : ∀ p ∈ s, p.Prime := fun p hp => hpr p (Finset.mem_insert_of_mem hp)
        have hse : ∀ p ∈ s, 1 ≤ e p := fun p hp => he p (Finset.mem_insert_of_mem hp)
        let m := ∏ p ∈ s, p ^ e p
        have hm0 : 0 < m := Finset.prod_pos (fun p hp => pow_pos (hsq p hp).pos _)
        have hcop : (q ^ e q).Coprime m := by
          rw [Nat.coprime_prod_right_iff]
          intro p hp
          have hne : q ≠ p := fun h => hqs (h ▸ hp)
          exact ((Nat.coprime_primes hqp (hsq p hp)).2 hne).pow _ _
        have hqpow : IsPrimePow (q ^ e q) :=
          (isPrimePow_nat_iff _).2 ⟨q, e q, hqp, he q (Finset.mem_insert_self q s), rfl⟩
        have hq0ne : q ^ e q ≠ 0 := pow_ne_zero _ hqp.ne_zero
        calc usigma (∏ p ∈ insert q s, p ^ e p)
            = usigma (m * q ^ e q) := by
                rw [Finset.prod_insert hqs, mul_comm]
          _ = usigma m * (q ^ e q + 1) := unitarySum hm0 hqpow hcop
          _ = (∏ p ∈ s, (p ^ e p + 1)) * (q ^ e q + 1) := by rw [ih e hsq hse]
          _ = ∏ p ∈ insert q s, (p ^ e p + 1) := by
                rw [Finset.prod_insert hqs, mul_comm]
  have hpr : ∀ p ∈ d.primeFactors, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  have he1 : ∀ p ∈ d.primeFactors, 1 ≤ d.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact (hpp.dvd_iff_one_le_factorization hd0.ne').mp (Nat.dvd_of_mem_primeFactors hp)
  have h := key d.primeFactors d.factorization hpr he1
  rw [← Nat.prod_primeFactors_pow_factorization hd0.ne'] at h
  exact h

lemma prod_primeFactors_of_multiplicative {f : ℕ → ℕ} (hf1 : f 1 = 1)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → f (m * n) = f m * f n)
    (s : Finset ℕ) (e : ℕ → ℕ) :
    (∀ p ∈ s, p.Prime) → (∀ p ∈ s, 1 ≤ e p) →
    f (∏ p ∈ s, p ^ e p) = ∏ p ∈ s, f (p ^ e p) := by
  induction s using Finset.induction with
  | empty =>
    intro _ _
    simp [Finset.prod_empty, hf1]
  | insert q s hqs ih =>
    intro hs he
    have hq : q.Prime := hs q (Finset.mem_insert_self q s)
    have hs' : ∀ p ∈ s, p.Prime :=
      fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have he' : ∀ p ∈ s, 1 ≤ e p :=
      fun p hp => he p (Finset.mem_insert_of_mem hp)
    have ih' := ih hs' he'
    rw [Finset.prod_insert hqs, Finset.prod_insert hqs]
    have hpos1 : 0 < q ^ e q := pow_pos hq.pos _
    have hpos2 : 0 < ∏ p ∈ s, p ^ e p :=
      Finset.prod_pos (fun p hp => pow_pos (hs' p hp).pos _)
    have hcop : Nat.Coprime (q ^ e q) (∏ p ∈ s, p ^ e p) := by
      rw [Nat.coprime_prod_right_iff]
      intro p hp
      have hne : q ≠ p := by
        intro h
        subst h
        exact hqs hp
      exact ((Nat.coprime_primes hq (hs' p hp)).2 hne).pow _ _
    calc f ((q ^ e q) * ∏ p ∈ s, p ^ e p)
        = f (q ^ e q) * f (∏ p ∈ s, p ^ e p) := hmul _ _ hpos1 hpos2 hcop
      _ = f (q ^ e q) * ∏ p ∈ s, f (p ^ e p) := by rw [ih']

lemma sigma_prod_primeFactors {d : ℕ} (hd0 : 0 < d) :
    σ 1 d = ∏ p ∈ d.primeFactors, σ 1 (p ^ d.factorization p) := by
  have h1 : ArithmeticFunction.sigma 1 1 = 1 := by
    simp [ArithmeticFunction.sigma_apply]
  have hmul : ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n →
      ArithmeticFunction.sigma 1 (m * n) =
      ArithmeticFunction.sigma 1 m * ArithmeticFunction.sigma 1 n := by
    intro m n hm hn hc
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc
  have hpr : ∀ p ∈ d.primeFactors, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  have he1 : ∀ p ∈ d.primeFactors, 1 ≤ d.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact (hpp.dvd_iff_one_le_factorization hd0.ne').mp
      (Nat.dvd_of_mem_primeFactors hp)
  have h := prod_primeFactors_of_multiplicative (f := ArithmeticFunction.sigma 1)
    h1 hmul d.primeFactors d.factorization hpr he1
  have hdecomp := Nat.prod_primeFactors_pow_factorization hd0.ne'
  rwa [← hdecomp] at h

lemma geom_pred_mul_sum {p e : ℕ} (hp1 : 1 ≤ p) :
    (p - 1) * (∑ i ∈ Finset.range (e + 1), p ^ i) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
      have h1 : (p - 1) * (∑ i ∈ Finset.range (0 + 1), p ^ i) + 1 = p := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero]
        omega
      rw [h1]
      show p = p ^ 1
      exact (pow_one p).symm
  | succ e ih =>
      have e2 : (p - 1) * p ^ (e + 1) + p ^ (e + 1) = p * p ^ (e + 1) := by
        rw [Nat.sub_mul, one_mul]
        exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))
      have h2 : p ^ (e + 1 + 1) = p * p ^ (e + 1) := pow_succ' p (e + 1)
      rw [Finset.sum_range_succ, h2]
      linear_combination ih + e2

lemma sigma_prime_pow_mul_pred {r e : ℕ} (hp : r.Prime) (he : 1 ≤ e) :
    (r - 1) * σ 1 (r ^ e) + 1 = r ^ (e + 1) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  exact geom_pred_mul_sum (by have := hp.two_le; omega)

lemma sigma_lt_limit {r e : ℕ} (hp : r.Prime) (he : 1 ≤ e) :
    (σ 1 (r ^ e) : ℚ) / ((r : ℚ) ^ e + 1) < (r : ℚ) / ((r : ℚ) - 1) := by
  have hr2 : 2 ≤ r := hp.two_le
  have hgeom := sigma_prime_pow_mul_pred (r := r) hp he
  have hlt : (r - 1) * σ 1 (r ^ e) < r * (r ^ e + 1) := by
    have h1 : r * (r ^ e + 1) = r * r ^ e + r := by ring
    have h2 : r * r ^ e = r ^ (e + 1) := by rw [pow_succ']
    omega
  have hden1 : (0 : ℚ) < (r : ℚ) ^ e + 1 := by positivity
  have hden2 : (0 : ℚ) < (r : ℚ) - 1 := by
    have : (2 : ℚ) ≤ r := by exact_mod_cast hr2
    linarith
  rw [div_lt_div_iff₀ hden1 hden2]
  have hcast : (((r - 1) * σ 1 (r ^ e) : ℕ) : ℚ) <
      ((r * (r ^ e + 1) : ℕ) : ℚ) := by exact_mod_cast hlt
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r)] at hcast
  push_cast at hcast ⊢
  nlinarith

lemma usigma_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    usigma (p ^ e) = p ^ e + 1 := by
  have h := unitarySum (m := 1) (q := p ^ e) (by decide)
    ((isPrimePow_nat_iff _).2 ⟨p, e, hp, he, rfl⟩) (Nat.coprime_one_right _)
  have one : usigma 1 = 1 := by decide
  simpa [one] using h

lemma usigma_two_powers {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    usigma (p ^ a * q ^ b) = (p ^ a + 1) * (q ^ b + 1) := by
  have hqpow : IsPrimePow (q ^ b) := (isPrimePow_nat_iff _).2 ⟨q, b, hq, hb, rfl⟩
  have hcop : (q ^ b).Coprime (p ^ a) :=
    ((Nat.coprime_primes hq hp).2 hpq.symm).pow b a
  rw [unitarySum (pow_pos hp.pos a) hqpow hcop, usigma_prime_pow hp ha]

lemma ratio5_ge_three {e : ℕ} (he : 3 ≤ e) :
    26 * (5 ^ e + 1) ≤ 21 * σ 1 (5 ^ e) := by
  induction e, he using Nat.le_induction with
  | base =>
      rw [ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
      norm_num [Finset.sum_range_succ]
  | succ e he ih =>
      have hS : σ 1 (5 ^ (e + 1)) = σ 1 (5 ^ e) + 5 ^ (e + 1) := by
        rw [ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
          ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
          Finset.sum_range_succ]
      rw [hS]
      have h1 : 21 * (σ 1 (5 ^ e) + 5 ^ (e + 1)) =
          21 * σ 1 (5 ^ e) + 21 * 5 ^ (e + 1) := by ring
      have h2 : 5 ^ (e + 1) = 5 ^ e * 5 := pow_succ 5 e
      have h3 : 5 ^ e = 5 ^ e := rfl
      omega

lemma ratio7_ge_three {e : ℕ} (he : 3 ≤ e) :
    50 * (7 ^ e + 1) ≤ 43 * σ 1 (7 ^ e) := by
  induction e, he using Nat.le_induction with
  | base =>
      rw [ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
      norm_num [Finset.sum_range_succ]
  | succ e he ih =>
      have hS : σ 1 (7 ^ (e + 1)) = σ 1 (7 ^ e) + 7 ^ (e + 1) := by
        rw [ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
          ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
          Finset.sum_range_succ]
      rw [hS]
      have h2 : 7 ^ (e + 1) = 7 ^ e * 7 := pow_succ 7 e
      omega

lemma card_two_false_ordered {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hp5 : 5 ≤ p) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (heq : 7 * σ 1 (p ^ a) * σ 1 (q ^ b) =
      10 * (p ^ a + 1) * (q ^ b + 1)) : False := by
  have hp2 : 2 ≤ p := by omega
  have hq2 : 2 ≤ q := by omega
  have hpa : 1 ≤ a := by omega
  have hqb : 1 ≤ b := by omega
  have hdenp : (0 : ℚ) < (p : ℚ) ^ a + 1 := by positivity
  have hdenq : (0 : ℚ) < (q : ℚ) ^ b + 1 := by positivity
  let Rp : ℚ := (σ 1 (p ^ a) : ℚ) / ((p : ℚ) ^ a + 1)
  let Rq : ℚ := (σ 1 (q ^ b) : ℚ) / ((q : ℚ) ^ b + 1)
  have hprod : Rp * Rq = 10 / 7 := by
    have hcast : (7 * σ 1 (p ^ a) * σ 1 (q ^ b) : ℚ) =
        (10 * (p ^ a + 1) * (q ^ b + 1) : ℚ) := by exact_mod_cast heq
    push_cast at hcast
    dsimp [Rp, Rq]
    field_simp [ne_of_gt hdenp, ne_of_gt hdenq]
    linear_combination hcast
  have hup_p : Rp < (p : ℚ) / ((p : ℚ) - 1) := by
    simpa [Rp] using sigma_lt_limit (r := p) (e := a) hp hpa
  have hup_q : Rq < (q : ℚ) / ((q : ℚ) - 1) := by
    simpa [Rq] using sigma_lt_limit (r := q) (e := b) hq hqb
  have hRppos : 0 < Rp := by
    dsimp [Rp]
    apply div_pos _ hdenp
    exact_mod_cast ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero a hp.ne_zero)
  have hRqpos : 0 < Rq := by
    dsimp [Rq]
    apply div_pos _ hdenq
    exact_mod_cast ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero b hq.ne_zero)
  have hppos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (5 : ℚ) ≤ p := by exact_mod_cast hp5
    linarith
  have hqpos : (0 : ℚ) < (q : ℚ) - 1 := by
    have : (5 : ℚ) ≤ q := by exact_mod_cast hp5.trans hpq.le
    linarith
  by_cases hq11 : 11 ≤ q
  · have hpp : (p : ℚ) / ((p : ℚ) - 1) ≤ 5 / 4 := by
      rw [div_le_div_iff₀ hppos (by norm_num)]
      have hp5q : (5 : ℚ) ≤ p := by exact_mod_cast hp5
      nlinarith
    have hqq : (q : ℚ) / ((q : ℚ) - 1) ≤ 11 / 10 := by
      rw [div_le_div_iff₀ hqpos (by norm_num)]
      have : (11 : ℚ) ≤ q := by exact_mod_cast hq11
      nlinarith
    have hlt : Rp * Rq < 5 / 4 * (11 / 10) := by
      have h1 : Rp * Rq < ((p : ℚ) / ((p : ℚ) - 1)) * Rq :=
        mul_lt_mul_of_pos_right hup_p hRqpos
      have h2 : ((p : ℚ) / ((p : ℚ) - 1)) * Rq <
          ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) :=
        mul_lt_mul_of_pos_left hup_q (div_pos (by positivity) hppos)
      have h3 : ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) ≤
          (5 / 4) * (11 / 10) :=
        mul_le_mul hpp hqq (by positivity) (by norm_num)
      exact lt_of_lt_of_le (lt_trans h1 h2) h3
    nlinarith
  · have hq7 : q = 7 := by
      have hqge7 : 7 ≤ q := by
        have hqne6 : q ≠ 6 := by rintro rfl; norm_num at hq
        omega
      have hqle10 : q ≤ 10 := by omega
      interval_cases q <;> first | rfl | norm_num at hq
    have hp5eq : p = 5 := by
      subst q
      have hpge5 := hp5
      interval_cases p <;> first | rfl | norm_num at hp
    subst q; subst p
    have hsigma2 : σ 1 (5 ^ 2) = 31 := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
      norm_num [Finset.sum_range_succ]
    have hsigma5_2 : σ 1 ((5 : ℕ) ^ 2) = 31 := hsigma2
    have hsigma7_2 : σ 1 ((7 : ℕ) ^ 2) = 57 := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
      norm_num [Finset.sum_range_succ]
    by_cases hA2 : a = 2
    · subst a
      have hRpval : Rp = 31 / 26 := by
        change (↑(σ 1 ((5 : ℕ) ^ 2)) : ℚ) / ((5 : ℚ) ^ 2 + 1) = 31 / 26
        rw [hsigma5_2]; norm_num
      have hRqlt : Rq < 7 / 6 := by
        have h := sigma_lt_limit (r := 7) (e := b) (by decide : Nat.Prime 7) hqb
        norm_num at h ⊢
        simpa [Rq] using h
      have hbound : Rp * Rq < (31 / 26) * (7 / 6) := by
        rw [hRpval]
        exact mul_lt_mul_of_pos_left hRqlt (by norm_num)
      nlinarith
    · by_cases hb2 : b = 2
      · subst b
        have hRqval : Rq = 57 / 50 := by
          change (↑(σ 1 ((7 : ℕ) ^ 2)) : ℚ) / ((7 : ℚ) ^ 2 + 1) = 57 / 50
          rw [hsigma7_2]; norm_num
        have hRplt : Rp < 5 / 4 := by
          have h := sigma_lt_limit (r := 5) (e := a) (by decide : Nat.Prime 5) hpa
          norm_num at h ⊢
          simpa [Rp] using h
        have hbound : Rp * Rq < (5 / 4) * (57 / 50) := by
          rw [hRqval]
          exact mul_lt_mul_of_pos_right hRplt (by norm_num)
        nlinarith
      · have ha3 : 3 ≤ a := by omega
        have hb3 : 3 ≤ b := by omega
        have hlow5 := ratio5_ge_three ha3
        have hlow7 := ratio7_ge_three hb3
        have hRplow : (26 / 21 : ℚ) ≤ Rp := by
          have hcast : ((26 * (5 ^ a + 1) : ℕ) : ℚ) ≤ ((21 * σ 1 (5 ^ a) : ℕ) : ℚ) := by
            exact_mod_cast hlow5
          push_cast at hcast
          have hden : (0 : ℚ) < ((5 : ℚ) ^ a + 1) := by positivity
          dsimp [Rp]
          rw [le_div_iff₀ hden]
          nlinarith
        have hRqlow : (50 / 43 : ℚ) ≤ Rq := by
          have hcast : ((50 * (7 ^ b + 1) : ℕ) : ℚ) ≤ ((43 * σ 1 (7 ^ b) : ℕ) : ℚ) := by
            exact_mod_cast hlow7
          push_cast at hcast
          have hden : (0 : ℚ) < ((7 : ℚ) ^ b + 1) := by positivity
          dsimp [Rq]
          rw [le_div_iff₀ hden]
          nlinarith
        have hlow : (26 / 21) * (50 / 43) ≤ Rp * Rq :=
          mul_le_mul hRplow hRqlow (by norm_num) (by positivity)
        norm_num at hlow hprod
        linarith

lemma ratio_le_of_le {a b : ℕ} (ha : 1 < a) (h : a ≤ b) :
    (b : ℚ) / ((b : ℚ) - 1) ≤ (a : ℚ) / ((a : ℚ) - 1) := by
  have hb : 1 < b := lt_of_lt_of_le ha h
  have hbQ : (1 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have haQ1 : (1 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hbpos : (0 : ℚ) < (b : ℚ) - 1 := by linarith
  have hapos : (0 : ℚ) < (a : ℚ) - 1 := by linarith
  rw [div_le_div_iff₀ hbpos hapos]
  have hab : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast h
  have haQ : (a : ℚ) - 1 + 1 = (a : ℚ) := by ring
  have hbQ : (b : ℚ) - 1 + 1 = (b : ℚ) := by ring
  nlinarith

lemma prod_ratio_three_lt {F : Finset ℕ} (hcard : F.card = 3)
    (hge7 : ∀ x ∈ F, 7 ≤ x)
    (hodd : ∀ x ∈ F, Odd x)
    (h3 : ∀ x ∈ F, ¬ 3 ∣ x) :
    (∏ x ∈ F, (x : ℚ) / ((x : ℚ) - 1)) < 10 / 7 := by
  classical
  let L := F.sort (· ≤ ·)
  have hlen : L.length = 3 := by
    have := Finset.length_sort (s := F) (r := (· ≤ ·))
    simpa [L, hcard] using this
  obtain ⟨a, b, c, hL⟩ := List.length_eq_three.mp hlen
  have hpair := Finset.pairwise_sort F (· ≤ ·)
  change List.Pairwise (· ≤ ·) L at hpair
  rw [hL] at hpair
  simp [List.pairwise_cons] at hpair
  have hab_le : a ≤ b := hpair.1.1
  have hac_le : a ≤ c := hpair.1.2
  have hbc_le : b ≤ c := hpair.2
  have hnodup : ([a, b, c] : List ℕ).Nodup := by
    have hnd := Finset.sort_nodup F (· ≤ ·)
    change L.Nodup at hnd
    rwa [hL] at hnd
  rw [List.nodup_cons] at hnodup
  obtain ⟨ha_notmem, hnodup⟩ := hnodup
  rw [List.nodup_cons] at hnodup
  obtain ⟨hb_notmem, _⟩ := hnodup
  have hane_b : a ≠ b := by intro h; apply ha_notmem; simp [h]
  have hane_c : a ≠ c := by intro h; apply ha_notmem; simp [h]
  have hbne_c : b ≠ c := by intro h; apply hb_notmem; simp [h]
  have hab : a < b := lt_of_le_of_ne hab_le hane_b
  have hbc : b < c := lt_of_le_of_ne hbc_le hbne_c
  have haF : a ∈ F := by
    rw [← Finset.mem_sort (r := (· ≤ ·))]
    change a ∈ L
    rw [hL]; simp
  have hbF : b ∈ F := by
    rw [← Finset.mem_sort (r := (· ≤ ·))]
    change b ∈ L
    rw [hL]; simp
  have hcF : c ∈ F := by
    rw [← Finset.mem_sort (r := (· ≤ ·))]
    change c ∈ L
    rw [hL]; simp
  have ha7 : 7 ≤ a := hge7 a haF
  have hb11 : 11 ≤ b := by
    have hb8 : 8 ≤ b := by omega
    by_contra hlt
    have hb10 : b ≤ 10 := by omega
    have hbo := hodd b hbF
    have hb3 := h3 b hbF
    obtain ⟨kb, hkb⟩ := hbo
    omega
  have hc13 : 13 ≤ c := by
    have hc12 : 12 ≤ c := by omega
    by_contra hlt
    have hc12' : c ≤ 12 := by omega
    have hco := hodd c hcF
    have hc3 := h3 c hcF
    obtain ⟨kc, hkc⟩ := hco
    omega
  have hnodL : ([a, b, c] : List ℕ).Nodup := by
    have hnd := Finset.sort_nodup F (· ≤ ·)
    change L.Nodup at hnd
    rwa [hL] at hnd
  have hprodF : (∏ x ∈ F, (x : ℚ) / ((x : ℚ) - 1))
      = ((a : ℚ) / ((a : ℚ) - 1)) * ((b : ℚ) / ((b : ℚ) - 1)) *
        ((c : ℚ) / ((c : ℚ) - 1)) := by
    rw [← Finset.sort_toFinset (s := F) (r := (· ≤ ·))]
    change (∏ x ∈ L.toFinset, (x : ℚ) / ((x : ℚ) - 1)) = _
    rw [show L.toFinset = ([a, b, c] : List ℕ).toFinset by rw [hL]]
    rw [List.prod_toFinset _ hnodL]
    simp [mul_assoc]
  rw [hprodF]
  have h1 := ratio_le_of_le (a := 7) (b := a) (by norm_num) ha7
  have h2 := ratio_le_of_le (a := 11) (b := b) (by norm_num) hb11
  have h3' := ratio_le_of_le (a := 13) (b := c) (by norm_num) hc13
  have hpos_a : (0 : ℚ) < (a : ℚ) / ((a : ℚ) - 1) := by
    have ha0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
    have ha1n : (1 : ℕ) < a := by omega
    have ha1 : (0 : ℚ) < (a : ℚ) - 1 := by
      have : (1 : ℚ) < (a : ℚ) := by exact_mod_cast ha1n
      linarith
    positivity
  have hpos_b : (0 : ℚ) < (b : ℚ) / ((b : ℚ) - 1) := by
    have hb0 : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
    have hb1n : (1 : ℕ) < b := by omega
    have hb1 : (0 : ℚ) < (b : ℚ) - 1 := by
      have : (1 : ℚ) < (b : ℚ) := by exact_mod_cast hb1n
      linarith
    positivity
  norm_num at h1 h2 h3'
  have hpos_c : (0 : ℚ) < (c : ℚ) / ((c : ℚ) - 1) := by
    have hc0 : (0 : ℚ) < (c : ℚ) := by exact_mod_cast (by omega : 0 < c)
    have hc1n : (1 : ℕ) < c := by omega
    have hc1 : (0 : ℚ) < (c : ℚ) - 1 := by
      have : (1 : ℚ) < (c : ℚ) := by exact_mod_cast hc1n
      linarith
    positivity
  have hbc : ((b : ℚ) / ((b : ℚ) - 1)) * ((c : ℚ) / ((c : ℚ) - 1)) ≤
      (11 / 10 : ℚ) * (13 / 12) := by
    exact mul_le_mul h2 h3' (le_of_lt hpos_c) (by norm_num)
  have hprod_le : ((a : ℚ) / ((a : ℚ) - 1)) * ((b : ℚ) / ((b : ℚ) - 1)) *
        ((c : ℚ) / ((c : ℚ) - 1)) ≤
      (7 / 6 : ℚ) * (11 / 10) * (13 / 12) := by
    have h := mul_le_mul h1 hbc (by positivity) (by norm_num : (0 : ℚ) ≤ 7 / 6)
    have e1 : ((a : ℚ) / ((a : ℚ) - 1)) *
        (((b : ℚ) / ((b : ℚ) - 1)) * ((c : ℚ) / ((c : ℚ) - 1))) =
        ((a : ℚ) / ((a : ℚ) - 1)) * ((b : ℚ) / ((b : ℚ) - 1)) *
          ((c : ℚ) / ((c : ℚ) - 1)) := by ring
    have e2 : (7 / 6 : ℚ) * ((11 / 10) * (13 / 12)) =
        (7 / 6 : ℚ) * (11 / 10) * (13 / 12) := by ring
    rwa [e1, e2] at h
  have hnum : (7 / 6 : ℚ) * (11 / 10) * (13 / 12) < 10 / 7 := by norm_num
  linarith

lemma card_one_false {p e : ℕ} (hp5 : 5 ≤ p) (hp : p.Prime) (he : 1 ≤ e)
    (heq : 7 * σ 1 (p ^ e) = 10 * (p ^ e + 1)) : False := by
  have hden : (0 : ℚ) < ((p : ℚ) ^ e + 1) := by positivity
  have heqQ : ((σ 1 (p ^ e) : ℕ) : ℚ) / ((p : ℚ) ^ e + 1) = 10 / 7 := by
    have hcast : ((7 * σ 1 (p ^ e) : ℕ) : ℚ) = ((10 * (p ^ e + 1) : ℕ) : ℚ) := by
      exact_mod_cast heq
    push_cast at hcast
    field_simp [ne_of_gt hden]
    linear_combination hcast
  have hlt := sigma_lt_limit (r := p) (e := e) hp he
  have hppos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (5 : ℚ) ≤ p := by exact_mod_cast hp5
    linarith
  have hle : (p : ℚ) / ((p : ℚ) - 1) ≤ 5 / 4 := by
    rw [div_le_div_iff₀ hppos (by norm_num)]
    have : (5 : ℚ) ≤ p := by exact_mod_cast hp5
    nlinarith
  nlinarith

lemma five_mem_of_card_three {t : ℕ} (ho : Odd t) (ht3 : ¬ 3 ∣ t) (hpow : t.Powerful)
    (hcard : t.primeFactors.card = 3) (heq : 7 * σ 1 t = 10 * usigma t) :
    5 ∈ t.primeFactors := by
  classical
  by_contra h5
  have ht0 : t ≠ 0 := by
    obtain ⟨k, hk⟩ := ho
    omega
  have htpos : 0 < t := Nat.pos_of_ne_zero ht0
  have hsig := sigma_prod_primeFactors htpos
  have hus := usigma_prod_primeFactors htpos
  have hfac := Nat.prod_primeFactors_pow_factorization ht0
  have hprod_eq : (∏ p ∈ t.primeFactors,
      (σ 1 (p ^ t.factorization p) : ℚ) / (((p : ℚ) ^ t.factorization p) + 1)) = 10 / 7 := by
    have hcast : (7 * σ 1 t : ℚ) = (10 * usigma t : ℚ) := by exact_mod_cast heq
    rw [hsig, hus] at hcast
    push_cast at hcast
    rw [Finset.prod_div_distrib]
    have hden0 : (∏ p ∈ t.primeFactors,
        (((p : ℕ) ^ t.factorization p + 1 : ℕ) : ℚ)) ≠ 0 := by
      apply ne_of_gt
      apply Finset.prod_pos
      intro p hp
      have : (0 : ℕ) < p ^ t.factorization p + 1 := Nat.succ_pos _
      exact_mod_cast this
    field_simp
    linear_combination hcast
  have hlt_each : ∀ p ∈ t.primeFactors,
      (σ 1 (p ^ t.factorization p) : ℚ) / (((p : ℚ) ^ t.factorization p) + 1) <
        (p : ℚ) / ((p : ℚ) - 1) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ t := Nat.dvd_of_mem_primeFactors hp
    have hpow2 : 2 ≤ t.factorization p :=
      (hpp.pow_dvd_iff_le_factorization ht0).1 (hpow p hp)
    have h := sigma_lt_limit (r := p) (e := t.factorization p) hpp (by omega)
    simpa [Nat.cast_pow] using h
  have hpos_each : ∀ p ∈ t.primeFactors,
      (0 : ℚ) < (σ 1 (p ^ t.factorization p) : ℚ) / (((p : ℚ) ^ t.factorization p) + 1) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hspos : 0 < σ 1 (p ^ t.factorization p) :=
      ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hpp.ne_zero)
    have hnumQ : (0 : ℚ) < (σ 1 (p ^ t.factorization p) : ℚ) := by exact_mod_cast hspos
    have hdenQ : (0 : ℚ) < ((p : ℚ) ^ t.factorization p) + 1 := by positivity
    positivity
  have hlt_prod : (∏ p ∈ t.primeFactors,
      (σ 1 (p ^ t.factorization p) : ℚ) / (((p : ℚ) ^ t.factorization p) + 1)) <
      (∏ p ∈ t.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) := by
    apply Finset.prod_lt_prod_of_nonempty hpos_each hlt_each
    rw [← Finset.card_pos, hcard]
    norm_num
  have hge7 : ∀ p ∈ t.primeFactors, 7 ≤ p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ t := Nat.dvd_of_mem_primeFactors hp
    have hoddp : Odd p := ho.of_dvd_nat hpd
    have hp2 := hpp.two_le
    have hpne3 : p ≠ 3 := by
      intro h
      exact ht3 (h ▸ hpd)
    have hpne5 : p ≠ 5 := by
      intro h
      exact h5 (h ▸ hp)
    obtain ⟨k, hk⟩ := hoddp
    by_contra hlt
    have hp6 : p ≤ 6 := by omega
    omega
  have h3mem : ∀ p ∈ t.primeFactors, ¬ 3 ∣ p := by
    intro p hp h3p
    exact ht3 (h3p.trans (Nat.dvd_of_mem_primeFactors hp))
  have hbound := prod_ratio_three_lt hcard hge7
    (fun p hp => ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) h3mem
  rw [hprod_eq] at hlt_prod
  linarith



lemma two_le_val {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    1 ≤ padicValNat 2 (p + 1) := by
  have hdiv : 2 ∣ p + 1 := by
    rcases hodd with ⟨k, rfl⟩
    omega
  have hne : p + 1 ≠ 0 := Nat.succ_ne_zero p
  have hf : 1 ≤ (p + 1).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hne).1 hdiv
  simpa [Nat.factorization_def (p + 1) Nat.prime_two] using hf

lemma not_dvd_succ {n : ℕ} (hn : n ≠ 0) :
    ¬ 2 ^ (padicValNat 2 n + 1) ∣ n := by
  intro hd
  have hf : padicValNat 2 n + 1 ≤ n.factorization 2 := by
    simpa [Nat.factorization_def n Nat.prime_two] using
      ((Nat.prime_two.pow_dvd_iff_le_factorization hn).1 hd)
  have hfv : n.factorization 2 = padicValNat 2 n := by
    rw [Nat.factorization_def n Nat.prime_two]
  omega

lemma base_mod_aux {p t : ℕ}
    (htval : padicValNat 2 (p + 1) = t) :
    (p + 1) % 2 ^ (t + 1) = 2 ^ t := by
  have hne : p + 1 ≠ 0 := Nat.succ_ne_zero p
  have htdvd : 2 ^ t ∣ p + 1 := by simpa [htval] using (pow_padicValNat_dvd (p := 2) (n := p + 1))
  have htnotdvd : ¬ 2 ^ (t + 1) ∣ p + 1 := by simpa [htval] using (not_dvd_succ hne)
  obtain ⟨u, hu⟩ := htdvd
  have huodd : Odd u := by
    by_contra hnu
    have hueven : Even u := Nat.not_odd_iff_even.mp hnu
    obtain ⟨v, hv⟩ := hueven
    apply htnotdvd
    refine ⟨v, ?_⟩
    rw [hu, hv, pow_succ]
    ring
  obtain ⟨v, hv⟩ := huodd
  have hlt : 2 ^ t < 2 ^ (t + 1) := by rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℕ) < 2) t]
  have hrepr : p + 1 = 2 ^ (t + 1) * v + 2 ^ t := by
    rw [hu, hv, pow_succ]
    ring
  rw [hrepr, Nat.add_mod, Nat.mul_mod_right, zero_add]
  simpa [Nat.mod_mod] using (Nat.mod_eq_of_lt hlt)

lemma sq_mod_aux {p t : ℕ} (hp : p.Prime) (hodd : Odd p)
    (htval : padicValNat 2 (p + 1) = t) :
    p ^ 2 ≡ 1 [MOD 2 ^ (t + 1)] := by
  have h1 : 1 ≤ p ^ 2 := by nlinarith [hp.two_le]
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' h1]
  have htdvd : 2 ^ t ∣ p + 1 := by simpa [htval] using (pow_padicValNat_dvd (p := 2) (n := p + 1))
  have h2dvd : 2 ∣ p - 1 := by
    rcases hodd with ⟨k, rfl⟩
    omega
  obtain ⟨u, hu⟩ := htdvd
  obtain ⟨v, hv⟩ := h2dvd
  have hsq : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    rw [show (1 : ℕ) = 1 ^ 2 by norm_num, Nat.sq_sub_sq]
    ring
  rw [hsq, hu, hv, pow_succ]
  ring_nf
  exact ⟨u * v, by ring⟩


lemma odd_pow_add_one_mod_aux {p t e : ℕ} (hp : p.Prime) (hodd : Odd p)
    (htval : padicValNat 2 (p + 1) = t) (he : Odd e) :
    (p ^ e + 1) % 2 ^ (t + 1) = 2 ^ t := by
  rcases he with ⟨k, rfl⟩
  induction k with
  | zero => simpa using (base_mod_aux (p := p) (t := t) htval)
  | succ k ih =>
      have hmod := sq_mod_aux (p := p) (t := t) hp hodd htval
      have hpow : p ^ (2 * (k + 1) + 1) ≡ p ^ (2 * k + 1) [MOD 2 ^ (t + 1)] := by
        rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega]
        rw [pow_add p 2 (2 * k + 1)]
        simpa [pow_succ] using hmod.mul (Nat.ModEq.refl (p ^ (2 * k + 1)))
      have hadd := hpow.add (Nat.ModEq.refl 1)
      have hadd' : (p ^ (2 * (k + 1) + 1) + 1) % 2 ^ (t + 1) =
          (p ^ (2 * k + 1) + 1) % 2 ^ (t + 1) := hadd
      exact hadd'.trans ih

lemma padic_two_add_one_eq_of_odd_aux {p t e : ℕ} (hp : p.Prime) (hodd : Odd p)
    (htval : padicValNat 2 (p + 1) = t) (he : Odd e) :
    padicValNat 2 (p ^ e + 1) = t := by
  have htpos : 0 < t := by
    rw [← htval]
    exact two_le_val hp hodd
  have hmod := odd_pow_add_one_mod_aux (p := p) (t := t) hp hodd htval he
  let q := (p ^ e + 1) / 2 ^ (t + 1)
  have hrepr : p ^ e + 1 = 2 ^ (t + 1) * q + 2 ^ t := by
    dsimp [q]
    have h := Nat.div_add_mod (p ^ e + 1) (2 ^ (t + 1))
    omega
  rw [pow_succ] at hrepr
  have htdvd : 2 ^ t ∣ p ^ e + 1 := by
    refine ⟨2 * q + 1, ?_⟩
    rw [hrepr]
    ring
  have ht1notdvd : ¬ 2 ^ (t + 1) ∣ p ^ e + 1 := by
    intro hd
    have hz : (p ^ e + 1) % 2 ^ (t + 1) = 0 := Nat.mod_eq_zero_of_dvd hd
    rw [hmod] at hz
    exact (ne_of_gt (pow_pos (by norm_num : (0 : ℕ) < 2) t)) hz
  have hn : p ^ e + 1 ≠ 0 := by omega
  have hle : t ≤ padicValNat 2 (p ^ e + 1) := by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hn).1 htdvd
    simpa [Nat.factorization_def (p ^ e + 1) Nat.prime_two] using this
  have hltv : padicValNat 2 (p ^ e + 1) < t + 1 := by
    by_contra h
    have hge : t + 1 ≤ padicValNat 2 (p ^ e + 1) := by omega
    apply ht1notdvd
    apply (Nat.prime_two.pow_dvd_iff_le_factorization hn).2
    simpa [Nat.factorization_def (p ^ e + 1) Nat.prime_two] using hge
  omega


lemma sigma_val_identity_aux {p e t : ℕ} (hp : p.Prime) (hodd : Odd p)
    (htval : padicValNat 2 (p + 1) = t) (he : Odd e) :
    padicValNat 2 (ArithmeticFunction.sigma 1 (p ^ e)) + 1 =
      padicValNat 2 (p ^ e + 1) + padicValNat 2 (e + 1) := by
  have hU := padic_two_add_one_eq_of_odd_aux (p := p) (t := t) (e := e) hp hodd htval he
  have hgeom : (p - 1) * ArithmeticFunction.sigma 1 (p ^ e) = p ^ (e + 1) - 1 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    have h := geom_sum_mul_of_one_le hp.one_le (e + 1)
    simpa [mul_comm] using h
  have hpne : p - 1 ≠ 0 := by
    have h1p : 1 < p := hp.one_lt
    omega
  have hsne : ArithmeticFunction.sigma 1 (p ^ e) ≠ 0 := by
    have hppos : 0 < p := hp.pos
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    positivity
  have hv := congrArg (padicValNat 2) hgeom
  rw [padicValNat.mul hpne hsne] at hv
  have heven : Even (e + 1) := by
    rcases he with ⟨k, hk⟩
    subst e
    exact ⟨k + 1, by omega⟩
  have hne1 : e + 1 ≠ 0 := by omega
  have hnot2 : ¬ 2 ∣ p := by
    rcases hodd with ⟨k, hk⟩
    subst p
    omega
  have hLTE := padicValNat.pow_two_sub_one hp.one_lt hnot2 hne1 heven
  -- hLTE : v2(p^(e+1)-1)+1 = v2(p+1)+v2(p-1)+v2(e+1)
  have hsigma : padicValNat 2 (ArithmeticFunction.sigma 1 (p ^ e)) + 1 =
      t + padicValNat 2 (e + 1) := by
    rw [← htval]
    omega
  omega



lemma sigma_mod_two_of_even {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : Even e) :
    σ 1 (p ^ e) % 2 = 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have hpmod : p % 2 = 1 := Nat.odd_iff.mp hodd
  rcases he with ⟨k, rfl⟩
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show (k + 1) + (k + 1) + 1 = (k + k + 1) + 2 by omega]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : p ^ (k + k + 1) % 2 = 1 := by
        rw [Nat.pow_mod, hpmod]; simp
      have h2 : p ^ (k + k + 2) % 2 = 1 := by
        rw [Nat.pow_mod, hpmod]; simp
      have hs : (∑ i ∈ Finset.range (k + k + 1), p ^ i) % 2 = 1 := ih
      omega

lemma padic_two_sigma_eq_zero_of_even {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : Even e) :
    padicValNat 2 (σ 1 (p ^ e)) = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  intro hd
  have hz : σ 1 (p ^ e) % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
  rw [sigma_mod_two_of_even hp hodd he] at hz
  norm_num at hz

lemma pred_pow_mod_two_of_even {p e : ℕ} (hodd : Odd p) :
    (p ^ e + 1) % 2 = 0 := by
  have hpmod : p % 2 = 1 := Nat.odd_iff.mp hodd
  rw [Nat.add_mod, Nat.pow_mod, hpmod]; simp

lemma pow_even_mod_four {p e : ℕ} (hodd : Odd p) (he : Even e) :
    p ^ e % 4 = 1 := by
  have hp2 : p ^ 2 % 4 = 1 := by
    rcases hodd with ⟨t, rfl⟩
    ring_nf
    omega
  rcases he with ⟨k, rfl⟩
  rw [show k + k = 2 * k by omega]
  rw [show p ^ (2 * k) = (p ^ 2) ^ k by rw [pow_mul]]
  rw [Nat.pow_mod, hp2]
  simp

lemma padic_two_pow_add_one_eq_one_of_even {p e : ℕ} (hodd : Odd p) (he : Even e) :
    padicValNat 2 (p ^ e + 1) = 1 := by
  have hmod : (p ^ e + 1) % 2 = 0 := pred_pow_mod_two_of_even (e := e) hodd
  have hpe4 : p ^ e % 4 = 1 := pow_even_mod_four hodd he
  have h4 : (p ^ e + 1) % 4 ≠ 0 := by
    rw [Nat.add_mod, hpe4]; norm_num
  obtain ⟨m, hm⟩ : ∃ m : ℕ, p ^ e + 1 = 2 * m := by
    refine ⟨(p ^ e + 1) / 2, ?_⟩
    simpa [Nat.mul_comm] using (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
  have h2not : ¬ 2 ∣ m := by
    intro hd
    apply h4
    apply Nat.mod_eq_zero_of_dvd
    rcases hd with ⟨s, hs⟩
    rw [hm, hs]
    exact ⟨s, by ring⟩
  rw [hm, padicValNat.mul (by norm_num : (2 : ℕ) ≠ 0) (by omega : m ≠ 0)]
  simp [padicValNat.eq_zero_of_not_dvd h2not]

lemma padic_v2_add_one_eq_of_odd_aux {p e : ℕ} (hp : p.Prime) (hodd : Odd p)
    (he : Odd e) :
    padicValNat 2 (p ^ e + 1) = padicValNat 2 (p + 1) := by
  exact padic_two_add_one_eq_of_odd_aux (p:=p) (t:=padicValNat 2 (p+1)) (e:=e) hp hodd rfl he

lemma padicValNat_prod_finset {α : Type*} (s : Finset α) (f : α → ℕ)
    (h : ∀ x ∈ s, f x ≠ 0) :
    padicValNat 2 (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat 2 (f x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has]
      have ha0 : f a ≠ 0 := h a (Finset.mem_insert_self a s)
      have hs0 : ∏ x ∈ s, f x ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro x hx
        exact h x (Finset.mem_insert_of_mem hx)
      rw [padicValNat.mul ha0 hs0]
      have ih' := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
      rw [ih']



lemma value_sum_12103_12200 {t : ℕ} (ho : Odd t)
    (heq : 12103 * σ 1 t = 12200 * usigma t) :
    ∑ p ∈ t.primeFactors, (if Odd (t.factorization p) then padicValNat 2 (t.factorization p + 1) else 0) =
      t.primeFactors.card + 3 := by
  have ht0 : t ≠ 0 := by obtain ⟨j, hj⟩ := ho; omega
  have htpos : 0 < t := Nat.pos_of_ne_zero ht0
  have hsig := sigma_prod_primeFactors htpos
  have hus := usigma_prod_primeFactors htpos
  have hprodG0 : ∀ p ∈ t.primeFactors, σ 1 (p ^ t.factorization p) ≠ 0 := by
    intro p hp
    exact (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)).ne'
  have hprodU0 : ∀ p ∈ t.primeFactors, p ^ t.factorization p + 1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
  have hval := congrArg (padicValNat 2) heq
  have h12103 : padicValNat 2 12103 = 0 := by
    apply padicValNat.eq_zero_of_not_dvd; decide
  have h12200 : padicValNat 2 12200 = 3 := by
    have h8 : padicValNat 2 8 = 3 := by
      have h4 : padicValNat 2 4 = 2 := by
        have : (4 : ℕ) = 2 * 2 := by norm_num
        rw [this, padicValNat.mul (by norm_num) (by norm_num), padicValNat_self]
      have : (8 : ℕ) = 2 * 4 := by norm_num
      rw [this, padicValNat.mul (by norm_num) (by norm_num), h4, padicValNat_self]
    have h1525 : padicValNat 2 1525 = 0 := by
      apply padicValNat.eq_zero_of_not_dvd; decide
    have h12200' : (12200 : ℕ) = 8 * 1525 := by norm_num
    rw [h12200', padicValNat.mul (by norm_num) (by norm_num), h8, h1525, add_zero]
  have hspos : σ 1 t ≠ 0 := (ArithmeticFunction.sigma_pos 1 _ ht0).ne'
  have hupos : usigma t ≠ 0 := by
    unfold usigma
    have hone : 1 ∈ unitaryDivisors t := by simp [unitaryDivisors, Nat.mem_divisors, ht0]
    have hle := Finset.single_le_sum (fun x _ => Nat.zero_le x) hone
    omega
  rw [padicValNat.mul (by norm_num : (12103:ℕ) ≠ 0) hspos, h12103, zero_add,
    padicValNat.mul (by norm_num : (12200:ℕ) ≠ 0) hupos, h12200] at hval
  rw [hsig, hus, padicValNat_prod_finset _ _ hprodG0, padicValNat_prod_finset _ _ hprodU0] at hval
  have hsum_local : ∑ p ∈ t.primeFactors,
      (padicValNat 2 (σ 1 (p ^ t.factorization p)) + 1) =
      ∑ p ∈ t.primeFactors,
        (padicValNat 2 (p ^ t.factorization p + 1) +
          (if Odd (t.factorization p) then padicValNat 2 (t.factorization p + 1) else 0)) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hpo : Odd p := ho.of_dvd_nat hpd
    by_cases hpe : Odd (t.factorization p)
    · have hS := sigma_val_identity_aux (p := p) (e := t.factorization p)
        (t := padicValNat 2 (p + 1)) hpp hpo rfl hpe
      simpa [hpe] using hS
    · have heven : Even (t.factorization p) := Nat.not_odd_iff_even.mp hpe
      have hS0 := padic_two_sigma_eq_zero_of_even hpp hpo heven
      have hU1 := padic_two_pow_add_one_eq_one_of_even (p := p) (e := t.factorization p) hpo heven
      rw [if_neg hpe]
      simp [hS0, hU1]
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.sum_add_distrib] at hsum_local
  omega

/-- Card two with exactly one odd exponent, carrying the valuation identity. -/
def H1 : Prop := ∀ r : ℕ, Odd r → r.Powerful → r.primeFactors.card = 2 →
  (r.primeFactors.filter (fun p => Odd (r.factorization p))).card = 1 →
  12103 * σ 1 r = 12200 * usigma r → (∀ p ∈ r.primeFactors, 127 ≤ p) →
  ((∃ q : ℕ, q.Prime ∧ q ∣ r ∧ r.factorization q % 8 = 7) ∨
   (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ q₁ ∣ r ∧ q₂ ∣ r ∧
     r.factorization q₁ % 4 = 3 ∧ r.factorization q₂ % 4 = 3)) →
  (∑ p ∈ r.primeFactors, (if Odd (r.factorization p) then padicValNat 2 (r.factorization p + 1) else 0) =
    r.primeFactors.card + 3) →
  False

/-- Card two with two odd exponents, carrying the valuation identity. -/
def H2 : Prop := ∀ r : ℕ, Odd r → r.Powerful → r.primeFactors.card = 2 →
  (r.primeFactors.filter (fun p => Odd (r.factorization p))).card = 2 →
  12103 * σ 1 r = 12200 * usigma r → (∀ p ∈ r.primeFactors, 127 ≤ p) →
  ((∃ q : ℕ, q.Prime ∧ q ∣ r ∧ r.factorization q % 8 = 7) ∨
   (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ q₁ ∣ r ∧ q₂ ∣ r ∧
     r.factorization q₁ % 4 = 3 ∧ r.factorization q₂ % 4 = 3)) →
  (∑ p ∈ r.primeFactors, (if Odd (r.factorization p) then padicValNat 2 (r.factorization p + 1) else 0) =
    r.primeFactors.card + 3) →
  False

/-- Card three case of the 12103/12200 branch. -/
def H3 : Prop := ∀ r : ℕ, Odd r → r.Powerful → r.primeFactors.card = 3 →
  12103 * σ 1 r = 12200 * usigma r → (∀ p ∈ r.primeFactors, 127 ≤ p) →
  ((∃ q : ℕ, q.Prime ∧ q ∣ r ∧ r.factorization q % 8 = 7) ∨
   (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ q₁ ∣ r ∧ q₂ ∣ r ∧
     r.factorization q₁ % 4 = 3 ∧ r.factorization q₂ % 4 = 3)) →
  (∑ p ∈ r.primeFactors, (if Odd (r.factorization p) then padicValNat 2 (r.factorization p + 1) else 0) =
    r.primeFactors.card + 3) →
  False

/-- Card at least four case of the 12103/12200 branch. -/
def H4 : Prop := ∀ r : ℕ, Odd r → r.Powerful → 4 ≤ r.primeFactors.card →
  12103 * σ 1 r = 12200 * usigma r → (∀ p ∈ r.primeFactors, 127 ≤ p) →
  ((∃ q : ℕ, q.Prime ∧ q ∣ r ∧ r.factorization q % 8 = 7) ∨
   (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ q₁ ∣ r ∧ q₂ ∣ r ∧
     r.factorization q₁ % 4 = 3 ∧ r.factorization q₂ % 4 = 3)) →
  (∑ p ∈ r.primeFactors, (if Odd (r.factorization p) then padicValNat 2 (r.factorization p + 1) else 0) =
    r.primeFactors.card + 3) →
  False

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 r hodd hpow hcard heq hpmin hcond
  have hval := value_sum_12103_12200 hodd heq
  have hr0 : r ≠ 0 := by
    have hmod := Nat.odd_iff.mp hodd
    omega
  by_cases hle : r.primeFactors.card ≤ 2
  · by_cases hc1 : r.primeFactors.card = 1
    · obtain ⟨p, hs⟩ := Finset.card_eq_one.1 hc1
      have hpm : p ∈ r.primeFactors := by rw [hs]; simp
      have hp := Nat.prime_of_mem_primeFactors hpm
      have hpd := Nat.dvd_of_mem_primeFactors hpm
      have hpe : 1 ≤ r.factorization p := (hp.dvd_iff_one_le_factorization hr0).mp hpd
      have hp127 : 127 ≤ p := hpmin p hpm
      have hfac := Nat.prod_primeFactors_pow_factorization hr0
      rw [hs, Finset.prod_singleton] at hfac
      rw [hfac] at heq
      have hus := usigma_prime_pow hp hpe
      rw [hus] at heq
      have hden : (0 : ℚ) < ((p : ℚ) ^ r.factorization p + 1) := by positivity
      have hratio : ((σ 1 (p ^ r.factorization p) : ℕ) : ℚ) /
          ((p : ℚ) ^ r.factorization p + 1) = 12200 / 12103 := by
        have hcast : ((12103 * σ 1 (p ^ r.factorization p) : ℕ) : ℚ) =
            ((12200 * (p ^ r.factorization p + 1) : ℕ) : ℚ) := by exact_mod_cast heq
        push_cast at hcast
        field_simp [ne_of_gt hden]
        linear_combination hcast
      have hlt := sigma_lt_limit (r := p) (e := r.factorization p) hp hpe
      have hppos : (0 : ℚ) < (p : ℚ) - 1 := by
        have : (127 : ℚ) ≤ p := by exact_mod_cast hp127
        linarith
      have hle2 : (p : ℚ) / ((p : ℚ) - 1) ≤ 127 / 126 := by
        rw [div_le_div_iff₀ hppos (by norm_num)]
        have hp127Q : (127 : ℚ) ≤ p := by exact_mod_cast hp127
        nlinarith
      have hnum : (127 : ℚ) / 126 < 12200 / 12103 := by norm_num
      rw [hratio] at hlt
      linarith
    · have hc2 : r.primeFactors.card = 2 := by omega
      have hfilt_le : (r.primeFactors.filter (fun p => Odd (r.factorization p))).card ≤ 2 := by
        exact le_trans (Finset.card_filter_le _ _) (by omega)
      have hpos : 1 ≤ (r.primeFactors.filter (fun p => Odd (r.factorization p))).card := by
        by_contra hzero
        have h0 : (r.primeFactors.filter (fun p => Odd (r.factorization p))).card = 0 := by omega
        have hzero2 : ∀ p ∈ r.primeFactors,
            padicValNat 2 (r.factorization p + 1) = 0 := by
          intro p hp
          by_contra hne
          have hoddp : Odd (r.factorization p) := by
            by_contra hnotodd
            have heven : Even (r.factorization p) := Nat.not_odd_iff_even.mp hnotodd
            apply hne
            apply padicValNat.eq_zero_of_not_dvd
            intro h2dvd
            rcases heven with ⟨k, hk⟩
            rw [hk] at h2dvd
            omega
          have hmem : p ∈ r.primeFactors.filter (fun p => Odd (r.factorization p)) :=
            Finset.mem_filter.mpr ⟨hp, hoddp⟩
          have hnonempty := Finset.card_pos.mpr ⟨p, hmem⟩
          rw [h0] at hnonempty
          omega
        have hsum0 : ∑ p ∈ r.primeFactors, padicValNat 2 (r.factorization p + 1) = 0 :=
          Finset.sum_eq_zero hzero2
        -- hval is the filtered identity; since filter card 0, left side is 0
        have hfiltzero : ∑ p ∈ r.primeFactors,
            (if Odd (r.factorization p) then padicValNat 2 (r.factorization p + 1) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro p hp
          by_cases hoddp : Odd (r.factorization p)
          · simp only [if_pos hoddp]
            exact hzero2 p hp
          · simp [hoddp]
        rw [hfiltzero] at hval
        omega
      by_cases hc1 : (r.primeFactors.filter (fun p => Odd (r.factorization p))).card = 1
      · exact h1 r hodd hpow hc2 hc1 heq hpmin hcond hval
      · have hc2f : (r.primeFactors.filter (fun p => Odd (r.factorization p))).card = 2 := by omega
        exact h2 r hodd hpow hc2 hc2f heq hpmin hcond hval
  · by_cases hc3 : r.primeFactors.card = 3
    · exact h3 r hodd hpow hc3 heq hpmin hcond hval
    · have hge4 : 4 ≤ r.primeFactors.card := by omega
      exact h4 r hodd hpow hge4 heq hpmin hcond hval

end OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H2_R1_H2_R1
