import OMAReductions.R_OeisA63880_unique_primitive_108_R1_H1_R1
import Mathlib

open OeisA63880
open scoped ArithmeticFunction.sigma

-- Reduction OeisA63880.unique_primitive_108.R1.H1.R1.H2.R1
-- With one even exponent and one odd exponent, 2-adic valuation balance forces v2(c+1)=3.

namespace OMA.R_OeisA63880_unique_primitive_108_R1_H1_R1_H2_R1

lemma sigma_mod_two_of_even {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : Even e) :
    ArithmeticFunction.sigma 1 (p ^ e) % 2 = 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have hpmod : p % 2 = 1 := Nat.odd_iff.mp hodd
  rcases he with ⟨k, rfl⟩
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show (k + 1) + (k + 1) + 1 = (k + k + 1) + 2 by omega]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : p ^ (k + k + 1) % 2 = 1 := by
        rw [Nat.pow_mod, hpmod]
        simp
      have h2 : p ^ (k + k + 2) % 2 = 1 := by
        rw [Nat.pow_mod, hpmod]
        simp
      have hs : (∑ i ∈ Finset.range (k + k + 1), p ^ i) % 2 = 1 := ih
      omega

lemma pred_pow_mod_two_of_even {p e : ℕ} (hodd : Odd p) :
    (p ^ e + 1) % 2 = 0 := by
  have hpmod : p % 2 = 1 := Nat.odd_iff.mp hodd
  rw [Nat.add_mod, Nat.pow_mod, hpmod]
  simp

lemma padic_two_sigma_eq_zero_of_even {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : Even e) :
    padicValNat 2 (ArithmeticFunction.sigma 1 (p ^ e)) = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  intro hd
  have hz : ArithmeticFunction.sigma 1 (p ^ e) % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
  rw [sigma_mod_two_of_even hp hodd he] at hz
  norm_num at hz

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
  have hmod : (p ^ e + 1) % 2 = 0 := pred_pow_mod_two_of_even hodd
  have hpe4 : p ^ e % 4 = 1 := pow_even_mod_four hodd he
  have h4 : (p ^ e + 1) % 4 ≠ 0 := by
    rw [Nat.add_mod, hpe4]
    norm_num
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



private lemma odd_of_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Odd p := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  exact ⟨k, hk⟩

private lemma v2_two_add_one_zero {a : ℕ} (ha : 1 ≤ a) : padicValNat 2 (2 ^ a + 1) = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  intro hd
  have hodd : Odd (2 ^ a + 1) := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    have h2 : (2 : ℕ) ∣ 2 ^ (a + 1) := dvd_pow_self 2 (by omega)
    obtain ⟨k, hk⟩ := h2
    exact ⟨k, by omega⟩
  exact (Nat.not_even_iff_odd.mpr hodd) (Nat.even_iff.mpr (Nat.mod_eq_zero_of_dvd hd))

private lemma v2_sigma_two_pow_zero (a : ℕ) : padicValNat 2 (σ 1 (2 ^ a)) = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  intro hd
  have hodd : Odd (σ 1 (2 ^ a)) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
    have h1 : (∑ i ∈ Finset.range (a + 1), (2 : ℕ) ^ i) % 2 = 1 := by
      rw [Finset.sum_range_succ']
      have heven : 2 ∣ ∑ i ∈ Finset.range a, (2 : ℕ) ^ (i + 1) := by
        apply Finset.dvd_sum
        intro i hi
        exact dvd_pow_self 2 (by omega)
      obtain ⟨k, hk⟩ := heven
      simp [hk]
    exact Nat.odd_iff.mpr h1
  exact (Nat.not_even_iff_odd.mpr hodd) (Nat.even_iff.mpr (Nat.mod_eq_zero_of_dvd hd))

private lemma val_sigma_odd {p e : ℕ} (hp : p.Prime) (hpo : Odd p) (he : Odd e) :
    padicValNat 2 (σ 1 (p ^ e)) + 1 =
      padicValNat 2 (p + 1) + padicValNat 2 (e + 1) := by
  have hU := padic_two_add_one_eq_of_odd_aux (p := p) (t := padicValNat 2 (p + 1))
    (e := e) hp hpo rfl he
  have hS := sigma_val_identity_aux (p := p) (e := e)
    (t := padicValNat 2 (p + 1)) hp hpo rfl he
  rw [hU] at hS
  exact hS

/-- Mixed parity case with `v2(c+1)=3` and `4 ∣ b`. -/
def H1 : Prop := ∀ a b c q r : ℕ, q.Prime → r.Prime → 5 ≤ q → 5 ≤ r → q ≠ r → 2 ≤ a → 2 ≤ b →
  3 ≤ c → Even b → Odd c → padicValNat 2 (c + 1) = 3 → (∃ k, b = 4 * k) →
  σ 1 (2^a) * σ 1 (q^b) * σ 1 (r^c) ≠ 2 * ((2^a+1) * (q^b+1) * (r^c+1))

/-- Mixed parity case with `v2(c+1)=3` and `b ≡ 2 (mod 4)`. -/
def H2 : Prop := ∀ a b c q r : ℕ, q.Prime → r.Prime → 5 ≤ q → 5 ≤ r → q ≠ r → 2 ≤ a → 2 ≤ b →
  3 ≤ c → Even b → Odd c → padicValNat 2 (c + 1) = 3 → (∃ k, b = 4 * k + 2) →
  σ 1 (2^a) * σ 1 (q^b) * σ 1 (r^c) ≠ 2 * ((2^a+1) * (q^b+1) * (r^c+1))

theorem main : H1 → H2 → OMA.R_OeisA63880_unique_primitive_108_R1_H1_R1.H2 := by
  intro hA hB a b c q r hq hr hq5 hr5 hqr ha hb hc hbeven hcodd heq
  have hqodd : Odd q := odd_of_prime_ge_five hq hq5
  have hrodd : Odd r := odd_of_prime_ge_five hr hr5
  have hSq0 : padicValNat 2 (σ 1 (q ^ b)) = 0 :=
    padic_two_sigma_eq_zero_of_even hq hqodd hbeven
  have hUq1 : padicValNat 2 (q ^ b + 1) = 1 :=
    padic_two_pow_add_one_eq_one_of_even hqodd hbeven
  have hSr : padicValNat 2 (σ 1 (r ^ c)) + 1 =
      padicValNat 2 (r + 1) + padicValNat 2 (c + 1) :=
    val_sigma_odd hr hrodd hcodd
  have hUr : padicValNat 2 (r ^ c + 1) = padicValNat 2 (r + 1) :=
    padic_two_add_one_eq_of_odd_aux (p := r) (t := padicValNat 2 (r + 1))
      (e := c) hr hrodd rfl hcodd
  have hs2 : padicValNat 2 (σ 1 (2 ^ a)) = 0 := v2_sigma_two_pow_zero a
  have ht2 : padicValNat 2 (2 ^ a + 1) = 0 := v2_two_add_one_zero (by omega : 1 ≤ a)
  have hval := congrArg (padicValNat 2) heq
  have hσq0 : σ 1 (q ^ b) ≠ 0 :=
    (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hq.ne_zero)).ne'
  have hσr0 : σ 1 (r ^ c) ≠ 0 :=
    (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hr.ne_zero)).ne'
  have hσ20 : σ 1 (2 ^ a) ≠ 0 :=
    (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ Nat.prime_two.ne_zero)).ne'
  have hqU0 : q ^ b + 1 ≠ 0 := Nat.succ_ne_zero _
  have hrU0 : r ^ c + 1 ≠ 0 := Nat.succ_ne_zero _
  have h2U0 : 2 ^ a + 1 ≠ 0 := Nat.succ_ne_zero _
  have htw0 : (2 : ℕ) ≠ 0 := by norm_num
  have hUq0 : (2^a + 1) * (q ^ b + 1) ≠ 0 := mul_ne_zero h2U0 hqU0
  have hRprod0 : (2^a + 1) * (q ^ b + 1) * (r ^ c + 1) ≠ 0 :=
    mul_ne_zero hUq0 hrU0
  rw [padicValNat.mul (mul_ne_zero hσ20 hσq0) hσr0,
    padicValNat.mul hσ20 hσq0,
    padicValNat.mul htw0 hRprod0,
    padicValNat.mul hUq0 hrU0,
    padicValNat.mul h2U0 hqU0] at hval
  rw [padicValNat_self] at hval
  have hc3 : padicValNat 2 (c + 1) = 3 := by omega
  have hbeven' := hbeven
  rcases hbeven' with ⟨k, hk⟩
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hbform : ∃ m, b = 4 * m := ⟨m, by omega⟩
    exact hA a b c q r hq hr hq5 hr5 hqr ha hb hc hbeven hcodd hc3 hbform heq
  · have hbform : ∃ m, b = 4 * m + 2 := ⟨m, by omega⟩
    exact hB a b c q r hq hr hq5 hr5 hqr ha hb hc hbeven hcodd hc3 hbform heq

end OMA.R_OeisA63880_unique_primitive_108_R1_H1_R1_H2_R1
