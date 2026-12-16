import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H2_R2
import Mathlib

open OeisA63880
open scoped ArithmeticFunction.sigma

-- Reduction OeisA63880.mod_216_of_a.R1.H2.R2.H2.R1
-- Mixed-parity case: the same 2-adic balance forces sum (odd e => v2(e+1)) = card+1.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H2_R2_H2_R1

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

private lemma v2_two_pow_sub_one_zero {k : ℕ} (hk : 1 ≤ k) :
    padicValNat 2 (2 ^ k - 1) = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  intro hd
  obtain ⟨m, hm⟩ := hd
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hp : (2 : ℕ) ^ (k' + 1) = 2 * 2 ^ k' := by rw [pow_succ, mul_comm]
  have hpos : 0 < (2 : ℕ) ^ (k' + 1) := by positivity
  have : 2 ^ (k' + 1) - 1 = 2 * m := hm
  omega

private lemma v2_two_pow_add_two_eq_one {k : ℕ} (hk : 4 ≤ k) :
    padicValNat 2 (2 ^ k + 2) = 1 := by
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  subst k
  have hk'3 : 3 ≤ k' := by omega
  have hrewrite : 2 ^ (k' + 1) + 2 = 2 * (2 ^ k' + 1) := by
    rw [pow_succ']; ring
  rw [hrewrite, padicValNat.mul (by norm_num : (2 : ℕ) ≠ 0) (Nat.succ_ne_zero _)]
  rw [padicValNat_self]
  have hodd : Odd (2 ^ k' + 1) := by
    have hdvd : (2 : ℕ) ∣ 2 ^ k' := dvd_pow_self 2 (by omega)
    obtain ⟨m, hm⟩ := hdvd
    exact ⟨m, by omega⟩
  have hzero : padicValNat 2 (2 ^ k' + 1) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    exact (Nat.not_even_iff_odd.mpr hodd) (Nat.even_iff.mpr (Nat.mod_eq_zero_of_dvd hd))
  rw [hzero, add_zero]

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



private lemma v2_sum_odd_exp_identity {s : Finset ℕ} {e : ℕ → ℕ} {k : ℕ}
    (hk : 4 ≤ k)
    (hprops : ∀ p ∈ s, p.Prime ∧ Odd p ∧ 2 ^ k - 1 ≤ 3 * p ∧ 2 ≤ e p)
    (heq : (2 ^ k - 1) * (∏ p ∈ s, ∑ i ∈ Finset.range (e p + 1), p ^ i) =
      (2 ^ k + 2) * ∏ p ∈ s, (p ^ e p + 1)) :
    ∑ p ∈ s, (if Odd (e p) then padicValNat 2 (e p + 1) else 0) = s.card + 1 := by
  have hG0 : ∀ p ∈ s, (∑ i ∈ Finset.range (e p + 1), p ^ i) ≠ 0 := by
    intro p hp
    have hpp := (hprops p hp).1
    have hpos : 0 < ∑ i ∈ Finset.range (e p + 1), p ^ i := by
      apply Finset.sum_pos
      · intro i hi
        exact pow_pos hpp.pos i
      · exact ⟨0, Finset.mem_range.mpr (by omega)⟩
    exact hpos.ne'
  have hU0 : ∀ p ∈ s, p ^ e p + 1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
  have hM0 : (2^k - 1) ≠ 0 := by
    have hk1 : 1 ≤ k := by omega
    have : 2 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hk1
      norm_num at this; exact this
    omega
  have hN0 : (2 ^ k + 2) ≠ 0 := by positivity
  have hprodG0 : (∏ p ∈ s, ∑ i ∈ Finset.range (e p + 1), p ^ i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hG0
  have hprodU0 : (∏ p ∈ s, (p ^ e p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hU0
  have hval := congrArg (padicValNat 2) heq
  rw [padicValNat.mul hM0 hprodG0, padicValNat.mul hN0 hprodU0,
    v2_two_pow_sub_one_zero (by omega), v2_two_pow_add_two_eq_one hk,
    padicValNat_prod_finset s _ hG0, padicValNat_prod_finset s _ hU0] at hval
  have hsum_global : ∑ p ∈ s,
      padicValNat 2 (∑ i ∈ Finset.range (e p + 1), p ^ i) =
      1 + ∑ p ∈ s, padicValNat 2 (p ^ e p + 1) := by omega
  have hsum_local : ∑ p ∈ s,
      (padicValNat 2 (∑ i ∈ Finset.range (e p + 1), p ^ i) + 1) =
      ∑ p ∈ s, (padicValNat 2 (p ^ e p + 1) +
        (if Odd (e p) then padicValNat 2 (e p + 1) else 0)) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpp := (hprops p hp).1
    have hpo := (hprops p hp).2.1
    by_cases hpe : Odd (e p)
    · have hS := sigma_val_identity_aux (p := p) (e := e p) (t := padicValNat 2 (p + 1))
        hpp hpo rfl hpe
      rw [← ArithmeticFunction.sigma_one_apply_prime_pow hpp]
      simpa [hpe] using hS
    · have heven : Even (e p) := Nat.not_odd_iff_even.mp hpe
      have hS0 := padic_two_sigma_eq_zero_of_even hpp hpo heven
      have hU1 := padic_two_pow_add_one_eq_one_of_even (p := p) (e := e p) hpo heven
      have hG_eq : (∑ i ∈ Finset.range (e p + 1), p ^ i) = σ 1 (p ^ e p) :=
        (ArithmeticFunction.sigma_one_apply_prime_pow hpp).symm
      simp [hpe, hG_eq, hS0, hU1]
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.sum_add_distrib] at hsum_local
  omega

private lemma even_filter_card_pos {s : Finset ℕ} {e : ℕ → ℕ}
    (h : ∃ p ∈ s, Even (e p)) : 1 ≤ (s.filter (fun p => Even (e p))).card := by
  obtain ⟨p, hp, hpe⟩ := h
  have hm : p ∈ s.filter (fun p => Even (e p)) := Finset.mem_filter.mpr ⟨hp, hpe⟩
  exact Finset.card_pos.mpr ⟨p, hm⟩

/-- Exactly one even exponent, with the 2-adic sum identity. -/
def H1 : Prop := ∀ (s : Finset ℕ) (e : ℕ → ℕ) (k : ℕ),
  4 ≤ k →
  (∀ p ∈ s, p.Prime ∧ Odd p ∧ 2 ^ k - 1 ≤ 3 * p ∧ 2 ≤ e p) →
  (∃ p ∈ s, Even (e p)) → (∃ p ∈ s, Odd (e p)) →
  (∑ p ∈ s, (if Odd (e p) then padicValNat 2 (e p + 1) else 0) = s.card + 1) →
  (s.filter (fun p => Even (e p))).card = 1 →
  (2 ^ k - 1) * (∏ p ∈ s, ∑ i ∈ Finset.range (e p + 1), p ^ i) ≠
    (2 ^ k + 2) * ∏ p ∈ s, (p ^ e p + 1)

/-- At least two even exponents, with the 2-adic sum identity. -/
def H2 : Prop := ∀ (s : Finset ℕ) (e : ℕ → ℕ) (k : ℕ),
  4 ≤ k →
  (∀ p ∈ s, p.Prime ∧ Odd p ∧ 2 ^ k - 1 ≤ 3 * p ∧ 2 ≤ e p) →
  (∃ p ∈ s, Even (e p)) → (∃ p ∈ s, Odd (e p)) →
  (∑ p ∈ s, (if Odd (e p) then padicValNat 2 (e p + 1) else 0) = s.card + 1) →
  2 ≤ (s.filter (fun p => Even (e p))).card →
  (2 ^ k - 1) * (∏ p ∈ s, ∑ i ∈ Finset.range (e p + 1), p ^ i) ≠
    (2 ^ k + 2) * ∏ p ∈ s, (p ^ e p + 1)

theorem main : H1 → H2 → OMA.R_OeisA63880_mod_216_of_a_R1_H2_R2.H2 := by
  intro h1 h2 s e k hk hprops heven hodd heq
  have hval := v2_sum_odd_exp_identity hk hprops heq
  by_cases hc : (s.filter (fun p => Even (e p))).card = 1
  · exact h1 s e k hk hprops heven hodd hval hc heq
  · have hge2 : 2 ≤ (s.filter (fun p => Even (e p))).card := by
      have hpos := even_filter_card_pos heven
      omega
    exact h2 s e k hk hprops heven hodd hval hge2 heq

end OMA.R_OeisA63880_mod_216_of_a_R1_H2_R2_H2_R1
