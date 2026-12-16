import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H2_R2
import Mathlib

open OeisA63880
open scoped ArithmeticFunction.sigma

-- Reduction OeisA63880.mod_216_of_a.R1.H2.R2.H1.R1
-- All-odd exponents satisfy sum_p (v2(e_p+1)-1) = 1, so exactly one v2 is 2 and all others are 1.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H2_R2_H1_R1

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

private lemma padicValNat_prod_finset {α : Type*} (s : Finset α) (f : α → ℕ)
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

private lemma exists_unique_unit_val {s : Finset ℕ} {f : ℕ → ℕ}
    (hpos : ∀ p ∈ s, 1 ≤ f p) (hsum : ∑ p ∈ s, f p = s.card + 1) :
    ∃ p ∈ s, f p = 2 ∧ ∀ q ∈ s, q ≠ p → f q = 1 := by
  classical
  have hsome : ∃ p ∈ s, 1 < f p := by
    by_contra h
    push_neg at h
    have hall : ∀ p ∈ s, f p = 1 := fun p hp => by
      have h1 := h p hp
      have h2 := hpos p hp
      omega
    have hs : ∑ p ∈ s, f p = s.card := by
      rw [Finset.sum_congr rfl (fun p hp => hall p hp), Finset.sum_const]
      simp
    omega
  obtain ⟨p, hp, hfp2⟩ := hsome
  have hother : ∀ q ∈ s, q ≠ p → f q = 1 := by
    intro q hq hqp
    by_contra hne
    have hq2 : 2 ≤ f q := by
      have hq1 := hpos q hq
      omega
    have hqm : q ∈ s.erase p := Finset.mem_erase.mpr ⟨hqp, hq⟩
    have hsplit : ∑ x ∈ s, f x = f p + f q +
        ∑ x ∈ (s.erase p).erase q, f x := by
      rw [← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ hqm]
      ring
    have hcard : ((s.erase p).erase q).card = s.card - 2 := by
      rw [Finset.card_erase_of_mem hqm, Finset.card_erase_of_mem hp]
      omega
    have hrem : ∀ x ∈ (s.erase p).erase q, 1 ≤ f x := by
      intro x hx
      exact hpos x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
    have hsum_rem : ((s.erase p).erase q).card ≤
        ∑ x ∈ (s.erase p).erase q, f x := by
      calc ((s.erase p).erase q).card =
            ∑ _x ∈ (s.erase p).erase q, 1 := by simp
        _ ≤ ∑ x ∈ (s.erase p).erase q, f x := Finset.sum_le_sum hrem
    have hcardle : 2 ≤ s.card := by
      have := Finset.card_pos.mpr ⟨p, hp⟩
      omega
    omega
  have hpval : f p = 2 := by
    have hsum_other : ∑ x ∈ s, f x = f p + ∑ x ∈ s.erase p, f x :=
      (Finset.add_sum_erase s f hp).symm
    have herase : ∑ x ∈ s.erase p, f x = s.card - 1 := by
      have hcard : (s.erase p).card = s.card - 1 := by
        rw [Finset.card_erase_of_mem hp]
      calc ∑ x ∈ s.erase p, f x = ∑ _x ∈ s.erase p, 1 := by
            apply Finset.sum_congr rfl
            intro x hx
            exact hother x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
        _ = (s.erase p).card := by simp
        _ = s.card - 1 := hcard
    have hcardpos : 1 ≤ s.card := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  exact ⟨p, hp, hpval, hother⟩

/-- Card two case with the forced valuation pattern. -/
def H1 : Prop := ∀ (s : Finset ℕ) (e : ℕ → ℕ) (k : ℕ),
  4 ≤ k → s.card = 2 →
  (∀ p ∈ s, p.Prime ∧ Odd p ∧ 2 ^ k - 1 ≤ 3 * p ∧ 3 ≤ e p ∧ Odd (e p)) →
  (∃ p ∈ s, padicValNat 2 (e p + 1) = 2 ∧ ∀ q ∈ s, q ≠ p → padicValNat 2 (e q + 1) = 1) →
  (2 ^ k - 1) * (∏ p ∈ s, ∑ i ∈ Finset.range (e p + 1), p ^ i) ≠
    (2 ^ k + 2) * ∏ p ∈ s, (p ^ e p + 1)

/-- Card at least three case with the forced valuation pattern. -/
def H2 : Prop := ∀ (s : Finset ℕ) (e : ℕ → ℕ) (k : ℕ),
  4 ≤ k → 3 ≤ s.card →
  (∀ p ∈ s, p.Prime ∧ Odd p ∧ 2 ^ k - 1 ≤ 3 * p ∧ 3 ≤ e p ∧ Odd (e p)) →
  (∃ p ∈ s, padicValNat 2 (e p + 1) = 2 ∧ ∀ q ∈ s, q ≠ p → padicValNat 2 (e q + 1) = 1) →
  (2 ^ k - 1) * (∏ p ∈ s, ∑ i ∈ Finset.range (e p + 1), p ^ i) ≠
    (2 ^ k + 2) * ∏ p ∈ s, (p ^ e p + 1)

theorem main : H1 → H2 → OMA.R_OeisA63880_mod_216_of_a_R1_H2_R2.H1 := by
  intro h2 h3 s e k hk hcard hprops heq
  have hval_even_odd : ∀ p ∈ s,
      padicValNat 2 (∑ i ∈ Finset.range (e p + 1), p ^ i) + 1 =
        padicValNat 2 (p ^ e p + 1) + padicValNat 2 (e p + 1) := by
    intro p hp
    have hpp := (hprops p hp).1
    have hpo := (hprops p hp).2.1
    have heo := (hprops p hp).2.2.2.2
    have hS := sigma_val_identity_aux (p := p) (e := e p) (t := padicValNat 2 (p + 1))
      hpp hpo rfl heo
    rw [← ArithmeticFunction.sigma_one_apply_prime_pow hpp]
    exact hS
  have hGpos : ∀ p ∈ s, (∑ i ∈ Finset.range (e p + 1), p ^ i) ≠ 0 := by
    intro p hp
    have hpp := (hprops p hp).1
    have hpos : 0 < ∑ i ∈ Finset.range (e p + 1), p ^ i := by
      apply Finset.sum_pos
      · intro i hi
        exact pow_pos hpp.pos i
      · exact ⟨0, Finset.mem_range.mpr (by omega)⟩
    exact hpos.ne'
  have hUpos : ∀ p ∈ s, p ^ e p + 1 ≠ 0 := fun p hp => Nat.succ_ne_zero _
  have hprodG0 : (∏ p ∈ s, ∑ i ∈ Finset.range (e p + 1), p ^ i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hGpos
  have hprodU0 : (∏ p ∈ s, (p ^ e p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hUpos
  have hM0 : (2^k - 1) ≠ 0 := by
    have hk1 : 1 ≤ k := by omega
    have : 2 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hk1
      norm_num at this
      exact this
    omega
  have hN0 : (2 ^ k + 2) ≠ 0 := by positivity
  have hval := congrArg (padicValNat 2) heq
  rw [padicValNat.mul hM0 hprodG0, padicValNat.mul hN0 hprodU0,
    v2_two_pow_sub_one_zero (by omega), v2_two_pow_add_two_eq_one hk,
    padicValNat_prod_finset s _ hGpos, padicValNat_prod_finset s _ hUpos] at hval
  have hsum_global : ∑ p ∈ s,
      padicValNat 2 (∑ i ∈ Finset.range (e p + 1), p ^ i) =
      1 + ∑ p ∈ s, padicValNat 2 (p ^ e p + 1) := by
    omega
  have hsumloc : ∑ p ∈ s,
      (padicValNat 2 (∑ i ∈ Finset.range (e p + 1), p ^ i) + 1) =
      ∑ p ∈ s, (padicValNat 2 (p ^ e p + 1) + padicValNat 2 (e p + 1)) := by
    apply Finset.sum_congr rfl
    intro p hp
    exact hval_even_odd p hp
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.sum_add_distrib] at hsumloc
  have hsum_r : ∑ p ∈ s, padicValNat 2 (e p + 1) = s.card + 1 := by omega
  have hpos_r : ∀ p ∈ s, 1 ≤ padicValNat 2 (e p + 1) := by
    intro p hp
    have heo := (hprops p hp).2.2.2.2
    have hdvd : 2 ∣ e p + 1 := by
      obtain ⟨j, hj⟩ := heo
      exact ⟨j + 1, by omega⟩
    have h := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp hdvd
    simpa [Nat.factorization_def (e p + 1) Nat.prime_two] using h
  obtain ⟨p0, hp0, hval2, hothers⟩ := exists_unique_unit_val hpos_r hsum_r
  have hpattern : ∃ p ∈ s, padicValNat 2 (e p + 1) = 2 ∧
      ∀ q ∈ s, q ≠ p → padicValNat 2 (e q + 1) = 1 :=
    ⟨p0, hp0, hval2, hothers⟩
  by_cases hc2 : s.card = 2
  · exact h2 s e k hk hc2 hprops hpattern heq
  · have hge3 : 3 ≤ s.card := by omega
    exact h3 s e k hk hge3 hprops hpattern heq

end OMA.R_OeisA63880_mod_216_of_a_R1_H2_R2_H1_R1
