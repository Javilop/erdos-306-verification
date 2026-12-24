/-
The two catalogue goals are from the Formal Conjectures Authors (2025),
Apache-2.0. See LICENSE-Apache-2.0. The input formalization is Linmiao Xu's.
The new deductions use the prime-avoidance lemma in that project and follow
the dilution method of Shisheng Li. See README.md for provenance.
-/
import Solution

open ArithmeticFunction
open scoped omega Omega

namespace Review306

theorem erdos_306 : ∀ (q : ℚ), 0 < q → Squarefree q.den →
    ∃ k : ℕ, ∃ (n : Fin (k + 1) → ℕ), n 0 = 1 ∧ StrictMono n ∧
    (∀ i ∈ Finset.Icc 1 (Fin.last k), ω (n i) = 2 ∧ Ω (n i) = 2) ∧
    q = ∑ i ∈ Finset.Icc 1 (Fin.last k), (1 : ℚ) / (n i) := by
  exact Erdos306.Palomar.erdos_306_formal_conjectures

theorem erdos_306.variants.integer_three_primes (m : ℕ) (h : 0 < m) :
    ∃ k > (0 : ℕ), ∃ (n : Fin (k + 1) → ℕ), n 0 = 1 ∧
    ∀ i, (hik : i < k) → n ⟨i, by omega⟩ < n ⟨(i + 1), by omega⟩ ∧
    (∀ i ∈ Finset.Icc 1 (Fin.last k), ω (n i) = 3 ∧ Ω (n i) = 3) ∧
    m = ∑ i ∈ Finset.Icc 1 (Fin.last k), (1 : ℚ) / (n i) := by
  exact Erdos306.Palomar.erdos_306_variants_integer_three_primes m h

/-- Sums with squarefree reduced denominators again have squarefree denominator. -/
theorem squarefree_sum {ι : Type*} (F : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ F, Squarefree (f i).den) :
    Squarefree (∑ i ∈ F, f i).den := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    rw [Finset.sum_insert ha]
    have h₁ := h a (Finset.mem_insert_self _ _)
    have h₂ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    apply Squarefree.squarefree_of_dvd (Rat.add_den_dvd_lcm _ _)
    apply (Nat.squarefree_iff_factorization_le_one (Nat.lcm_ne_zero h₁.ne_zero h₂.ne_zero)).mpr
    intro p
    rw [Nat.factorization_lcm h₁.ne_zero h₂.ne_zero]
    exact max_le (h₁.natFactorization_le_one p) (h₂.natFactorization_le_one p)

/-- The squarefree condition is also necessary, for either number of distinct primes. -/
theorem necessary {ι : Type*} (F : Finset ι) (n : ι → ℕ) (r : ℕ) (hr : 0 < r)
    (h : ∀ i ∈ F, ω (n i) = r ∧ Ω (n i) = r) :
    Squarefree (∑ i ∈ F, (1 : ℚ) / (n i)).den := by
  apply squarefree_sum
  intro i hi
  obtain ⟨hω, hΩ⟩ := h i hi
  have hn : n i ≠ 0 := by
    intro he
    rw [he] at hω
    exact hr.ne (by simpa using hω)
  rw [one_div, Rat.inv_natCast_den, ite_eq_right hn]
  exact (cardDistinctFactors_eq_cardFactors_iff_squarefree hn).mp (hω.trans hΩ.symm)

/-- Classify all rationals at the exact indexed type, including positivity. -/
theorem two_iff (q : ℚ) :
    (0 < q ∧ Squarefree q.den) ↔
    ∃ k : ℕ, ∃ (n : Fin (k + 1) → ℕ), n 0 = 1 ∧ StrictMono n ∧
      (∀ i ∈ Finset.Icc 1 (Fin.last k), ω (n i) = 2 ∧ Ω (n i) = 2) ∧
      q = ∑ i ∈ Finset.Icc 1 (Fin.last k), (1 : ℚ) / (n i) := by
  constructor
  · exact fun h => erdos_306 q h.1 h.2
  rintro ⟨k, n, h0, hm, hf, rfl⟩
  refine ⟨?_, necessary _ n 2 (by decide) hf⟩
  apply Finset.sum_pos
  · intro i _
    have hi : 0 < n i := lt_of_lt_of_le (by rw [h0]; decide) (hm.monotone (Fin.zero_le i))
    positivity
  · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Fin.le_last _⟩⟩

/-- The extra prime w must occur, and every prime occurs with exponent one. -/
def triple (w n : ℕ) : Prop := w ∣ n ∧ ω n = 3 ∧ Ω n = 3 ∧ 1 < n

/-- Realize a small rational divided by w, above any lower cutoff. -/
theorem small_above (t : ℚ) (w : ℕ) (ht : 0 < t) (hsmall : t ≤ 1 / 400)
    (hs : Squarefree t.den) (hw : w.Prime) (hw3 : 3 ≤ w) (havoid : ¬ w ∣ t.den)
    (M : ℕ) :
    ∃ F : Finset ℕ, (∀ n ∈ F, M < n ∧ triple w n) ∧
      ∑ n ∈ F, (1 : ℚ) / n = t / w := by
  obtain ⟨y₀, hy₀⟩ := Erdos306.thm_small_avoiding_prime t w ht hsmall hs hw hw3 havoid
  let y := y₀ + M + 2
  obtain ⟨S, hS, hsum⟩ := hy₀ y (by dsimp [y]; omega)
  have hy : 2 ≤ y := by dsimp [y]; omega
  have hsep : 2 * y ^ 2 < y ^ 8 := by
    have hh : 2 < y ^ 6 := lt_of_lt_of_le (by decide : 2 < 2 ^ 6) (Nat.pow_le_pow_left hy 6)
    calc
      _ < y ^ 6 * y ^ 2 := mul_lt_mul_of_pos_right hh (by positivity)
      _ = _ := by ring
  have hpair (p : ℕ × ℕ) (hp : p ∈ S) : p.1 < p.2 :=
    (hS p hp).2.2.1.trans_lt (hsep.trans (hS p hp).2.2.2.1)
  let f := fun p : ℕ × ℕ => w * (p.1 * p.2)
  have hinj : Set.InjOn f S := by
    intro p hp r hr he
    have he' : p.1 * p.2 = r.1 * r.2 := Nat.eq_of_mul_eq_mul_left hw.pos he
    have hh := Erdos306.Representation.prime_pair_product_injective p.1 p.2 r.1 r.2
      (hS p hp).1 (hS p hp).2.1 (hS r hr).1 (hS r hr).2.1 (hpair p hp) (hpair r hr) he'
    exact Prod.ext hh.1 hh.2
  refine ⟨S.image f, ?_, ?_⟩
  · intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hv, hu, _, hl, _, h₁, h₂⟩ := hS p hp
    have hlow : M < y := by dsimp [y]; omega
    refine ⟨?_, dvd_mul_right _ _, Erdos306.omega_Omega_eq_three_of_three_distinct_primes
      hw hv hu h₁ h₂ (hpair p hp).ne⟩
    exact ((hlow.trans_le (Nat.le_self_pow (by decide : 8 ≠ 0) y)).trans hl).trans_le
      ((Nat.le_mul_of_pos_left _ hv.pos).trans (Nat.le_mul_of_pos_left _ hw.pos))
  · rw [Finset.sum_image hinj, ← hsum, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [f]
    rw [Nat.cast_mul, Nat.cast_mul, div_mul_eq_div_div_swap]

/-- Repeatedly represent the same amount, taking disjoint unions above prior maxima. -/
theorem repeat_above (w M : ℕ) (x : ℚ)
    (h : ∀ B : ℕ, ∃ F : Finset ℕ, (∀ n ∈ F, B < n ∧ triple w n) ∧
      ∑ n ∈ F, (1 : ℚ) / n = x) (j : ℕ) :
    ∃ F : Finset ℕ, (∀ n ∈ F, M < n ∧ triple w n) ∧
      ∑ n ∈ F, (1 : ℚ) / n = j * x := by
  induction j with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨F, hF, hsF⟩ := ih
    obtain ⟨G, hG, hsG⟩ := h (max M (F.sup id))
    have hd : Disjoint F G := Finset.disjoint_left.mpr fun n hn hn' =>
      (not_lt_of_ge (Finset.le_sup (f := id) hn : n ≤ F.sup id))
        ((le_max_right M _).trans_lt (hG n hn').1)
    refine ⟨F ∪ G, ?_, ?_⟩
    · intro n hn
      rcases Finset.mem_union.mp hn with h₁ | h₂
      · exact hF n h₁
      · exact ⟨(le_max_left _ _).trans_lt (hG n h₂).1, (hG n h₂).2⟩
    · rw [Finset.sum_union hd, hsF, hsG, Nat.cast_succ, add_mul, one_mul]

/-- Every admissible rational admits three-prime representations with prescribed
common odd prime w outside its reduced denominator and arbitrarily large terms. -/
theorem three_above (q : ℚ) (hq : 0 < q) (hs : Squarefree q.den)
    (w : ℕ) (hw : w.Prime) (hw3 : 3 ≤ w) (hq' : ¬ w ∣ q.den) (M : ℕ) :
    ∃ F : Finset ℕ, (∀ n ∈ F, M < n ∧ triple w n) ∧
      ∑ n ∈ F, (1 : ℚ) / n = q := by
  obtain ⟨B, hB⟩ := exists_nat_gt (400 * (w : ℚ) * q)
  obtain ⟨p, hpl, hp⟩ := Nat.exists_infinite_primes (B + q.den + w + 1)
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hw0 : (0 : ℚ) < w := by exact_mod_cast hw.pos
  let t := (w : ℚ) * q * (p : ℚ)⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t ≤ 1 / 400 := by
    have hBp : (B : ℚ) ≤ p := by exact_mod_cast (show B ≤ p by omega)
    dsimp [t]
    rw [← div_eq_mul_inv, div_le_iff₀ hp0]
    linarith
  have hdiv : t.den ∣ q.den * p := by
    have hd := Rat.mul_den_dvd ((w : ℚ) * q) ((p : ℚ)⁻¹)
    rw [Rat.inv_natCast_den, ite_eq_right hp.ne_zero] at hd
    exact hd.trans (mul_dvd_mul_right (by simpa using Rat.mul_den_dvd (w : ℚ) q) p)
  have hcop : Nat.Coprime q.den p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact fun h => (not_le_of_gt (by omega : q.den < p)) (Nat.le_of_dvd q.den_pos h)
  have hs' : Squarefree t.den := Squarefree.squarefree_of_dvd hdiv
    ((Nat.squarefree_mul hcop).mpr ⟨hs, hp.squarefree⟩)
  have hav : ¬ w ∣ t.den := by
    intro hd
    have hwp := (hw.dvd_mul.mp (hd.trans hdiv)).resolve_left hq'
    exact (by omega : w ≠ p) ((Nat.prime_dvd_prime_iff_eq hw hp).mp hwp)
  obtain ⟨F, hF, he⟩ := repeat_above w M (t / w)
    (small_above t w ht ht' hs' hw hw3 hav) p
  refine ⟨F, hF, ?_⟩
  rw [he]
  dsimp [t]
  field_simp

/-- The two- and three-prime versions characterize the same positive rationals. -/
theorem three_iff (q : ℚ) (hq : 0 < q) :
    Squarefree q.den ↔ ∀ M : ℕ, ∃ w : ℕ, w.Prime ∧ M < w ∧
      ∃ F : Finset ℕ, (∀ n ∈ F, M < n ∧ triple w n) ∧
        ∑ n ∈ F, (1 : ℚ) / n = q := by
  constructor
  · intro hs M
    obtain ⟨w, hwL, hw⟩ := Nat.exists_infinite_primes (M + q.den + 3)
    have hq' : ¬ w ∣ q.den :=
      fun h => (not_le_of_gt (by omega : q.den < w)) (Nat.le_of_dvd q.den_pos h)
    exact ⟨w, hw, by omega, three_above q hq hs w hw (by omega) hq' M⟩
  · intro h
    obtain ⟨w, _, _, F, hF, rfl⟩ := h 0
    exact necessary F id 3 (by decide) fun i hi => ⟨(hF i hi).2.2.1, (hF i hi).2.2.2.1⟩

example : True := by
  fail_if_success
    have _changed : ∀ (q : ℚ), 0 ≤ q → Squarefree q.den →
      ∃ k : ℕ, ∃ (n : Fin (k + 1) → ℕ), n 0 = 1 ∧ StrictMono n ∧
        (∀ i ∈ Finset.Icc 1 (Fin.last k), ω (n i) = 2 ∧ Ω (n i) = 2) ∧
        q = ∑ i ∈ Finset.Icc 1 (Fin.last k), (1 : ℚ) / (n i) := erdos_306
  fail_if_success
    have _changed : ∀ (m : ℕ), 0 < m →
      ∃ k > (0 : ℕ), ∃ (n : Fin (k + 1) → ℕ), n 0 = 1 ∧
      ∀ i, (hik : i < k) → n ⟨i, by omega⟩ < n ⟨(i + 1), by omega⟩ ∧
      (∀ i ∈ Finset.Icc 1 (Fin.last k), ω (n i) = 3 ∧ Ω (n i) = 4) ∧
      m = ∑ i ∈ Finset.Icc 1 (Fin.last k), (1 : ℚ) / (n i) := erdos_306.variants.integer_three_primes
  fail_if_success
    have _changed : ∀ q : ℚ, 0 < q → Squarefree q.den → ∀ w : ℕ,
      w.Prime → 2 ≤ w → (¬ w ∣ q.den) → ∀ M : ℕ,
      ∃ F : Finset ℕ, (∀ n ∈ F, M < n ∧ triple w n) ∧
        ∑ n ∈ F, (1 : ℚ) / n = q := three_above
  trivial

end Review306

#print axioms Erdos306.Palomar.erdos_306
#print axioms Erdos306.Palomar.erdos_306_formal_conjectures
#print axioms Erdos306.Palomar.erdos_306_variants_integer_three_primes
#print axioms Erdos306.Palomar.erdos_306_finset_omega_Omega
#print axioms Erdos306.Palomar.integer_three_primes_finset
#print axioms Erdos306.Palomar.exists_semiprime_set_sum_eq_one_iff_ten_le
#print axioms Erdos306.Palomar.semiprime_set_card_ge_fifty_eight_of_sum_eq_one
#print axioms Erdos306.Palomar.semiprime_set_card_ge_fifty_nine_of_sum_eq_one
#print axioms Erdos306.Palomar.semiprime_set_card_ge_sixty_of_sum_eq_one
#print axioms Erdos306.Palomar.semiprime_set_card_ge_sixty_one_of_sum_eq_one
#print axioms Erdos306.Palomar.semiprime_set_card_ge_sixty_three_of_odd_card_of_sum_eq_one
#print axioms Erdos306.Palomar.prime_edges_card_ge_fifty_nine_of_sum_eq_one
#print axioms Erdos306.Palomar.prime_edges_card_ge_sixty_one_of_sum_eq_one
#print axioms Erdos306.Palomar.sum_graphNeighbors_two_add_two_mul_card_mod_four_eq_two
#print axioms Erdos306.Palomar.even_card_iff_sum_graphNeighbors_two_mod_four_eq_two
#print axioms Erdos306.Palomar.odd_card_iff_four_dvd_sum_graphNeighbors_two
#print axioms Erdos306.Palomar.prime_edges_card_ge_sixty_three_of_odd_card_of_sum_eq_one
#print axioms Erdos306.Palomar.witnessEdges71Cell111_valid_and_sum_eq_one
#print axioms Erdos306.Palomar.witnessEdges72Cell111_valid_and_sum_eq_one
#print axioms Erdos306.Palomar.witnessEdges73Cell111_valid_and_sum_eq_one
#print axioms Erdos306.Representation.prime_pair_product_injective
#print axioms Erdos306.omega_Omega_eq_three_of_three_distinct_primes
#print axioms Erdos306.thm_small_avoiding_prime
#print axioms Review306.erdos_306
#print axioms Review306.erdos_306.variants.integer_three_primes
#print axioms Review306.squarefree_sum
#print axioms Review306.necessary
#print axioms Review306.two_iff
#print axioms Review306.small_above
#print axioms Review306.repeat_above
#print axioms Review306.three_above
#print axioms Review306.three_iff
