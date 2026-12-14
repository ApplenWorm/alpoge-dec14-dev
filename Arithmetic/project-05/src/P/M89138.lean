module
public import P.M67005
public import P.M54861
public import P.M09350
public import P.M25951

@[expose] public section

namespace w387988

open w351061 Polynomial

def w799021 (c : ℕ) (g : ℕ → ℕ) : ℕ :=
  (w952632 c * ∑ k ∈ Finset.range (w952632 c), w851152 k (g k)) ^ w952632 c +
    w952632 c + ∑ k ∈ Finset.range (w952632 c), w851152 k (g k)

def w031043 (K : ℕ → ℕ → ℕ → ℕ) : ℕ := w799021 (K 30 (600 ^ 30) 1) (fun k => K k (k ^ k) 3)

private lemma w497241 (c : ℕ) : 1 ≤ w952632 c := by
  unfold w952632
  exact le_trans (by norm_num) ((le_max_right _ 64).trans (le_max_right _ _))

theorem w371803 {c c' : ℕ} {g g' : ℕ → ℕ} (hc : c ≤ c') (hg : ∀ k, g k ≤ g' k) :
    w799021 c g ≤ w799021 c' g' := by
  unfold w799021
  have hL : w952632 c ≤ w952632 c' := w622111 hc
  have w831488 : 1 ≤ w952632 c := w497241 c
  have hS : ∑ k ∈ Finset.range (w952632 c), w851152 k (g k) ≤
      ∑ k ∈ Finset.range (w952632 c'), w851152 k (g' k) :=
    (Finset.sum_le_sum fun k _ => w114591 k (hg k)).trans
      (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hL))
  set L := w952632 c
  set L' := w952632 c'
  set S := ∑ k ∈ Finset.range L, w851152 k (g k)
  set S' := ∑ k ∈ Finset.range L', w851152 k (g' k)
  have hP : (L * S) ^ L ≤ (L' * S') ^ L' := by
    rcases Nat.eq_zero_or_pos (L' * S') with h0 | h0
    · have : L * S = 0 := Nat.eq_zero_of_le_zero (h0 ▸ Nat.mul_le_mul hL hS)
      rw [this, zero_pow (by omega)]
      exact Nat.zero_le _
    · exact (Nat.pow_le_pow_left (Nat.mul_le_mul hL hS) L).trans (Nat.pow_le_pow_right h0 hL)
  omega

private lemma w696124 (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range m, f k = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + f y) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]

theorem w607248 {α : Type} [Primcodable α] {c : α → ℕ} {g : α → ℕ → ℕ}
    (hc : Computable c) (hg : Computable₂ g) : Computable fun x => w799021 (c x) (g x) := by
  have w081924 : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have w462571 : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hL : Computable fun x => w952632 (c x) := w840807.to_comp.comp hc
  have hB : Computable₂ fun (x : α) (p : ℕ × ℕ) => p.2 + w851152 p.1 (g x p.1) :=
    w081924.comp (Computable.snd.comp Computable.snd)
      (w738832.to_comp.comp (Computable.fst.comp Computable.snd)
        (hg.comp Computable.fst (Computable.fst.comp Computable.snd)))
  have hS : Computable fun x =>
      ∑ k ∈ Finset.range (w952632 (c x)), w851152 k (g x k) := by
    refine (Computable.nat_rec hL (Computable.const 0) hB).of_eq fun x => ?_
    rw [w696124]
  unfold w799021
  exact w081924.comp (w081924.comp (w462571.comp (hmul.comp hL hS) hL) hL) hS

private lemma w422045 (n d k : ℕ) : w674551 n d k ≤ (k * max n d) ^ k := by
  unfold w674551
  calc ∏ i ∈ Finset.range k, (n + i * d) ≤ (k * max n d) ^ (Finset.range k).card := by
        apply Finset.prod_le_pow_card
        intro i hi
        rw [Finset.mem_range] at hi
        calc n + i * d ≤ max n d + i * max n d :=
              add_le_add (le_max_left _ _) (Nat.mul_le_mul_left i (le_max_right _ _))
          _ = (i + 1) * max n d := by ring
          _ ≤ k * max n d := Nat.mul_le_mul_right _ hi
    _ = (k * max n d) ^ k := by rw [Finset.card_range]

private lemma w452999 {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) (hk : 2 ≤ k) :
    2 ≤ w674551 n d k := by
  have hpos : 0 < w674551 n d k :=
    Finset.prod_pos fun _ _ => lt_of_lt_of_le hn (Nat.le_add_right _ _)
  have hdvd : n + 1 * d ∣ w674551 n d k :=
    Finset.dvd_prod_of_mem (fun i => n + i * d) (Finset.mem_range.mpr (by omega))
  have := Nat.le_of_dvd hpos hdvd
  omega

theorem w475142 {K : ℕ → ℕ → ℕ → ℕ} (hK : w324264 K) {n d k y l : ℕ}
    (h : w572863 n d k y l) (w794563 : 5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) :
    n ≤ w031043 K ∧ d ≤ w031043 K ∧ k ≤ w031043 K ∧ y ≤ w031043 K ∧
      l ≤ w031043 K := by
  have hk : k < w952632 (K 30 (600 ^ 30) 1) := w520098 hK h
  obtain ⟨hnB, w600512⟩ := w368898 hK h w794563
  unfold w031043 w799021
  set k₀ := w952632 (K 30 (600 ^ 30) 1)
  set D := ∑ j ∈ Finset.range k₀, w851152 j (K j (j ^ j) 3)
  set X := (k₀ * D) ^ k₀
  have hBD : w851152 k (K k (k ^ k) 3) ≤ D :=
    Finset.single_le_sum (f := fun j => w851152 j (K j (j ^ j) 3)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hk)
  have hn : n ≤ D := hnB.trans hBD
  have hd : d ≤ D := w600512.trans hBD
  obtain ⟨w143865, w579870, -, hl, hy⟩ := h
  have w308160 : l ≠ 0 := by omega
  have w053627 : 2 ≤ k := by rcases w794563 with h5 | ⟨h4, -⟩ <;> omega
  have hP : y ^ l ≤ X := by
    rw [← hy]
    calc w674551 n d k ≤ (k * max n d) ^ k := w422045 n d k
      _ ≤ (k₀ * D) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul hk.le (max_le hn hd)) k
      _ ≤ (k₀ * D) ^ k₀ := Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hk.le
  have w322482 : 2 ≤ y ^ l := hy ▸ w452999 w143865 w579870 w053627
  have w869344 : 2 ≤ y := by
    rcases Nat.lt_or_ge y 2 with h | h
    · interval_cases y <;> simp [zero_pow w308160] at w322482
    · exact h
  have w793224 : y ≤ X := (Nat.le_self_pow w308160 y).trans hP
  have w764872 : l ≤ X := (Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_left w869344 l).trans hP)
  omega

theorem w666049 {K : ℕ → ℕ → ℕ → ℕ} (hK : w324264 K) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ | w572863 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧
      (5 ≤ t.2.2.1 ∨ (t.2.2.1 = 4 ∧ 3 ≤ t.2.2.2.2))}.Finite := by
  refine ((Set.finite_Iic (w031043 K)).prod ((Set.finite_Iic (w031043 K)).prod
    ((Set.finite_Iic (w031043 K)).prod ((Set.finite_Iic (w031043 K)).prod
      (Set.finite_Iic (w031043 K)))))).subset ?_
  rintro ⟨n, d, k, y, l⟩ ⟨h, w794563⟩
  obtain ⟨hn, hd, hk, hy, hl⟩ := w475142 hK h w794563
  simp only [Set.mem_prod, Set.mem_Iic]
  exact ⟨hn, hd, hk, hy, hl⟩

theorem w682699 {α : Type} [Primcodable α] {K : α → ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : α × ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable fun x => w031043 (K x) := by
  have w462571 : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hc : Computable fun x => K x 30 (600 ^ 30) 1 :=
    hK.comp (Computable.pair Computable.id (Computable.const ((30, 600 ^ 30, 1) : ℕ × ℕ × ℕ)))
  have hg : Computable₂ fun (x : α) (k : ℕ) => K x k (k ^ k) 3 :=
    hK.comp (Computable.pair Computable.fst (Computable.pair Computable.snd
      (Computable.pair (w462571.comp Computable.snd Computable.snd) (Computable.const 3))))
  exact w607248 hc hg

theorem w254870 (hF : w819816) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ | w572863 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧
      (5 ≤ t.2.2.1 ∨ (t.2.2.1 = 4 ∧ 3 ≤ t.2.2.2.2))}.Finite :=
  (w072754 hF).elim fun _ hK =>
    w666049 hK

end w387988
