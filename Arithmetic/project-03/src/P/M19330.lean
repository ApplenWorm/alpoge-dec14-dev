module
public import P.M82179

@[expose] public section

namespace w439130.v447140.v804606

open Finset

private lemma w576336 {p d B : ℕ} (hp : p.Prime) {x : ℤ} (hx : x ≠ 0)
    (hdvd : (p : ℤ) ^ d ∣ x) (hB : x.natAbs ≤ B) : d < B := by
  have h1 : p ^ d ∣ x.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa [Int.natAbs_pow] using this
  have h2 : p ^ d ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hx) h1
  exact lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt) (h2.trans hB)

private lemma w997247 {c : ℤ} {G : ℕ} (h : |c| ≤ G) : c.natAbs ≤ G := by
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

private lemma w321487 {n : ℕ} (c b : Fin n → ℤ) (p e : Fin n → ℕ)
    (hc : ∀ t, c t ≠ 0) (hp : ∀ t, p t ≠ 0) (hb : ∀ t, b t ∣ c t * (p t : ℤ) ^ e t) :
    w182909 (∏ t, (b t).natAbs) ≤ ∏ t, (c t).natAbs * p t := by
  set M := ∏ t, (c t).natAbs * p t
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ =>
    Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr (hc t)) (hp t)
  have hsub : (∏ t, (b t).natAbs).primeFactors ⊆ M.primeFactors := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq ⊢
    obtain ⟨hq, w146431, -⟩ := hq
    refine ⟨hq, ?_, hM⟩
    obtain ⟨t, -, ht⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp w146431
    have h1 : q ∣ (c t).natAbs * p t ^ e t := by
      have := Int.natAbs_dvd_natAbs.mpr (hb t)
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
      exact ht.trans this
    have h2 : q ∣ (c t).natAbs * p t := by
      rcases (Nat.Prime.dvd_mul hq).mp h1 with h | h
      · exact h.mul_right _
      · exact (hq.dvd_of_dvd_pow h).mul_left _
    exact h2.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ t))
  have w062432 : 0 < ∏ q ∈ M.primeFactors, q :=
    Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  unfold w182909
  calc ∏ q ∈ (∏ t, (b t).natAbs).primeFactors, q ≤ ∏ q ∈ M.primeFactors, q :=
        Nat.le_of_dvd w062432 (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    _ ≤ M := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) (Nat.prod_primeFactors_dvd M)

private lemma w012716 {A : ℕ → ℕ} (hA : w780637 A) {s G P m : ℕ}
    (hm : m ≤ s) (c : Fin (m + 1) → ℤ) (p e : Fin (m + 1) → ℕ) (hc : ∀ t, |c t| ≤ G)
    (hp : ∀ t, p t = 1 ∨ (p t).Prime) (hP : ∀ t, p t ≤ P)
    (w713276 : ∀ t, c t * (p t : ℤ) ^ e t ≠ 0) (hsum : ∑ t, c t * (p t : ℤ) ^ e t = 0)
    (hsub : ∀ J : Finset (Fin (m + 1)), J.Nonempty → J ≠ univ →
      ∑ t ∈ J, c t * (p t : ℤ) ^ e t ≠ 0) :
    ∃ (g : ℤ) (b : Fin (m + 1) → ℤ), (∀ t, c t * (p t : ℤ) ^ e t = g * b t) ∧
      ∀ t, (b t).natAbs ≤ (2 * G ^ (s + 1) * P ^ (s + 1)) ^ w124475 A s := by
  obtain ⟨b, hb, hgcd⟩ :=
    Finset.extract_gcd (fun t => c t * (p t : ℤ) ^ e t) (Finset.univ_nonempty (α := Fin (m + 1)))
  set g := (univ : Finset (Fin (m + 1))).gcd fun t => c t * (p t : ℤ) ^ e t
  have hyb : ∀ t, c t * (p t : ℤ) ^ e t = g * b t := fun t => hb t (mem_univ t)
  have hg : g ≠ 0 := fun h0 => w713276 0 (by rw [hyb, h0, zero_mul])
  have hpne : ∀ t, p t ≠ 0 := fun t => by
    rcases hp t with h | h
    · omega
    · exact h.ne_zero
  have w076920 : ∀ t, c t ≠ 0 := fun t h => w713276 t (by simp [h])
  have hG : 1 ≤ G := by
    have h1 : (1 : ℤ) ≤ |c 0| := Int.one_le_abs (w076920 0)
    exact_mod_cast h1.trans (hc 0)
  have hP1 : 1 ≤ P := (Nat.one_le_iff_ne_zero.mpr (hpne 0)).trans (hP 0)
  have w285511 : ∑ t, b t = 0 := by
    have h : g * ∑ t, b t = 0 := by
      rw [Finset.mul_sum, ← hsum]
      exact Finset.sum_congr rfl fun t _ => (hyb t).symm
    exact (mul_eq_zero.mp h).resolve_left hg
  have w814434 : ∀ J : Finset (Fin (m + 1)), J.Nonempty → J ≠ univ → ∑ t ∈ J, b t ≠ 0 := by
    intro J w513829 w149917 h0
    apply hsub J w513829 w149917
    rw [Finset.sum_congr rfl fun t _ => hyb t, ← Finset.mul_sum, h0, mul_zero]
  have key := hA m b w285511 hgcd w814434
  refine ⟨g, b, hyb, fun t => ?_⟩
  have h1 : (b t).natAbs ≤ (2 * w182909 (∏ j, (b j).natAbs)) ^ A m := by
    have := key t
    rw [← Int.cast_abs, Int.abs_eq_natAbs] at this
    exact_mod_cast this
  have h2 : w182909 (∏ j, (b j).natAbs) ≤ G ^ (s + 1) * P ^ (s + 1) := by
    refine (w321487 c b p e w076920 hpne fun j => Dvd.intro_left _ (hyb j).symm).trans ?_
    calc ∏ j, (c j).natAbs * p j ≤ ∏ _j : Fin (m + 1), G * P :=
          Finset.prod_le_prod fun j _ =>
            Nat.mul_le_mul (w997247 (hc j)) (hP j)
      _ = (G * P) ^ (m + 1) := by simp
      _ ≤ (G * P) ^ (s + 1) := Nat.pow_le_pow_right (Nat.mul_pos hG hP1) (by omega)
      _ = G ^ (s + 1) * P ^ (s + 1) := mul_pow _ _ _
  have hbase : 1 ≤ 2 * G ^ (s + 1) * P ^ (s + 1) :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hG _)) (pow_pos hP1 _)
  have h3 : A m ≤ w124475 A s :=
    Finset.single_le_sum (f := A) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  calc (b t).natAbs ≤ (2 * w182909 (∏ j, (b j).natAbs)) ^ A m := h1
    _ ≤ (2 * (G ^ (s + 1) * P ^ (s + 1))) ^ A m := Nat.pow_le_pow_left (by omega) _
    _ = (2 * G ^ (s + 1) * P ^ (s + 1)) ^ A m := by rw [mul_assoc]
    _ ≤ _ := Nat.pow_le_pow_right hbase h3

theorem w384115 (A : ℕ → ℕ) : w143903 A := by
  intro hA s G P ι _ _ hcard c p e I hc hp hP hI i hi j hj _ hpi
  obtain ⟨hI2, w214098, w874610, w350932⟩ := hI
  beta_reduce at w214098 w874610 w350932
  have hIm : Fintype.card I = (I.card - 1) + 1 := by rw [Fintype.card_coe]; omega
  have hms : I.card - 1 ≤ s := by have := Finset.card_le_univ I; omega
  set σ : Fin (I.card - 1 + 1) ≃ I := (Fintype.equivFinOfCardEq hIm).symm
  set f : Fin (I.card - 1 + 1) → ι := fun t => (σ t : ι) with hf
  have hinj : Function.Injective f := Subtype.val_injective.comp σ.injective
  obtain ⟨g, b, hyb, w162088⟩ := w012716 hA hms (fun t => c (f t))
    (fun t => p (f t)) (fun t => e (f t)) (fun t => hc _) (fun t => hp _) (fun t => hP _)
    (fun t => w214098 _ (σ t).2)
    (by
      rw [← w874610, ← Finset.sum_coe_sort I]
      exact Equiv.sum_comp σ (fun x : I => c x * (p x : ℤ) ^ e x))
    (by
      intro J w513829 w149917
      rw [show ∑ t ∈ J, c (f t) * (p (f t) : ℤ) ^ e (f t) =
          ∑ x ∈ J.map ⟨f, hinj⟩, c x * (p x : ℤ) ^ e x by rw [Finset.sum_map]; rfl]
      refine w350932 _ ?_ (w513829.map)
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => ?_, fun w214820 => w149917 ?_⟩
      · obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hx
        exact (σ t).2
      · rw [Finset.eq_univ_iff_forall]
        intro t
        have hft : f t ∈ J.map ⟨f, hinj⟩ := by rw [w214820]; exact (σ t).2
        obtain ⟨t', ht', h'⟩ := Finset.mem_map.mp hft
        exact hinj h' ▸ ht')
  have hfi : f (σ.symm ⟨i, hi⟩) = i := by simp [hf]
  have w316654 : f (σ.symm ⟨j, hj⟩) = j := by simp [hf]
  have yi := hyb (σ.symm ⟨i, hi⟩)
  have yj := hyb (σ.symm ⟨j, hj⟩)
  simp only [hfi, w316654] at yi yj
  set bi := b (σ.symm ⟨i, hi⟩)
  set w723868 := b (σ.symm ⟨j, hj⟩)
  have hpri : (p i).Prime := (hp i).resolve_left hpi
  have w464650 : bi ≠ 0 := fun h => w214098 i hi (by rw [yi, h, mul_zero])
  have w995962 : c j ≠ 0 := fun h => w214098 j hj (by rw [h, zero_mul])
  have hcb : c j * bi ≠ 0 := mul_ne_zero w995962 w464650
  have hbound : (c j * bi).natAbs ≤ w150389 A s G P := by
    rw [Int.natAbs_mul]
    calc (c j).natAbs * bi.natAbs ≤ G * (2 * G ^ (s + 1) * P ^ (s + 1)) ^ w124475 A s :=
          Nat.mul_le_mul (w997247 (hc j)) (w162088 _)
      _ = w150389 A s G P := by unfold w150389; ring
  have hd : (p i : ℤ) ^ e i ∣ c j * bi * (p j : ℤ) ^ e j := by
    have h1 : (p i : ℤ) ^ e i ∣ c i * (p i : ℤ) ^ e i * w723868 :=
      Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _
    have h2 : c i * (p i : ℤ) ^ e i * w723868 = c j * bi * (p j : ℤ) ^ e j := by
      linear_combination w723868 * yi - bi * yj
    rwa [h2] at h1
  refine ⟨fun w713276 => ?_, fun heq => ?_⟩
  · have hcop : IsCoprime ((p i : ℤ) ^ e i) ((p j : ℤ) ^ e j) := by
      have h : Nat.Coprime (p i) (p j) := by
        rcases hp j with h | h
        · rw [h]; exact Nat.coprime_one_right _
        · exact (Nat.coprime_primes hpri h).mpr w713276
      exact (Nat.isCoprime_iff_coprime.mpr h).pow
    exact w576336 hpri hcb (hcop.dvd_of_dvd_mul_right hd) hbound
  · rcases le_or_gt (e i) (e j) with h | h
    · have : 0 < (c j * bi).natAbs := Int.natAbs_pos.mpr hcb
      omega
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h.le
      rw [← heq, hk, pow_add, mul_comm ((p i : ℤ) ^ e j)] at hd
      have hk' := w576336 hpri hcb
        ((mul_dvd_mul_iff_right (pow_ne_zero _ (by exact_mod_cast hpri.ne_zero))).mp hd) hbound
      omega

end w439130.v447140.v804606
