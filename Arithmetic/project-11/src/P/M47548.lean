import P.M53972

section

noncomputable section

namespace w403962.w926509.w634088
open w357961 w357961.w560388.w846893 MvPolynomial

section w177257
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {n : ℕ}

theorem w138237 {d : ℕ} (f : WittVector p S) (N : ℕ) (v : Fin d → S)
    (w573381 : ∀ i k, i ≠ k → v i * v k ∈ w754994 n f N) :
    ∀ (s : ℕ) (e : Fin d → ℕ), 2 * s ≤ ∑ i, e i → (∀ i, e i + s ≤ ∑ i, e i) →
      ∏ i, v i ^ e i ∈ w754994 n f (s * N) := by
  intro s
  induction s with
  | zero => intro e _ _; rw [zero_mul]; exact w931865 _ _
  | succ s ih =>
    intro e h2 hmax
    classical
    obtain ⟨i0, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := e) (by omega)
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ e ⟨i0, Finset.mem_univ _⟩
    have w220781 := Finset.sum_erase_add Finset.univ e (Finset.mem_univ i)
    obtain ⟨k, hk, w532320⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ.erase i) (f := e)
      (by have := hmax i; omega)
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    have w789554 : 1 ≤ e k := Nat.one_le_iff_ne_zero.mpr w532320
    have w429416 : 1 ≤ e i := le_trans w789554 (hi k (Finset.mem_univ k))
    set e' : Fin d → ℕ := fun m => e m - (if m = i then 1 else 0) -
        (if m = k then 1 else 0) with w681963
    have hsplit : ∀ m, e m = e' m + (if m = i then 1 else 0) + (if m = k then 1 else 0) := by
      intro m
      simp only [w681963]
      by_cases h1 : m = i
      · have h2 : m ≠ k := fun h => hki (h ▸ h1)
        have : 1 ≤ e m := h1 ▸ w429416
        rw [if_pos h1, if_neg h2]; omega
      · by_cases h2 : m = k
        · have : 1 ≤ e m := h2 ▸ w789554
          rw [if_neg h1, if_pos h2]; omega
        · rw [if_neg h1, if_neg h2]; omega
    have hsum : ∑ m, e m = ∑ m, e' m + 1 + 1 := by
      rw [Finset.sum_congr rfl fun m _ => hsplit m, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have w728137 : ∏ m, v m ^ e m = (v i * v k) * ∏ m, v m ^ e' m := by
      have h : ∀ m, v m ^ e m =
          v m ^ e' m * ((if m = i then v m else 1) * (if m = k then v m else 1)) := by
        intro m
        rw [hsplit m, pow_add, pow_add, mul_assoc]
        congr 2 <;> split_ifs <;> simp
      rw [Finset.prod_congr rfl fun m _ => h m, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_ite_eq', Finset.prod_ite_eq']
      simp only [Finset.mem_univ, if_true]
      ring
    have h2' : 2 * s ≤ ∑ m, e' m := by omega
    have w098429 : ∀ m, e' m + s ≤ ∑ m, e' m := by
      intro m
      have hm := hsplit m
      have hmm := hmax m
      by_cases h1 : m = i
      · have h2 : m ≠ k := fun h => hki (h ▸ h1)
        rw [if_pos h1, if_neg h2] at hm; omega
      · by_cases h2 : m = k
        · rw [if_neg h1, if_pos h2] at hm; omega
        · rw [if_neg h1, if_neg h2] at hm
          have h3 : e m + e i + e k ≤ ∑ x, e x := by
            have hsub : ({m, i, k} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
            have := Finset.sum_le_sum_of_subset (f := e) hsub
            rwa [Finset.sum_insert (by simp [h1, h2]), Finset.sum_pair hki.symm, ← add_assoc]
                at this
          have := hi m (Finset.mem_univ m)
          omega
    rw [w728137, show (s + 1) * N = N + s * N by ring]
    exact w600329 f (w573381 i k hki.symm) (ih e' h2' w098429)

theorem w813417 {d : ℕ} (w : Fin d → S) (M : ℕ) :
    (∑ i, w i) ^ M ∈ Ideal.span {z | ∃ e : Fin d → ℕ, ∑ i, e i = M ∧ z = ∏ i, w i ^ e i} := by
  classical
  induction M with
  | zero => exact Ideal.subset_span ⟨0, by simp, by simp⟩
  | succ M ih =>
    rw [pow_succ, Finset.mul_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    refine Submodule.span_induction (p := fun z _ =>
      z * w i ∈ Ideal.span {z | ∃ e : Fin d → ℕ, ∑ i, e i = M + 1 ∧ z = ∏ i, w i ^ e i}) ?_ ?_
          ?_ ?_ ih
    · rintro _ ⟨e, he, rfl⟩
      refine Ideal.subset_span ⟨e + Pi.single i 1, ?_, ?_⟩
      · simp [Finset.sum_add_distrib, he]
      · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_eq_single i (fun m _ hm => by rw [Pi.single_eq_of_ne hm, pow_zero])
            (by simp),
          Pi.single_eq_same, pow_one]
    · simp
    · intro x y _ _ h1 h2; rw [add_mul]; exact add_mem h1 h2
    · intro r x _ h; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r h

end w177257

theorem w132084 {K : Type} [Field K] {S : Type} [CommRing S] [Algebra K S]
    {ι : Type}
    [DecidableEq ι] (a b : ι → K) (x y : S) (s : Finset ι) (hs : s.Nonempty)
    (hab : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → a i * b k - a k * b i ≠ 0) :
    y ^ (s.card - 1) ∈ Ideal.span ((fun i => ∏ k ∈ s.erase i,
      (algebraMap K S (a k) * x + algebraMap K S (b k) * y)) '' (s : Set ι)) := by
  revert hs hab
  refine Finset.induction_on s (fun hs => absurd hs Finset.not_nonempty_empty) ?_
  intro c s hc ih hs hab
  set L : ι → S := fun k => algebraMap K S (a k) * x + algebraMap K S (b k) * y with hL
  rcases s.eq_empty_or_nonempty with rfl | w713276
  · refine Ideal.subset_span ⟨c, by simp, ?_⟩
    simp
  have ih' := ih w713276 fun i hi k hk hik => hab i (Finset.mem_insert_of_mem hi) k
      (Finset.mem_insert_of_mem hk) hik
  have hcard : (insert c s).card - 1 = s.card - 1 + 1 := by
    have h1 : (insert c s).card = s.card + 1 := by simp [hc]
    have := Finset.card_pos.mpr w713276
    omega
  rw [hcard, pow_succ']
  refine Submodule.span_induction
      (p := fun z _ => y * z ∈ Ideal.span ((fun i => ∏ k ∈ (insert c s).erase i, L k) ''
    ((insert c s : Finset ι) : Set ι))) ?_ ?_ ?_ ?_ ih'
  · rintro _ ⟨i, hi, rfl⟩
    have hi : i ∈ s := hi
    have hci : c ≠ i := fun h => hc (h ▸ hi)
    have w557112 : a i * b c - a c * b i ≠ 0 :=
      hab i (Finset.mem_insert_of_mem hi) c (Finset.mem_insert_self c s) hci.symm
    have key : algebraMap K S (a i) * L c - algebraMap K S (a c) * L i = algebraMap K S
        (a i * b c - a c * b i) * y := by
      simp only [hL, map_sub, map_mul]
      ring
    have h1 : L c * ∏ k ∈ s.erase i, L k = ∏ k ∈ (insert c s).erase i, L k := by
      rw [Finset.erase_insert_of_ne hci, Finset.prod_insert
          (fun h => hc (Finset.mem_of_mem_erase h))]
    have h2 : L i * ∏ k ∈ s.erase i, L k = ∏ k ∈ (insert c s).erase c, L k := by
      rw [Finset.erase_insert hc, Finset.mul_prod_erase s L hi]
    have hy : y * ∏ k ∈ s.erase i, L k = algebraMap K S (a i * b c - a c * b i)⁻¹ *
        (algebraMap K S (a i) * (L c * ∏ k ∈ s.erase i, L k) -
          algebraMap K S (a c) * (L i * ∏ k ∈ s.erase i, L k)) := by
      rw [← mul_assoc, ← mul_assoc, ← sub_mul, key, ← mul_assoc, ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ w557112,
        map_one, one_mul]
    show y * ∏ k ∈ s.erase i, L k ∈ _
    rw [hy, h1, h2]
    refine Ideal.mul_mem_left _ _ (sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, ?_, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨c, ?_, rfl⟩)))
    · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)
    · exact Finset.mem_coe.mpr (Finset.mem_insert_self c s)
  · simp
  · intro u v _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
  · intro r u _ h; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r h

theorem v271242 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → WittVector p S) : (∏ i ∈ s, f i).coeff 0 = ∏ i ∈ s, (f i).coeff 0 := by
  refine Finset.induction_on s (by simp) fun c s hc ih => ?_
  rw [Finset.prod_insert hc, Finset.prod_insert hc, WittVector.mul_coeff_zero, ih]

end w403962.w926509.w634088

namespace w403962.w926509
open w357961 w357961.w560388.w846893 MvPolynomial w634088

theorem w998577 : w466948 := by
  intro p _ n d t α β Q _ hn hd _ hind _ hQ
  classical
  haveI : CharP (w080701.w702044 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (w080701.w702044 p)).injective p
  haveI : CharP (v129527 (w080701.w702044 p) (w635352 n)) p :=
    charP_of_injective_algebraMap
        (algebraMap (w080701.w702044 p) (v129527 (w080701.w702044 p) (w635352 n))).injective p
  have w143865 : 0 < n := hn
  obtain ⟨l, hl⟩ : ∃ l : Fin d → WittVector p (v129527 (w080701.w702044 p) (w635352 n)),
      l = fun i => w545600 p n (α i) (β i) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Fin d → WittVector p (v129527 (w080701.w702044 p) (w635352 n)),
      ∀ i, U i = ∏ k ∈ Finset.univ.erase i, l k := ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin d → v129527 (w080701.w702044 p) (w635352 n), ∀ i, u i = (U i).coeff 0 :=
      ⟨_, fun _ => rfl⟩
  have w963781 : ∀ i, l i * U i = ∏ i, l i := by
    intro i; rw [hU i]; exact Finset.mul_prod_erase _ _ (Finset.mem_univ i)
  have hQ' : ∀ i, Q ∈ w754994 n (l i) (t * p ^ (n - 1)) := by
    intro i; rw [← w556140 hn, hl]; exact hQ i
  have hgoal : ∏ i, w545600 p n (α i) (β i) = ∏ i, l i := by rw [hl]
  rw [hgoal, w556140 hn]
  have w592256 : ∀ i, u i ^ (n * p ^ (n - 1) * (t + 1)) * Q ∈ w754994 n (∏ i, l i)
      (t * p ^ (n - 1)) := by
    intro i
    have := w726926 hn (l i) (U i) t (hQ' i)
    rwa [w963781 i, ← hu i] at this
  have w286148 : ∀ i k, i ≠ k → u i ^ p ^ (n - 1) * u k ^ p ^ (n - 1) ∈ w754994 n (∏ i, l i)
      (p ^ (n - 1)) := by
    intro i k hik
    have w815056 : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
    have hW : U i * U k = (∏ i, l i) * ∏ m ∈ (Finset.univ.erase i).erase k, l m := by
      rw [hU i, ← Finset.mul_prod_erase _ _ w815056, ← w963781 k]
      ring
    rw [← mul_pow, hu i, hu k, ← WittVector.mul_coeff_zero, hW, WittVector.mul_coeff_zero, mul_pow]
    exact Ideal.mul_mem_right _ _
        (by simpa using w235800 (n := n) (∏ i, l i) w143865 (p ^ (n - 1)))
  have w308160 : ∀ i, (l i).coeff 0 =
      algebraMap (w080701.w702044 p) (v129527 (w080701.w702044 p) (w635352 n)) ((α i).coeff 0)
          * X ⟨((0 : Fin 2), 0), w143865⟩ +
        algebraMap (w080701.w702044 p) (v129527 (w080701.w702044 p) (w635352 n)) ((β i).coeff 0)
            * X ⟨((1 : Fin 2), 0), w143865⟩ := by
    intro i
    rw [hl]
    simp only
        [w545600, w317477, WittVector.add_coeff_zero, WittVector.mul_coeff_zero, WittVector.map_coeff,
      WittVector.coeff_mk]
    simp [w635352, w143865]
  have w640775 : w199037 p (w635352 n) (w080701.w702044 p) (X 1) = X ⟨((1 : Fin 2), 0), w143865⟩ ^ p ^ (n - 1) := by
    simp [w199037, w317477, w143865]
  have w557112 : ∀ i ∈ (Finset.univ : Finset (Fin d)), ∀ k ∈ (Finset.univ : Finset (Fin d)), i ≠ k →
      (α i).coeff 0 * (β k).coeff 0 - (α k).coeff 0 * (β i).coeff 0 ≠ 0 := by
    intro i _ k _ hik
    have hsub : ∀ x y : WittVector p (w080701.w702044 p), (x - y).coeff 0 = x.coeff 0 - y.coeff 0 :=
        fun x y => by
      rw [eq_sub_iff_add_eq, ← WittVector.add_coeff_zero, sub_add_cancel]
    have := hind i k hik
    rwa [hsub, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero] at this
  have hbasis := w132084 (S := v129527 (w080701.w702044 p) (w635352 n)) (fun i => (α i).coeff 0)
    (fun i => (β i).coeff 0) (X ⟨((0 : Fin 2), 0), w143865⟩) (X ⟨((1 : Fin 2), 0), w143865⟩) Finset.univ
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ w557112
  rw [Finset.card_univ, Fintype.card_fin, Finset.coe_univ, Set.image_univ] at hbasis
  have hgen : (fun i => ∏ k ∈ Finset.univ.erase i,
      (algebraMap (w080701.w702044 p) (v129527 (w080701.w702044 p) (w635352 n)) ((α k).coeff 0)
          * X ⟨((0 : Fin 2), 0), w143865⟩ +
        algebraMap (w080701.w702044 p) (v129527 (w080701.w702044 p) (w635352 n)) ((β k).coeff 0)
            * X ⟨((1 : Fin 2), 0), w143865⟩)) = u := by
    funext i
    rw [hu i, hU i, v271242]
    exact Finset.prod_congr rfl fun k _ => (w308160 k).symm
  rw [hgen] at hbasis
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hbasis
  have hy : w199037 p (w635352 n) (w080701.w702044 p) (X 1) ^ (d - 1) = ∑ i, r i ^ p ^ (n - 1) * u i ^ p ^
      (n - 1) := by
    rw [w640775, pow_right_comm, ← hr, sum_pow_char_pow]
    simp only [smul_eq_mul, mul_pow]
  have w295639 : ∀ e : Fin d → ℕ, ∑ i, e i = (n + 2) * (t + 1) →
      (∏ i, (u i ^ p ^ (n - 1)) ^ e i) * Q ∈ w754994 n (∏ i, l i) (t * p ^ (n - 1)) := by
    intro e he
    obtain ⟨c, hc⟩ : ∃ c, c = n * (t + 1) := ⟨_, rfl⟩
    have hM : (n + 2) * (t + 1) = c + 2 * t + 2 := by rw [hc]; ring
    rw [hM] at he
    by_cases w619423 : ∃ i, c ≤ e i
    · obtain ⟨i, hi⟩ := w619423
      have hsplit : (u i ^ p ^ (n - 1)) ^ e i =
          (u i ^ p ^ (n - 1)) ^ (e i - c) * u i ^ (n * p ^ (n - 1) * (t + 1)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        rw [show n * p ^ (n - 1) * (t + 1) = p ^ (n - 1) * c by rw [hc]; ring, ← mul_add,
            Nat.sub_add_cancel hi]
      have w795422 : (∏ k, (u k ^ p ^ (n - 1)) ^ e k) * Q =
          ((u i ^ p ^ (n - 1)) ^ (e i - c) * ∏ k ∈ Finset.univ.erase i, (u k ^ p ^ (n - 1)) ^ e k) *
            (u i ^ (n * p ^ (n - 1) * (t + 1)) * Q) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun k => (u k ^ p ^ (n - 1)) ^ e k)
            (Finset.mem_univ i)]
        rw [hsplit]
        ring
      rw [w795422]
      exact Ideal.mul_mem_left _ _ (w592256 i)
    · push_neg at w619423
      refine Ideal.mul_mem_right _ _ (w138237 (∏ i, l i) (p ^ (n - 1))
        (fun i => u i ^ p ^ (n - 1)) w286148 t e (by omega) fun i => ?_)
      have := w619423 i
      omega
  rw [mul_assoc (d - 1), pow_mul, hy]
  refine Submodule.span_induction (p := fun z _ => z * Q ∈ w754994 n (∏ i, l i) (t * p ^ (n - 1)))
      ?_ ?_ ?_ ?_
    (w813417 (fun i => r i ^ p ^ (n - 1) * u i ^ p ^ (n - 1)) ((n + 2) * (t + 1)))
  · rintro _ ⟨e, he, rfl⟩
    simp only [mul_pow, Finset.prod_mul_distrib]
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (w295639 e he)
  · simp
  · intro x y _ _ h1 h2; rw [add_mul]; exact add_mem h1 h2
  · intro a x _ h; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ a h

end w403962.w926509
