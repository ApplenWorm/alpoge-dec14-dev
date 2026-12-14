import P.M15797

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w541206.v228379

variable {L : Type} [Field L]

private def w605033 (d : ℤ) (c : L⸨X⸩) : Prop := ∀ n, c.coeff n ≠ 0 → -d ≤ n ∧ n ≤ 0

private lemma w076008 (d : ℤ) : w605033 d (0 : L⸨X⸩) := by
  intro n hn
  simp at hn

private lemma w605033.add {d : ℤ} {c c' : L⸨X⸩} (h : w605033 d c) (h' : w605033 d c') :
    w605033 d (c + c') := by
  intro n hn
  rw [HahnSeries.coeff_add] at hn
  by_cases h1 : c.coeff n = 0
  · rw [h1, zero_add] at hn
    exact h' n hn
  · exact h n h1

private lemma w605033.v480196 {d : ℤ} {c : L⸨X⸩} (h : w605033 d c) : w605033 d (-c) := by
  intro n hn
  rw [HahnSeries.coeff_neg, neg_ne_zero] at hn
  exact h n hn

private lemma w605033.mono {d d' : ℤ} (hd : d ≤ d') {c : L⸨X⸩} (h : w605033 d c) :
    w605033 d' c := by
  intro n hn
  obtain ⟨h1, h2⟩ := h n hn
  exact ⟨by linarith, h2⟩

private lemma w605033.mul {d d' : ℤ} {c c' : L⸨X⸩} (h : w605033 d c) (h' : w605033 d' c') :
    w605033 (d + d') (c * c') := by
  intro n hn
  obtain ⟨p, hp, q, hq, hpq⟩ := HahnSeries.support_mul_subset ((HahnSeries.mem_support _ _).2 hn)
  obtain ⟨hp1, hp2⟩ := h p hp
  obtain ⟨w094685, w423175⟩ := h' q hq
  subst hpq
  constructor <;> linarith

private lemma w605033.smul (r : L) {d : ℤ} {c : L⸨X⸩} (h : w605033 d c) :
    w605033 d (r • c) := by
  intro n hn
  rw [HahnSeries.coeff_smul, smul_eq_mul] at hn
  exact h n (right_ne_zero_of_mul hn)

private lemma w708443 (k : ℕ) (r : L) :
    w605033 k (HahnSeries.single (-(k : ℤ)) r : L⸨X⸩) := by
  intro n hn
  rw [HahnSeries.coeff_single] at hn
  split_ifs at hn with h
  · subst h
    constructor <;> simp
  · exact absurd rfl hn

private lemma w475735 : w605033 0 (1 : L⸨X⸩) := by
  intro n hn
  rw [HahnSeries.coeff_one] at hn
  split_ifs at hn with h
  · subst h
    simp
  · exact absurd rfl hn

private def w063812 {ι : Type} [Fintype ι] (m : ι → L⸨X⸩) (w : ι → ℕ) (d : ℤ) (z : L⸨X⸩) :
    Prop :=
  ∃ c : ι → L⸨X⸩, z = ∑ i, c i * m i ∧ ∀ i, w605033 (d - w i) (c i)

private def w347475 {ι : Type} [Fintype ι] (m : ι → L⸨X⸩) (w : ι → ℕ) : Prop :=
  ∀ i j, w063812 m w (w i + w j) (m i * m j)

section Span

variable {ι : Type} [Fintype ι] {m : ι → L⸨X⸩} {w : ι → ℕ}

private lemma w338344 (d : ℤ) : w063812 m w d 0 := by
  exact ⟨0, by simp, fun _ => w076008 _⟩

private lemma w063812.add {d : ℤ} {z z' : L⸨X⸩} (h : w063812 m w d z)
    (h' : w063812 m w d z') : w063812 m w d (z + z') := by
  obtain ⟨c, rfl, hc⟩ := h
  obtain ⟨c', rfl, hc'⟩ := h'
  exact ⟨c + c', by simp [add_mul, Finset.sum_add_distrib], fun i => (hc i).add (hc' i)⟩

private lemma w063812.v480196 {d : ℤ} {z : L⸨X⸩} (h : w063812 m w d z) :
    w063812 m w d (-z) := by
  obtain ⟨c, rfl, hc⟩ := h
  exact ⟨-c, by simp [Finset.sum_neg_distrib], fun i => (hc i).v480196⟩

private lemma w063812.v121055 {d : ℤ} {z z' : L⸨X⸩} (h : w063812 m w d z)
    (h' : w063812 m w d z') : w063812 m w d (z - z') := by
  rw [sub_eq_add_neg]
  exact h.add h'.v480196

private lemma w063812.mono {d d' : ℤ} (hd : d ≤ d') {z : L⸨X⸩} (h : w063812 m w d z) :
    w063812 m w d' z := by
  obtain ⟨c, hz, hc⟩ := h
  exact ⟨c, hz, fun i => (hc i).mono (by linarith)⟩

private lemma w063812.smul (r : L) {d : ℤ} {z : L⸨X⸩} (h : w063812 m w d z) :
    w063812 m w d (r • z) := by
  obtain ⟨c, rfl, hc⟩ := h
  refine ⟨r • c, ?_, fun i => (hc i).smul r⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Pi.smul_apply, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_assoc]

private lemma w063812.v078602 {κ : Type} (s : Finset κ) {d : ℤ} (z : κ → L⸨X⸩)
    (h : ∀ k ∈ s, w063812 m w d (z k)) : w063812 m w d (∑ k ∈ s, z k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w338344 d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private lemma w063812.w846777 {a d : ℤ} {p z : L⸨X⸩} (hp : w605033 a p)
    (hz : w063812 m w d z) : w063812 m w (a + d) (p * z) := by
  obtain ⟨c, rfl, hc⟩ := hz
  refine ⟨fun i => p * c i, by simp [Finset.mul_sum, mul_assoc], fun i => ?_⟩
  have := hp.mul (hc i)
  rwa [← add_sub_assoc] at this

private lemma w666185 (i : ι) : w063812 m w (w i) (m i) := by
  classical
  refine ⟨Pi.single i 1, by simp [Pi.single_apply], fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    simpa using w475735
  · rw [Pi.single_eq_of_ne hj]
    exact w076008 _

private lemma w063812.mul (hm : w347475 m w) {d d' : ℤ} {z z' : L⸨X⸩}
    (hz : w063812 m w d z) (hz' : w063812 m w d' z') :
    w063812 m w (d + d') (z * z') := by
  obtain ⟨c, rfl, hc⟩ := hz
  obtain ⟨c', rfl, hc'⟩ := hz'
  rw [Finset.sum_mul_sum]
  refine w063812.v078602 _ _ fun i _ => w063812.v078602 _ _ fun j _ => ?_
  have h := w063812.w846777 ((hc i).mul (hc' j)) (hm i j)
  have e : c i * m i * (c' j * m j) = c i * c' j * (m i * m j) := by ring
  rw [e]
  exact h.mono (by linarith)

private lemma w063812.pow (hm : w347475 m w) (h1 : w063812 m w 0 1)
    {d : ℤ} {z : L⸨X⸩} (hz : w063812 m w d z) (n : ℕ) :
    w063812 m w (n * d) (z ^ n) := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ]
    exact (w063812.mul hm ih hz).mono (by push_cast; linarith)

end Span

private structure w976928 (L : Type) [Field L] where
  ι : Type
  [fintype : Fintype ι]
  m : ι → L⸨X⸩
  w : ι → ℕ
  w655217 : w347475 m w
  one_mem : w063812 m w 0 1

attribute [local instance] w976928.fintype

private def w976928.v251885 (F : w976928 L) (d : ℤ) (z : L⸨X⸩) : Prop :=
  w063812 F.m F.w d z

private lemma w458353 :
    ∃ F : w976928 L, Fintype.card F.ι = 1 ∧
      ∀ k : ℕ, F.v251885 k (HahnSeries.single (-(k : ℤ)) 1 : L⸨X⸩) := by
  have h1 : w063812 (fun _ : Unit => (1 : L⸨X⸩)) (fun _ => 0) 0 1 :=
    ⟨fun _ => 1, by simp, fun _ => by simpa using w475735⟩
  refine ⟨w976928.mk Unit (fun _ => 1) (fun _ => 0) (fun _ _ => by simpa using h1) h1,
    by simp, fun k => ?_⟩
  exact ⟨fun _ => HahnSeries.single (-(k : ℤ)) 1, by simp, fun _ => by simpa using w708443 k 1⟩

private lemma w063812.v201049 {ι κ : Type} [Fintype ι] {m : ι → L⸨X⸩} {w : ι → ℕ} (s : Finset κ)
    {d : ℤ} (e : κ → ℤ) (c y : κ → L⸨X⸩) (hc : ∀ k ∈ s, w605033 (d - e k) (c k))
    (hy : ∀ k ∈ s, w063812 m w (e k) (y k)) : w063812 m w d (∑ k ∈ s, c k * y k) := by
  refine w063812.v078602 s (fun k => c k * y k) fun k hk => ?_
  have := (hy k hk).w846777 (hc k hk)
  rwa [sub_add_cancel] at this

private def w081184 {ι : Type} (m : ι → L⸨X⸩) (v : L⸨X⸩) (a : ℕ) (p : ι × Fin a) : L⸨X⸩ :=
  m p.1 * v ^ (p.2 : ℕ)

private def w363942 {ι : Type} (w : ι → ℕ) (a b : ℕ) (p : ι × Fin a) : ℕ := w p.1 + p.2 * b

section Adjoin

variable {ι : Type} [Fintype ι] {m : ι → L⸨X⸩} {w : ι → ℕ} {a b : ℕ} {v : L⸨X⸩}

private lemma w063812.w578863 {d : ℤ} {z : L⸨X⸩} (hz : w063812 m w d z) {k : ℕ}
    (hk : k < a) :
    w063812 (w081184 m v a) (w363942 w a b) (d + k * b) (z * v ^ k) := by
  obtain ⟨c, rfl, hc⟩ := hz
  have hsum : (∑ i, c i * m i) * v ^ k = ∑ i, c i * w081184 m v a (i, ⟨k, hk⟩) := by
    rw [Finset.sum_mul]
    simp only [w081184, mul_assoc]
  rw [hsum]
  refine w063812.v201049 _ (fun i => ((w363942 w a b (i, ⟨k, hk⟩) : ℕ) : ℤ)) c
    (fun i => w081184 m v a (i, ⟨k, hk⟩)) (fun i _ => (hc i).mono (le_of_eq ?_))
    (fun i _ => w666185 _)
  simp only [w363942]
  push_cast
  ring

private lemma w063812.v807101 (ha : 0 < a) {d : ℤ} {z : L⸨X⸩} (hz : w063812 m w d z) :
    w063812 (w081184 m v a) (w363942 w a b) d z := by
  simpa using hz.w578863 (v := v) (b := b) ha

private lemma w063812.w548990 (hm : w347475 m w) {d d' : ℤ} {p z : L⸨X⸩}
    (hp : w063812 m w d p) (hz : w063812 (w081184 m v a) (w363942 w a b) d' z) :
    w063812 (w081184 m v a) (w363942 w a b) (d + d') (p * z) := by
  obtain ⟨c, rfl, hc⟩ := hz
  rw [Finset.mul_sum]
  have w220495 : ∀ q : ι × Fin a,
      p * (c q * w081184 m v a q) = c q * ((p * m q.1) * v ^ (q.2 : ℕ)) := by
    intro q
    simp only [w081184]
    ring
  simp only [w220495]
  refine w063812.v201049 _ (fun q => d + ((w363942 w a b q : ℕ) : ℤ)) c
    (fun q => (p * m q.1) * v ^ (q.2 : ℕ)) (fun q _ => (hc q).mono (le_of_eq (by ring))) (fun q _ => ?_)
  have h1 := (w063812.mul hm hp (w666185 q.1)).w578863 (v := v) (b := b) q.2.2
  refine h1.mono (le_of_eq ?_)
  simp only [w363942]
  push_cast
  ring

private lemma w286656 (hm : w347475 m w) (h1 : w063812 m w 0 1) (ha : 0 < a)
    {u : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : w063812 m w a u)
    (hP : w707149 a b u v P) :
    w063812 (w081184 m v a) (w363942 w a b) (a * b) (v ^ a) := by
  obtain ⟨hP0, hP1⟩ := hP
  set G := P - X 1 ^ a + X 0 ^ b with hG
  have w573381 : v ^ a = u ^ b - aeval ![u, v] G := by
    have hPG : P = G + X 1 ^ a - X 0 ^ b := by rw [hG]; ring
    rw [hPG] at hP0
    simp only [map_add, map_sub, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hP0
    linear_combination hP0
  rw [w573381]
  refine w063812.v121055 ?_ ?_
  · have := (w063812.pow hm h1 hu b).v807101 (v := v) (b := b) ha
    exact this.mono (le_of_eq (by ring))
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine w063812.v078602 _ _ fun n hn => ?_
    have hw := hP1 n hn
    have hn1 : n 1 < a := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.le_add_left _ _) hw)
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [LaurentSeries.algebraMap_apply L, HahnSeries.C_mul_eq_smul]
    have := (w063812.pow hm h1 hu (n 0)).w578863 (v := v) (b := b) hn1
    refine w063812.smul _ (this.mono ?_)
    exact_mod_cast hw.le

private lemma w063812.w106713 (hm : w347475 m w) (h1 : w063812 m w 0 1)
    (ha : 0 < a) {u : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : w063812 m w a u)
    (hP : w707149 a b u v P) {d : ℤ} {z : L⸨X⸩}
    (hz : w063812 (w081184 m v a) (w363942 w a b) d z) :
    w063812 (w081184 m v a) (w363942 w a b) (d + b) (v * z) := by
  have hva := w286656 hm h1 ha hu hP
  obtain ⟨c, rfl, hc⟩ := hz
  rw [Finset.mul_sum]
  have w220495 : ∀ q : ι × Fin a,
      v * (c q * w081184 m v a q) = c q * (m q.1 * v ^ ((q.2 : ℕ) + 1)) := by
    intro q
    simp only [w081184]
    ring
  simp only [w220495]
  refine w063812.v201049 _ (fun q => ((w363942 w a b q : ℕ) : ℤ) + b) c
    (fun q => m q.1 * v ^ ((q.2 : ℕ) + 1)) (fun q _ => (hc q).mono (le_of_eq (by ring))) (fun q _ => ?_)
  obtain ⟨i, k, hk⟩ := q
  rcases Nat.lt_or_ge (k + 1) a with hk' | hk'
  · have := w666185 (m := w081184 m v a) (w := w363942 w a b) (i, ⟨k + 1, hk'⟩)
    refine (this.mono (le_of_eq ?_) : _)
    simp only [w363942]
    push_cast
    ring
  · have hka : k + 1 = a := by omega
    have := w063812.w548990     hm (w666185 i) hva
    show w063812 _ _ _ (m       i * v ^ (k + 1))
    rw [hka]
    refine this.mono (le_of_eq ?_)
    simp only [w363942]
    rw [← hka]
    push_cast
    ring

private lemma w063812.w070036 (hm : w347475 m w) (h1 : w063812 m w 0 1)
    (ha : 0 < a) {u : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : w063812 m w a u)
    (hP : w707149 a b u v P) (n : ℕ) {d : ℤ} {z : L⸨X⸩}
    (hz : w063812 (w081184 m v a) (w363942 w a b) d z) :
    w063812 (w081184 m v a) (w363942 w a b) (d + n * b) (v ^ n * z) := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    have := w063812.w106713 hm h1 ha hu hP ih
    rw [pow_succ', mul_assoc]
    refine this.mono (le_of_eq ?_)
    push_cast
    ring

end Adjoin

private lemma w976928.w339553 (F : w976928 L) {a b : ℕ} (ha : 0 < a)
    {u v : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : F.v251885 a u) (hP : w707149 a b u v P) :
    ∃ F' : w976928 L, Fintype.card F'.ι = Fintype.card F.ι * a ∧
      (∀ d z, F.v251885 d z → F'.v251885 d z) ∧ F'.v251885 b v := by
  refine ⟨@w976928.mk L _ (F.ι × Fin a) inferInstance (w081184 F.m v a)
    (w363942 F.w a b) ?_ ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, k, hk⟩ ⟨j, l, hl⟩
    have h := w063812.w070036 F.w655217 F.one_mem ha hu hP l
      ((F.w655217 i j).w578863 (v := v) (b := b) hk)
    have he : w081184 F.m v a (i, ⟨k, hk⟩) * w081184 F.m v a (j, ⟨l, hl⟩) =
        v ^ l * (F.m i * F.m j * v ^ k) := by
      simp only [w081184]
      ring
    rw [he]
    refine h.mono (le_of_eq ?_)
    simp only [w363942]
    push_cast
    ring
  · exact F.one_mem.v807101 ha
  · simp [Fintype.card_prod, Fintype.card_fin]
  · intro d z hz
    exact w063812.v807101 ha hz
  · have := w063812.w106713 F.w655217 F.one_mem ha hu hP (F.one_mem.v807101 ha)
    show w063812 _ _ _ _
    simpa using this

private lemma w387053 {g : ℕ} (C : w569116 L g) (hg : 0 < g) (hC : C.w184553) :
    ∀ n ≤ 2 * g, ∃ F : w976928 L, Fintype.card F.ι ≤ (2 * g) ^ (n + 1) ∧
      F.v251885 (2 * g : ℕ) (C.f (2 * g)) ∧ F.v251885 (2 * g + 1 : ℕ) (C.f (2 * g + 1)) ∧
      ∀ h < n, F.v251885 (2 * g + 1 : ℕ) (C.f (2 * g + 1) + C.f h) := by
  have ha : 0 < 2 * g := by omega
  have hb : 0 < 2 * g + 1 := by omega
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨F₀, w882551, w240005⟩ := w458353 (L := L)
    have hu : F₀.v251885 (2 * g : ℕ) (C.f (2 * g)) := by
      rw [hC.base.2.2]
      exact w240005 (2 * g)
    obtain ⟨P, hP⟩ := (hC.chain (2 * g) ⟨le_rfl, by omega⟩).2
    obtain ⟨F, hcard, hsub, w573381⟩ := F₀.w339553 ha hu hP
    refine ⟨F, ?_, hsub _ _ hu, w573381, fun h hh => absurd hh (Nat.not_lt_zero _)⟩
    rw [hcard, w882551]
    simp
  | succ n ih =>
    intro hn
    obtain ⟨F, hcard, hu, hy, w800715⟩ := ih (by omega)
    obtain ⟨P, hP⟩ := (hC.low n (by omega)).2
    obtain ⟨F', w439582, hsub, w573381⟩ := F.w339553 ha hu hP
    refine ⟨F', ?_, hsub _ _ hu, hsub _ _ hy, fun h hh => ?_⟩
    · rw [w439582, pow_succ]
      exact Nat.mul_le_mul_right _ hcard
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hh with hh | rfl
      · exact hsub _ _ (w800715 h hh)
      · exact w573381

private lemma w435219 {g : ℕ} (C : w569116 L g) (hg : 0 < g) (hC : C.w184553) :
    ∀ n ≤ 2 * g, ∃ F : w976928 L, Fintype.card F.ι ≤ (2 * g) ^ (2 * g + 1) * (4 * g) ^ n ∧
      F.v251885 (2 * g : ℕ) (C.f (2 * g)) ∧ (∀ h < 2 * g, F.v251885 (2 * g + 1 : ℕ) (C.f (2 * g + 1) + C.f h)) ∧
      ∀ j, 2 * g + 1 ≤ j → j ≤ 2 * g + 1 + n → F.v251885 j (C.f j) := by
  have w800715 := w387053 C hg hC (2 * g) le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨F, hcard, hu, hy, hl⟩ := w800715
    refine ⟨F, by simpa using hcard, hu, hl, fun j hj hj' => ?_⟩
    obtain rfl : j = 2 * g + 1 := by omega
    exact hy
  | succ n ih =>
    intro hn
    obtain ⟨F, hcard, hu, hl, hc⟩ := ih (by omega)
    have hj : 2 * g + 1 + n ∈ Set.Icc (2 * g) (4 * g) := ⟨by omega, by omega⟩
    obtain ⟨P, hP⟩ := (hC.chain _ hj).2
    obtain ⟨F', w439582, hsub, w573381⟩ :=
      F.w339553 (by omega) (hc (2 * g + 1 + n) (by omega) le_rfl) hP
    refine ⟨F', ?_, hsub _ _ hu, fun h hh => hsub _ _ (hl h hh), fun j hj1 hj2 => ?_⟩
    · rw [w439582, pow_succ (4 * g) n, ← mul_assoc]
      exact Nat.mul_le_mul hcard (by omega)
    · rcases Nat.lt_or_ge j (2 * g + 1 + n + 1) with h | h
      · exact hsub _ _ (hc j hj1 (by omega))
      · obtain rfl : j = 2 * g + 1 + n + 1 := by omega
        exact w573381

private lemma w718422 {g : ℕ} (C : w569116 L g) (hg : 0 < g) (hC : C.w184553) :
    ∃ F : w976928 L, Fintype.card F.ι ≤ (4 * g) ^ (4 * g + 1) ∧
      ∀ l ≤ 8 * g + 2, F.v251885 (4 * g + 1 + 2 * g * l : ℕ) (C.f l) := by
  obtain ⟨F, hcard, hu, hl, hc⟩ := w435219 C hg hC (2 * g) le_rfl
  have hle : ∀ d, d ≤ 4 * g + 1 → ∀ l, ((d : ℕ) : ℤ) ≤ ((4 * g + 1 + 2 * g * l : ℕ) : ℤ) :=
    fun d hd l => Nat.cast_le.2 (le_trans hd (Nat.le_add_right _ _))
  have key : ∀ l, F.v251885 (4 * g + 1 + 2 * g * l : ℕ) (C.f l) := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
    by_cases h1 : l < 2 * g
    · have := w063812.v121055 (hl l h1) (hc (2 * g + 1) le_rfl (by omega))
      rw [add_sub_cancel_left] at this
      exact w063812.mono (hle _ (by omega) l) this
    by_cases h2 : l = 2 * g
    · subst h2
      exact w063812.mono (hle _ (by omega) _) hu
    by_cases h3 : l ≤ 4 * g + 1
    · exact w063812.mono (hle _ h3 l) (hc l (by omega) (by omega))
    rw [hC.high l (by omega)]
    have w728137 : F.v251885 (4 * g + 1 + 2 * g * l : ℕ) (C.f (2 * g) * C.f (l - 2 * g)) := by
      refine w063812.mono ?_ (w063812.mul F.w655217 hu (ih _ (by omega)))
      have h4 : 2 * g * (l - 2 * g) + 2 * g ≤ 2 * g * l := by
        rw [← mul_add_one]
        exact Nat.mul_le_mul_left _ (by omega)
      rw [← Nat.cast_add]
      exact Nat.cast_le.2 (by omega)
    refine w063812.v121055 w728137 (w063812.v078602 _ _ fun k hk => w063812.smul _ ?_)
    have hk' : k < l := Finset.mem_range.1 hk
    refine w063812.mono (Nat.cast_le.2 ?_) (ih k hk')
    have : 2 * g * k ≤ 2 * g * l := Nat.mul_le_mul_left _ hk'.le
    omega
  refine ⟨F, ?_, fun l _ => key l⟩
  calc Fintype.card F.ι ≤ (2 * g) ^ (2 * g + 1) * (4 * g) ^ (2 * g) := hcard
    _ ≤ (4 * g) ^ (2 * g + 1) * (4 * g) ^ (2 * g) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (4 * g) ^ (4 * g + 1) := by
      rw [← pow_add]
      congr 1
      omega

private lemma w549228 {g N : ℕ} (hN : N ≤ (4 * g) ^ (4 * g + 1)) :
    N * (4 * g + 2) ^ 2 ≤ ex (ex (4 * g)) := by
  have hE : ∀ k, 1 ≤ k → k ≤ 4 * g + 2 → (4 * g + 2) ^ k ≤ ex (4 * g) := fun k hk hk' => by
    unfold ex
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : N ≤ ex (4 * g) :=
    hN.trans ((Nat.pow_le_pow_left (by omega) _).trans (hE _ (by omega) (by omega)))
  have h2 : (4 * g + 2) ^ 2 ≤ ex (4 * g) := hE 2 (by omega) (by omega)
  calc N * (4 * g + 2) ^ 2 ≤ ex (4 * g) * ex (4 * g) := Nat.mul_le_mul h1 h2
    _ ≤ (ex (4 * g) + 2) ^ 2 := by nlinarith
    _ ≤ ex (ex (4 * g)) := by
      unfold ex
      exact Nat.pow_le_pow_right (by omega) (by omega)

theorem w922129 : w085908 := by
  intro w579418 L _ g C hg hC i hi j hj
  obtain ⟨F, hcard, hf⟩ := w718422 C hg hC
  have w220781 : F.v251885 ((4 * g + 2) ^ 2 : ℕ) (C.w433116 i j) := by
    unfold w569116.w433116
    refine w063812.v121055 ?_ (w063812.v078602 _ _ fun l hl => w063812.smul _ ?_)
    · refine w063812.mono ?_ (w063812.mul F.w655217 (hf i (by omega)) (hf j (by omega)))
      push_cast
      nlinarith
    · have hl' : l ≤ 8 * g + 2 := by simp at hl; omega
      refine w063812.mono ?_ (hf      l hl')
      push_cast
      nlinarith
  have hmul : ∀ k, w063812 F.m F.w (F.w k + (4 * g + 2) ^ 2 : ℕ) (C.w433116 i j * F.m k) := by
    intro k
    refine w063812.mono ?_ (w063812.mul F.w655217 w220781 (w666185 k))
    push_cast
    omega
  choose A hA w526915 using hmul
  have w713276 : ∃ k, F.m k ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    obtain ⟨c, hc, -⟩ := F.one_mem
    simp [hcon] at hc
  have key := w579418 L F.ι F.m F.w (C.w433116 i j) ((4 * g + 2) ^ 2) (Matrix.of A) w713276
    (fun k => by simpa using hA k) (fun k l n hn => by
      have := w526915 k l n (by simpa using hn)
      push_cast at this ⊢
      omega)
  calc (C.w433116 i j).order ≤ (Fintype.card F.ι * (4 * g + 2) ^ 2 : ℕ) := by exact_mod_cast key
    _ ≤ (ex (ex (4 * g)) : ℕ) := by exact_mod_cast w549228 hcard

end w439130.w705092.w541206.v228379
