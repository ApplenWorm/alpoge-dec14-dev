import P.M29179

noncomputable section

namespace w439130.w165290

open Classical w439130.w469703 w439130.w057554 w439130.w559789
open Equiv

namespace w880159

section
theorem w159508 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a ≤ b ↔ w553964 a < w553964 b ∨ (w553964 a = w553964 b ∧ w875373 b ≤ w875373
    a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [w553964, w875373, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
      WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem w089301 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : w553964 a = w553964 b) (h' : w875373 a = w875373 b) : a = b :=
  le_antisymm ((w159508 ha hb).2 (.inr ⟨h, h'.ge⟩)) ((w159508 hb ha).2 (.inr ⟨h.symm, h'.le⟩))

theorem w589295 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a < b ↔ w553964 a < w553964 b ∨ (w553964 a = w553964 b ∧ w875373 b < w875373
    a) := by
  rw [← not_le, w159508 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (w553964 a) (w553964 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem w309752 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a * b) = w553964 a + w553964 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, w553964, WithZero.coe_ne_zero, dif_neg, not_false_eq_true,
      WithZero.unzero_coe]
  rfl

theorem w295601 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (a * b) = w875373 a + w875373 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, w875373, WithZero.coe_ne_zero, dif_neg, not_false_eq_true,
      WithZero.unzero_coe]
  exact neg_add _ _

theorem w094607 : w553964 1 = 0 := by have := w309752 one_ne_zero one_ne_zero; simp at this; exact this
theorem w291038 : w875373 1 = 0 := by have := w295601 one_ne_zero one_ne_zero; simp at this; exact this
theorem w814998 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w553964 (a ^ n) = n * w553964 a := by
  induction n with
  | zero => simp [w094607]
  | succ n h => rw [pow_succ, w309752 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem w650837 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w875373 (a ^ n) = n * w875373 a := by
  induction n with
  | zero => simp [w291038]
  | succ n h => rw [pow_succ, w295601 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem w259413 (r : ℝ) : ∃ Y : Γ, Y ≠ 0 ∧ w553964 Y = r ∧ w875373 Y = 0 :=
  ⟨((Multiplicative.ofAdd (toLex (r, 0)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ), WithZero.coe_ne_zero, by
      simp [w553964], by simp [w875373]⟩

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem w749994 (N : ℕ) (L : List F) : (w111896 N L).Finite := by
  have h : {e : Fin L.length → ℤ | ∀ i, e i ∈ Set.Icc (-(N : ℤ)) N}.Finite :=
    Set.Finite.pi' fun _ => Set.finite_Icc _ _
  refine (h.image fun e => ∏ i, L.get i ^ e i).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => abs_le.1 (he i), rfl⟩

theorem w439672 {N : ℕ} (hN : 0 < N) {L : List F} {a : F} (ha : a ∈ L) : a ∈ w111896 N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp; omega
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem w467370 {N : ℕ} (hN : 0 < N) {L : List F} {a b : F} (ha : a ∈ L) (hb : b ∈ L) (h0 : b
    ≠ 0) :
    a / b ∈ w111896 N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem w411942 (u : Fin 4 → F) : (w559789.v929462 u).Finite :=
  ((Set.finite_range u).union (Set.finite_range fun c : Fin 4 × Fin 4 => u c.1 + u c.2)).subset <|
      by
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    exacts [.inl ⟨i, rfl⟩, .inr ⟨(i, j), rfl⟩]

theorem w009693 (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ w559789.w083519
    D δ u := by
  unfold w559789.w083519
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i,
      rfl⟩)))

theorem v323729 {D : Derivation K F F} {δ : F → F} {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {w v :
    Valuation F Γ}
    (h : ∀ g ∈ w559789.w982453 D δ u, w875373 (w g) = w875373 (v g) ∧ (w g ≤ 1 → v g ≤ 1)) (i : Fin 4) : v121985 w u i
        = v121985 v u i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have w573381 : n746359 v u = v (u j) := by
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.le_sup (f := fun i => v (u i))
        (Finset.mem_univ j))
    have h1 := (h _ (w467370 (by norm_num) (w009693 D δ u k) (w009693 D δ u j) (hu
        j))).2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu j])), div_le_one₀ (zero_lt_iff.2
        (by simp [hu j]))] at h1
    exact h1 (hj ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k))
  have e := fun k => (h _ (w439672 (by norm_num) (w009693 D δ u k))).1
  unfold v121985
  rw [w573381, show n746359 w u = w (u j) from hj, e, e]

variable {D : Derivation K F F}

theorem w283269 {p : ℕ} (S : v895175 p K F D) (d : S.Dir) {g h : F} (H : S.w579066 g < S.w579066 h) : S.w d g
    < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [w589295 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.w342915, S.w342915]; exact lt_irrefl _)

theorem w091661 {ι : Type} {f : ι → ℤ} (hf : f.support.Finite) (h0 : ∀ i, 0 ≤ f i) (hs : ∑ᶠ
    i, f i ≤ 0)
    (i : ι) : f i = 0 :=
  le_antisymm ((single_le_finsum i hf h0).trans hs) (h0 i)

variable {B : Set F} {T : (F → F) → (F → F) → Set F} (C : w280684 D B T)

theorem w780093 (P : C.V → Prop) (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x)
    (y : C.V) :
    P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem w663540 (val : (Σ x, (C.S x).Dir) → Γ) (b : ℝ → Prop) (hb : ∀ r s, b r → r ≤ s → b s)
    (h1 : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (w553964 (val ⟨x, d⟩)) → (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ w553964 (val ⟨x, d'⟩) =
        w553964 (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ w875373 (val ⟨x, d'⟩)) → ∀ d', w875373 (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ w553964 (val e') = w553964 (val e) -
        l * w875373 (val e))
    (h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ w875373 (val e)) {e0} (n0 : val e0 ≠ 0) (w277002 : b (w553964 (val e0))) :
    ∃ Y, Y ≠ 0 ∧ w875373 Y = 0 ∧ ∀ e, val e = Y := by
  have := C.finite
  let A : Set C.V := {x | ∃ d, val ⟨x, d⟩ ≠ 0 ∧ b (w553964 (val ⟨x, d⟩))}
  let m : C.V → ℝ := fun x => if h : x ∈ A then w553964 (val ⟨x, h.choose⟩) else 0
  have hm : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (w553964 (val ⟨x, d⟩)) → m x = w553964 (val ⟨x, d⟩) := fun x d n c => by
    have h : x ∈ A := ⟨d, n, c⟩
    simp only [m, dif_pos h]
    exact ((h1 x d n c).1 _).2
  obtain ⟨x0, ⟨d0, n1, w747348⟩, hx⟩ := Set.exists_max_image A m (Set.toFinite _) ⟨e0.1, e0.2, n0, w277002⟩
  rw [hm x0 d0 n1 w747348] at hx
  set M := w553964 (val ⟨x0, d0⟩)
  have top : ∀ x, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ w553964 (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ w553964 (val ⟨x, d⟩) = M ∧ w875373 (val ⟨x, d⟩) = 0 := by
    rintro x ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x d n (c ▸ w747348)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    rcases h3 ⟨x, d'⟩ with ⟨e', he⟩ | h
    · obtain ⟨n', l, hl, el⟩ := h2 _ _ he (p d').1
      by_contra hn
      have : (w875373 (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < w553964 (val e') := by rw [el, (p d').2, c]; nlinarith
      have w128421 := hb _ _ w747348 lt.le
      exact absurd (hm e'.1 e'.2 n' w128421 ▸ hx e'.1 ⟨e'.2, n', w128421⟩) (not_le.2 lt)
    · exact h
  have all := w780093 C (fun x => ∃ d, val ⟨x, d⟩ ≠ 0 ∧ w553964 (val ⟨x, d⟩) = M) (fun e e' he h =>
      by
    obtain ⟨n, c, o⟩ := top _ h e.2
    obtain ⟨n', l, -, el⟩ := h2 _ _ he n
    exact ⟨e'.2, n', by rw [el, show w875373 (val e) = 0 from o, show w553964 (val e) = M from c]; simp⟩) ⟨d0,
        n1, rfl⟩
  have w012489 := (top _ (all x0) d0).2.2
  exact ⟨_, n1, w012489, fun e => have ⟨n, c, o⟩ := top _ (all e.1) e.2; w089301 n n1 c (o.trans
      w012489.symm)⟩

theorem w620796 {e e'} (he : C.Edge e e') {g : F} (hg : g ∈ T ((C.S e.1).δ e.2) (C.q e.1 e.2))
    (n : (C.S e.1).w e.2 g ≠ 0) : (C.S e'.1).w e'.2 g ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      w553964 ((C.S e'.1).w e'.2 g) = w553964 ((C.S e.1).w e.2 g) - l * w875373 ((C.S e.1).w e.2 g) :=
  have ⟨_, _, l, hl, h⟩ := C.edge e e' he
  ⟨by simpa using n, l, hl, (h g hg).2.1⟩

theorem w499819 {u : Fin 4 → F} (s : w559789.w897359 D u) (σ : Equiv.Perm (Fin 4)) : w559789.w897359 D (u ∘ σ)
    where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  w727026 := have ⟨i, j, h⟩ := s.w727026; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w336489 {u : Fin 4 → F} (s : w559789.w897359 D u) (hB : w559789.v929462 u ⊆ B) (x : C.V) : Nonempty
    (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.w727026
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  w780093 C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem w971804 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E : F) :
    v885041 w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold v885041
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring
end

theorem w763456 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : v895175 2 K F D) (hS : ¬ w492574 u S) (d : S.Dir)
    (k : Fin 4) : S.w579066 (u k) = n746359 S.w579066 u ↔ ∀ m, S.w d (u m) ≤ S.w d (u k) := by
  have h1 : ∀ c : K, S.w579066 (algebraMap K F c) ≤ 1 → S.w d (algebraMap K F c) ≤ 1 := by
    intro c h
    rcases eq_or_ne (algebraMap K F c) 0 with h0 | h0
    · simp [h0]
    have n0 : S.w579066 (algebraMap K F c) ≠ 0 := by simpa using h0
    have nd : S.w d (algebraMap K F c) ≠ 0 := by simpa using h0
    rw [w159508 n0 one_ne_zero] at h
    rw [w159508 nd one_ne_zero, S.size, S.const, w291038]
    rcases h with h | h
    · exact .inl h
    · exact .inr ⟨h.1, le_rfl⟩
  have h2 : ∀ g, S.w579066 g < 1 → S.w d g < 1 := fun g h => by
    simpa using w283269 S d (g := g) (h := 1) (by simpa using h)
  have hle : ∀ m, S.w579066 (u m) ≤ n746359 S.w579066 u := fun m =>
    Finset.le_sup (f := fun i => S.w579066 (u i)) (Finset.mem_univ m)
  have pos : ∀ m, 0 < S.w d (u m) := fun m => zero_lt_iff.2 (by simpa using hu m)
  unfold w492574 at hS
  push Not at hS
  constructor
  · intro hk m
    by_cases hm : S.w579066 (u m) = n746359 S.w579066 u
    · obtain ⟨c, hc⟩ := hS k m hk
      have g1 : S.w579066 (u m / u k) = 1 := by
        rw [map_div₀, hm, hk, div_self]
        rw [← hk]; simpa using hu k
      have c1 : S.w579066 (algebraMap K F c) ≤ 1 := by
        have := S.w579066.map_sub (u m / u k) (u m / u k - algebraMap K F c)
        rw [sub_sub_cancel, g1] at this
        exact this.trans (max_le le_rfl hc.le)
      have := S.w d |>.map_add (u m / u k - algebraMap K F c) (algebraMap K F c)
      rw [sub_add_cancel] at this
      have h3 := this.trans (max_le (h2 _ hc).le (h1 c c1))
      rwa [map_div₀, div_le_one₀ (pos k)] at h3
    · have lt : S.w579066 (u m) < S.w579066 (u k) := hk ▸ lt_of_le_of_ne (hle m) hm
      exact (w283269 S d lt).le
  · intro h
    by_contra hk
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.w579066 (u i)
    have lt : S.w579066 (u k) < S.w579066 (u i) := by
      have : S.w579066 (u i) = n746359 S.w579066 u := hi.symm
      exact this ▸ lt_of_le_of_ne (hle k) hk
    exact absurd (h i) (not_le.2 (w283269 S d lt))

theorem w253623 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : w559789.w897359 D u) {B : Set F} (hB : w257818 D u ⊆ B)
    (C : w280684 D B fun δ _ => v013067 D δ u) : ∃ x, w492574 u (C.S x) := by
  by_contra hno
  push Not at hno
  have hu := hs.ne
  have hmem : ∀ (δ : F → F) (m k : Fin 4), u m / u k ∈ v013067 D δ u := fun δ m k =>
    w467370 (by norm_num) (List.mem_append_left _ (w009693 D δ u m))
      (List.mem_append_left _ (w009693 D δ u k)) (hu k)
  have conv : ∀ (w : Valuation F Γ) (m k : Fin 4), w (u m / u k) ≤ 1 ↔ w (u m) ≤ w (u k) :=
    fun w m k => by rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hu k))]
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (C.S C.root).w579066 (u i)
  have top : ∀ x, (C.S x).w579066 (u i) = n746359 (C.S x).w579066 u := by
    intro x
    refine w780093 C (fun x => (C.S x).w579066 (u i) = n746359 (C.S x).w579066 u) (fun e e' he h => ?_)
      (x := C.root) hi.symm x
    obtain ⟨-, -, len, -, H⟩ := C.edge e e' he
    have a := (w763456 hu _ (hno e.1) e.2 i).1 h
    refine (w763456 hu _ (hno e'.1) e'.2 i).2 fun m => ?_
    exact (conv _ m i).1 (((H _ (hmem _ m i)).2.2).1 ((conv _ m i).2 (a m)))
  have hD : ∀ m, D (u i / u m) = 0 := by
    intro m
    by_contra hD
    obtain ⟨x, d, lt⟩ := C.full _ (hB (.inl (.inl ⟨i, rfl⟩))) _ (hB (.inl (.inl ⟨m, rfl⟩))) hD
    exact absurd ((w763456 hu _ (hno x) d i).1 (top x) m) (not_le.2 lt)
  obtain ⟨a, b, hab⟩ := hs.w727026
  apply hab
  have e : u a / u b = (u i / u b) / (u i / u a) := by
    have := hu a; have := hu b; have := hu i; field_simp
  rw [e, Derivation.leibniz_div, hD, hD]
  simp

theorem w661927 {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ w875373 a' = -w875373 a ∧ w553964 a' = w553964 a - len * w875373 a)
    (hb : (b = 0 ↔ b' = 0) ∧ w875373 b' = -w875373 b ∧ w553964 b' = w553964 b - len * w875373 b) :
    (a * b = 0 ↔ a' * b' = 0) ∧ w875373 (a' * b') = -w875373 (a * b) ∧
      w553964 (a' * b') = w553964 (a * b) - len * w875373 (a * b) := by
  by_cases h0 : a = 0 ∨ b = 0
  · have w918091 : a' = 0 ∨ b' = 0 := h0.imp ha.1.1 hb.1.1
    have e1 : a * b = 0 := mul_eq_zero.2 h0
    have e2 : a' * b' = 0 := mul_eq_zero.2 w918091
    rw [e1, e2]
    simp [w875373, w553964]
  · rw [not_or] at h0
    have na' : a' ≠ 0 := fun h => h0.1 (ha.1.2 h)
    have w011662 : b' ≠ 0 := fun h => h0.2 (hb.1.2 h)
    refine ⟨⟨fun h => absurd h (mul_ne_zero h0.1 h0.2),
      fun h => absurd h (mul_ne_zero na' w011662)⟩, ?_, ?_⟩
    · rw [w295601 na' w011662, w295601 h0.1 h0.2, ha.2.1, hb.2.1]; ring
    · rw [w309752 na' w011662, w309752 h0.1 h0.2, w295601 h0.1 h0.2, ha.2.2, hb.2.2]; push_cast; ring

theorem w376821 {len : ℝ} {a a' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ w875373 a' = -w875373 a ∧ w553964 a' = w553964 a - len * w875373 a) (n : ℕ) :
    (a ^ n = 0 ↔ a' ^ n = 0) ∧ w875373 (a' ^ n) = -w875373 (a ^ n) ∧
      w553964 (a' ^ n) = w553964 (a ^ n) - len * w875373 (a ^ n) := by
  induction n with
  | zero => simp [w291038, w094607]
  | succ n ih => rw [pow_succ, pow_succ]; exact w661927 ih ha

theorem w289090 {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ w875373 a' = -w875373 a ∧ w553964 a' = w553964 a - len * w875373 a)
    (hb : (b = 0 ↔ b' = 0) ∧ w875373 b' = -w875373 b ∧ w553964 b' = w553964 b - len * w875373 b) (nb : b ≠ 0) :
    (a / b = 0 ↔ a' / b' = 0) ∧ w875373 (a' / b') = -w875373 (a / b) ∧
      w553964 (a' / b') = w553964 (a / b) - len * w875373 (a / b) := by
  have w011662 : b' ≠ 0 := fun h => nb (hb.1.2 h)
  have inv : ∀ c : Γ, c ≠ 0 → w875373 c⁻¹ = -w875373 c ∧ w553964 c⁻¹ = -w553964 c := fun c hc => by
    have h1 := w295601 (inv_ne_zero hc) hc
    have h2 := w309752 (inv_ne_zero hc) hc
    rw [inv_mul_cancel₀ hc, w291038] at h1
    rw [inv_mul_cancel₀ hc, w094607] at h2
    exact ⟨by linarith, by linarith⟩
  have hi : (b⁻¹ = 0 ↔ b'⁻¹ = 0) ∧ w875373 b'⁻¹ = -w875373 b⁻¹ ∧
      w553964 b'⁻¹ = w553964 b⁻¹ - len * w875373 b⁻¹ := by
    refine ⟨by simp [nb, w011662], ?_, ?_⟩
    · rw [(inv b nb).1, (inv b' w011662).1, hb.2.1]
    · rw [(inv b nb).2, (inv b' w011662).2, (inv b nb).1, hb.2.2]; push_cast; ring
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact w661927 ha hi

theorem w227388 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : w559789.w897359 D u) (w w' : Valuation F Γ) (δ : F → F)
    (len : ℝ) (H : ∀ g ∈ v013067 D δ u, w875373 (w' g) = -w875373 (w g) ∧
      w553964 (w' g) = w553964 (w g) - len * w875373 (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1))
    (b : Fin 4 → F) (hb : b ∈ [u, w023256 u]) :
    w875373 (w680947 D w' δ b) = -w875373 (w680947 D w δ b) ∧
      w553964 (w680947 D w' δ b) = w553964 (w680947 D w δ b) - len * w875373 (w680947 D w δ b) := by
  have G : ∀ g ∈ v013067 D δ u, (w g = 0 ↔ w' g = 0) ∧ w875373 (w' g) = -w875373 (w g) ∧
      w553964 (w' g) = w553964 (w g) - len * w875373 (w g) := fun g hg =>
    ⟨by simp, (H g hg).1, (H g hg).2.1⟩
  have mu : ∀ i, u i ∈ v013067 D δ u := fun i =>
    w439672 (by norm_num) (List.mem_append_left _ (w009693 D δ u i))
  have hA : ∀ i j, w (u i) < w (u j) ↔ w' (u i) < w' (u j) := fun i j => by
    have h := (H _ (w467370 (by norm_num) (List.mem_append_left _ (w009693 D δ u j))
      (List.mem_append_left _ (w009693 D δ u i)) (hs.ne i))).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i])),
      div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i]))] at h
    rw [← not_le, ← not_le, h]
  have hB : ∀ i j, w (u i) ≤ w (u j) ↔ w' (u i) ≤ w' (u j) := fun i j => by
    rw [← not_lt, ← not_lt, hA]
  obtain ⟨ρ, rfl⟩ : ∃ ρ : Perm (Fin 4), b = u ∘ ρ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨1, rfl⟩
    · refine ⟨swap 0 2 * swap 1 3, funext fun i => ?_⟩
      fin_cases i <;> simp [w023256, Equiv.swap_apply_def]
  have w066416 : w859662 w (u ∘ ρ) = w859662 w' (u ∘ ρ) := by
    simp only [w859662, Function.comp_apply, hA]
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), w859662 w (u ∘ ρ) = u ∘ τ := by
    unfold w859662
    split_ifs
    · exact ⟨ρ * swap 0 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * swap 0 1 * 1, rfl⟩
    · exact ⟨ρ * 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * 1 * 1, rfl⟩
  unfold w680947
  rw [← w066416, hτ]
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w ((u ∘ τ) i)
  have hn : n746359 w (u ∘ τ) = w (u (τ k)) := hk
  have hn' : n746359 w' (u ∘ τ) = w' (u (τ k)) :=
    le_antisymm (Finset.sup_le fun i _ => (hB _ _).1
      (hk ▸ Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ i)))
      (Finset.le_sup (f := fun i => w' ((u ∘ τ) i)) (Finset.mem_univ k))
  have my : ∀ c ∈ ({1 / 7, 0} : Set F), w281531 D δ (u ∘ τ) c ∈ v013067 D δ u := fun c hc => by
    refine w439672 (by norm_num) (List.mem_append_right _ (List.mem_flatMap.2
      ⟨⇑τ, by simp, ?_⟩))
    rcases hc with rfl | rfl <;> simp
  unfold w822701
  rw [hn, hn']
  simp only [Function.comp_apply, map_mul, map_pow, hA]
  have gy := G _ (my (if w' (u (τ 0)) < w' (u (τ 1)) then 1 / 7 else 0) (by split_ifs <;> simp))
  have r := w289090 (w661927 (w661927 (G _ (mu (τ 0)))
    (G _ (mu (τ 1)))) (w376821 gy 4)) (w376821 (G _ (mu (τ k))) 2)
    (pow_ne_zero _ (by simp [hs.ne]))
  exact ⟨r.2.1, r.2.2⟩

theorem w246540 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : w559789.w897359 D u) {B : Set F}
    (C : w280684 D B fun δ _ => v013067 D δ u) (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e') :
    ∃ len : ℝ, 0 < len ∧ ∀ b ∈ [u, w023256 u],
      w875373 (w680947 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b) = -w875373 (w680947 D ((C.S e.1).w e.2) ((C.S e.1).δ
               e.2) b) ∧
      w553964 (w680947 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b) = w553964 (w680947 D ((C.S e.1).w e.2) ((C.S e.1).δ
               e.2) b) - len * w875373 (w680947 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) b) := by
  obtain ⟨hδ, -, len, hlen, H⟩ := C.edge e e' he
  refine ⟨len, hlen, fun b hb => ?_⟩
  rw [← hδ]
  exact w227388 hs _ _ _ len (fun g hg => H g hg) b hb

theorem w444884 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w859662 w (w023256 u) = w023256 (w859662 w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [w859662, w023256, h1, h2, Equiv.swap_apply_def]

theorem w140962 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (R : Subalgebra K F) (w : Valuation F Γ) (δ : F → F)
    (hR : ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R ∧ 0 ≤ w875373 (w g)) (s : Fin 4 → F)
    (hs : ∀ i, s i ∈ R ∧ (s i)⁻¹ ∈ R) (hl : (lam D s)⁻¹ ∈ R) : 0 ≤ w875373 (w822701 D w δ s) := by
  have hc : ∀ c : K, algebraMap K F c ∈ R := R.algebraMap_mem
  have h2 : (2 : F) ∈ R := by have := hc 2; rwa [map_ofNat] at this
  have h2' : (2 : F)⁻¹ ∈ R := by have := hc 2⁻¹; rwa [map_inv₀, map_ofNat] at this
  have hd : ∀ a b : F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb => by
    rw [div_eq_mul_inv]; exact R.mul_mem ha hb
  have w157548 : ∀ i j, s i / s j ∈ R ∧ (s i / s j)⁻¹ ∈ R := fun i j => by
    rw [inv_div]
    exact ⟨hd _ _ (hs i).1 (hs j).2, hd _ _ (hs j).1 (hs i).2⟩
  have hom : ∀ i j, v407895 D (s i / s j) ∈ R := fun i j => hd _ _ (hR _ (w157548 i j).1).1 (w157548 i j).2
  have htA : w563421 D s ∈ R := hd _ _ (hom 0 1) hl
  have w257781 : w721339 D δ s ∈ R := by
    have a := w157548 0 1
    have b := w157548 1 3
    refine hd _ _ (hd _ _ (hd _ _ (R.sub_mem (R.mul_mem (hR _ a.1).2.1 (hR _ b.1).1)
      (R.mul_mem (hR _ b.1).2.1 (hR _ a.1).1)) ?_) h2') hl
    rw [mul_inv]; exact R.mul_mem a.2 b.2
  have hyc : ∀ c : F, c ∈ R → w281531 D δ s c ∈ R := fun c hc' => by
    have b := w157548 1 3
    exact R.add_mem (R.sub_mem (hR _ htA).2.1 (hd _ _ (R.mul_mem (hd _ _ (hR _ b.1).2.1 b.2)
      (hR _ htA).1) hl)) (R.mul_mem (R.mul_mem (R.mul_mem hc' htA) h2) w257781)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (s i)
  unfold w822701
  rw [show n746359 w s = w (s j) from hj, ← map_pow, ← map_div₀]
  refine (hR _ (hd _ _ (R.mul_mem (R.mul_mem (hs 0).1 (hs 1).1) (R.pow_mem (hyc _ ?_) 4)) ?_)).2.2
  · split_ifs
    · have := hc (1 / 7); rwa [map_div₀, map_one, map_ofNat] at this
    · exact R.zero_mem
  · rw [← inv_pow]; exact R.pow_mem (hs j).2 2

theorem w630630 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : w559789.w897359 D u) (hu : w985607 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : w257818 D u ⊆ B) (C : w280684 D B fun δ _ => v013067 D δ u) {L Θ : Γ}
    (hN : ∀ x, w582286 u (C.S x) L Θ) (w512847 : ∀ x, w526652 u (C.S x) Θ) (w478534 : w938812) (x : C.V) (d : (C.S
        x).Dir)
    (hd : ¬ ∃ e', C.Edge ⟨x, d⟩ e') : ∀ b ∈ [u, w023256 u], 0 ≤ w875373 (w680947 D ((C.S x).w d) ((C.S x).δ d)
        b) := by
  intro b hb
  have hb' : b = u ∨ b = w023256 u := by simpa using hb
  rcases C.kinds x d with h | h | h
  · exact absurd h hd
  · obtain ⟨R, hB', hR⟩ := h
    have hlist : ∀ i, ∃ k, b i = u k := fun i => by
      rcases hb' with rfl | rfl
      · exact ⟨i, rfl⟩
      · fin_cases i
        exacts [⟨2, by simp [w023256]⟩, ⟨3, by simp [w023256]⟩, ⟨0, by simp [w023256]⟩,
          ⟨1, by simp [w023256]⟩]
    have w066416 : ∀ i, ∃ k, w859662 ((C.S x).w d) b i = u k := fun i => by
      simp only [w859662, Function.comp_apply]; exact hlist _
    have hu' : ∀ k, u k ∈ R ∧ (u k)⁻¹ ∈ R := fun k =>
      hB' _ (hB (Set.mem_union_left _ (Or.inl ⟨k, rfl⟩)))
    obtain ⟨a, ha⟩ := w066416 1
    obtain ⟨c, hc⟩ := w066416 3
    have hl : lam D (w859662 ((C.S x).w d) b) = v407895 D (u a / u c) := by unfold lam; rw [ha, hc]
    refine w140962 R _ _ (fun g hg => ⟨(hR g hg).1, (hR g hg).2.1, (hR g hg).2.2.2⟩) _
      (fun i => ?_) ?_
    · obtain ⟨k, hk⟩ := w066416 i; rw [hk]; exact hu' k
    · rw [hl]; exact (hB' _ (hB (Set.mem_union_right _ (Or.inl ⟨a, c, rfl⟩)))).2
  · have h2 := w478534 K F D u hs (C.S x) L Θ (hN x) hu d (C.q x d) h
    unfold w680947
    rcases hb' with rfl | rfl
    · exact (h2 _ (by simp)).2.1
    · rw [w444884]; exact (h2 _ (by simp)).2.1

theorem w619760 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  intro h
  apply two_ne_zero (α := K)
  apply (algebraMap K F).injective
  rw [map_ofNat, h, map_zero]

theorem w767266 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (g : F) (a : Fin 4 → F) : w875373 (S.w579066 g / n746359 S.w579066 a ^ 2) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    fun i => S.w579066 (a i)
  unfold n746359
  rw [hi, ← map_pow, ← map_div₀]
  exact S.w342915 _

theorem w626061 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (u : Fin 4 → F) : w875373 (w580876 D S.w579066 S.δ0 u) = 0 := by
  unfold w580876
  rcases max_choice (w680947 D S.w579066 S.δ0 u) (w680947 D S.w579066 S.δ0 (w023256 u)) with h | h <;> rw [h] <;>
    · unfold w680947 w822701; exact w767266 S _ _

theorem w242383 {a Y : Γ} (ha : a ≠ 0) : w553964 a ≤ w553964 (max a Y) := by
  have hm : max a Y ≠ 0 := ((zero_lt_iff.2 ha).trans_le (le_max_left _ _)).ne'
  rcases (w159508 ha hm).1 (le_max_left _ _) with h | h
  · exact h.le
  · exact h.1.le

theorem w918959 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {B : Set F} (C : w280684 D B fun δ _ => v013067 D δ u)
    (y z : C.V) : (C.S y).w579066 2 = (C.S z).w579066 2 := by
  have h2 := w619760 (K := K) (F := F)
  have hc : ∀ x d, w875373 ((C.S x).w d 2) = 0 := fun x d => by
    have := (C.S x).const d 2
    rwa [map_ofNat] at this
  refine w780093 C (fun x => (C.S x).w579066 2 = (C.S z).w579066 2) (fun e e' he h => ?_) rfl y
  have hm : (2 : F) ∈ v013067 D ((C.S e.1).δ e.2) u := by
    unfold v013067
    exact w439672 (by norm_num) (List.mem_append_left _ (by unfold w559789.w083519; simp))
  have n : (C.S e.1).w e.2 2 ≠ 0 := by simpa using h2
  obtain ⟨-, l, -, hl⟩ := w620796 C he hm n
  rw [← h]
  refine w089301 (by simpa using h2) (by simpa using h2) ?_ (by rw [(C.S _).w342915, (C.S _).w342915])
  rw [← (C.S e'.1).size e'.2, hl, hc, (C.S e.1).size]
  simp


theorem w700041 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : w559789.w897359 D u) (hu : w985607 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : w257818 D u ⊆ B) (C : w280684 D B fun δ _ => v013067 D δ u) {L Θ : Γ}
    (hN : ∀ x, w582286 u (C.S x) L Θ) (w512847 : ∀ x, w526652 u (C.S x) Θ) (w299347 : w731940) (w478534 : w938812) (x : C.V)
    (hx : ∀ y, w580876 D (C.S y).w579066 (C.S y).δ0 u ≤ w580876 D (C.S x).w579066 (C.S x).δ0 u) : w749538 u (C.S x) Θ := by
  have h2 := w619760 (K := K) (F := F)
  have hw := w918959 C
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have w404670 : (C.S x).w579066 2 ^ 4 * Θ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simpa using h2)) (pow_ne_zero _ hΘ)
  have w083031 : ∀ y, (C.S y).w579066 2 ^ 4 * Θ ^ 2 = (C.S x).w579066 2 ^ 4 * Θ ^ 2 := fun y => by rw [hw y x]
  obtain ⟨z, hz⟩ := w253623 hs hB C
  have w171548 : (C.S x).w579066 2 ^ 4 * Θ ^ 2 ≤ w580876 D (C.S x).w579066 (C.S x).δ0 u :=
    (w083031 z).symm.le.trans (((w299347 K F D u hs (C.S z) L Θ (hN z) (w512847 z)).1 hz).trans (hx z))
  have w646646 : w580876 D (C.S x).w579066 (C.S x).δ0 u ≠ 0 := ((zero_lt_iff.2 w404670).trans_le w171548).ne'
  have w008207 := w626061 (C.S x) u
  have key : ∀ y, ∃ Y : Γ, Y ≠ 0 ∧ ∀ d, ∀ b ∈ [u, w023256 u],
      w553964 (max (w680947 D ((C.S y).w d) ((C.S y).δ d) b) Y) ≤ w553964 (w580876 D (C.S x).w579066 (C.S x).δ0 u) := by
    intro y
    obtain ⟨Y, w597482, -, w185478, hY⟩ := (w299347 K F D u hs (C.S y) L Θ (hN y) (w512847 y)).2
    refine ⟨Y, w597482, fun d b hb => ?_⟩
    rw [hY d b hb]
    have hyb : w680947 D (C.S y).w579066 (C.S y).δ0 b ≤ w580876 D (C.S y).w579066 (C.S y).δ0 u := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hle : max (w680947 D (C.S y).w579066 (C.S y).δ0 b) Y ≤ w580876 D (C.S x).w579066 (C.S x).δ0 u :=
      max_le (hyb.trans (hx y)) (w185478.le.trans (max_le (hx y) ((w083031 y).le.trans w171548)))
    have hm0 : max (w680947 D (C.S y).w579066 (C.S y).δ0 b) Y ≠ 0 :=
      ((zero_lt_iff.2 w597482).trans_le (le_max_right _ _)).ne'
    rcases (w159508 hm0 w646646).1 hle with h | h
    · exact h.le
    · exact h.1.le
  refine ⟨w171548, fun d => ?_⟩
  have hb : ∀ b ∈ [u, w023256 u],
      w680947 D ((C.S x).w d) ((C.S x).δ d) b ≤ w580876 D (C.S x).w579066 (C.S x).δ0 u := by
    intro b hb
    by_contra hlt
    rw [not_le] at hlt
    have ha : w680947 D ((C.S x).w d) ((C.S x).δ d) b ≠ 0 := (zero_le.trans_lt hlt).ne'
    obtain ⟨Y, -, hY⟩ := key x
    have l1 := (w242383 (Y := Y) ha).trans (hY d b hb)
    rcases (w589295 w646646 ha).1 hlt with h | ⟨heq, ho⟩
    · linarith
    rw [w008207] at ho
    by_cases he : ∃ e', C.Edge ⟨x, d⟩ e'
    · obtain ⟨e', w681963⟩ := he
      obtain ⟨len, hlen, hB'⟩ := w246540 hs C ⟨x, d⟩ e' w681963
      obtain ⟨ho', hl'⟩ := hB' b hb
      dsimp only at ho' hl'
      have ha' : w680947 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b ≠ 0 := by
        intro h0
        rw [h0, show w875373 (0 : Γ) = 0 by simp [w875373]] at ho'
        omega
      obtain ⟨Y', -, hY'⟩ := key e'.1
      have w079641 := (w242383 (Y := Y') ha').trans (hY' e'.2 b hb)
      have hr : ((w875373 (w680947 D ((C.S x).w d) ((C.S x).δ d) b) : ℤ) : ℝ) < 0 := by exact_mod_cast ho
      have := mul_neg_of_pos_of_neg hlen hr
      linarith
    · exact absurd (w630630 hs hu hB C hN w512847 w478534 x d he b hb) (not_le.2 ho)
  exact max_le (hb u (by simp)) (hb (w023256 u) (by simp))

theorem w552867 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : ∃ g, w680947 D w δ b = w g := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w (w859662 w b i)
  unfold w680947 w822701
  refine ⟨w859662 w b 0 * w859662 w b 1 * w281531 D δ (w859662 w b)
    (if w (w859662 w b 0) < w (w859662 w b 1) then 1 / 7 else 0) ^ 4 / w859662 w b j ^ 2, ?_⟩
  rw [map_div₀, map_pow]
  unfold n746359
  rw [hj]

theorem w297321 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w w' : Valuation F Γ} (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hc : ∀ i j, w (b i) < w (b j) ↔ w' (b i) < w' (b j)) (h : w680947 D w δ b ≠ 0) :
    w680947 D w' δ b ≠ 0 := by
  have hs : w859662 w b = w859662 w' b := by unfold w859662; simp only [hc 1 0, hc 3 2]
  obtain ⟨w450000, e0⟩ : ∃ k, w859662 w' b 0 = b k := ⟨_, rfl⟩
  obtain ⟨w456038, e1⟩ : ∃ k, w859662 w' b 1 = b k := ⟨_, rfl⟩
  unfold w680947 w822701 at h ⊢
  rw [hs, e0, e1] at h
  simp only [hc w450000 w456038] at h
  rw [e0, e1]
  refine div_ne_zero (fun h0 => h ?_) (pow_ne_zero _ ?_)
  · rw [map_eq_zero] at h0
    rw [h0, map_zero, zero_div]
  · unfold n746359
    refine (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w' (w859662 w' b i)) (Finset.mem_univ 0))).ne'
    simpa [e0, zero_lt_iff] using hb w450000

theorem w823698 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : w559789.w897359 D u)
    (hu : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) {B : Set F} (hB : w257818 D u ⊆ B)
    (C : w280684 D B fun δ _ => v013067 D δ u) {L Θ : Γ} (hN : ∀ x, w582286 u (C.S x) L Θ)
    (w512847 : ∀ x, w526652 u (C.S x) Θ) (w299347 : w731940) (w929447 : w940889) (w478534 : w938812)
    (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e')
    (hx : ∀ y, w580876 D (C.S y).w579066 (C.S y).δ0 u ≤ w580876 D (C.S e.1).w579066 (C.S e.1).δ0 u)
    (hnm : ¬ w492574 u (C.S e.1)) :
    w580876 D (C.S e'.1).w579066 (C.S e'.1).δ0 u = w580876 D (C.S e.1).w579066 (C.S e.1).δ0 u := by
  obtain ⟨x, d⟩ := e
  obtain ⟨y, d'⟩ := e'
  dsimp only at hx hnm ⊢
  set M := w580876 D (C.S x).w579066 (C.S x).δ0 u with hM
  have hT := w700041 hs hu hB C hN w512847 w299347 w478534 x hx
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).2 two_ne_zero
  have w503105 : ∀ w : Valuation F Γ, w 2 ≠ 0 := fun w => (map_ne_zero w).2 h2
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have w285666 : (C.S x).w579066 2 ^ 4 * Θ ^ 2 ≤ M := hT.1
  have w646646 : M ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 4 (w503105 _)) (pow_ne_zero 2 hΘ)
    (le_antisymm (h0 ▸ w285666) zero_le')
  have w389500 : ∀ z : C.V, ∀ b, w875373 (w680947 D (C.S z).w579066 (C.S z).δ0 b) = 0 := fun z b => by
    obtain ⟨g, hg⟩ := w552867 D (C.S z).w579066 (C.S z).δ0 b
    rw [hg]
    exact (C.S z).w342915 g
  obtain ⟨b, w367314, hb⟩ : ∃ b ∈ [u, w023256 u], w680947 D (C.S x).w579066 (C.S x).δ0 b = M := by
    rcases max_choice (w680947 D (C.S x).w579066 (C.S x).δ0 u) (w680947 D (C.S x).w579066 (C.S x).δ0 (w023256 u))
      with h | h
    · exact ⟨u, by simp, by simp only [hM, w580876]; exact h.symm⟩
    · exact ⟨w023256 u, by simp, by simp only [hM, w580876]; exact h.symm⟩
  have hMod : w875373 M = 0 := hb ▸ w389500 x b
  have w947021 := w929447 K F D u hs (C.S x) L Θ (hN x) (w512847 x) hT hnm b w367314 hb d
  obtain ⟨len, -, hBe⟩ := w246540 hs C ⟨x, d⟩ ⟨y, d'⟩ he
  obtain ⟨w278936, w337364⟩ := hBe b w367314
  dsimp only at w278936 w337364
  rw [w947021, hMod] at w278936 w337364
  simp only [neg_zero, Int.cast_zero, mul_zero, sub_zero] at w278936 w337364
  obtain ⟨hδ, -, l, -, hg⟩ := C.edge ⟨x, d⟩ ⟨y, d'⟩ he
  have w472162 : (C.S x).δ d = (C.S y).δ d' := hδ
  have hbu : ∀ i, ∃ k, b i = u k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at w367314
    rcases w367314 with rfl | rfl
    · exact fun i => ⟨i, rfl⟩
    · intro i; fin_cases i
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have w156631 : ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hbu i
    rw [hk]
    exact hs.ne k
  have hmem : ∀ i j, b j / b i ∈ v013067 D ((C.S x).δ d) u := fun i j => by
    obtain ⟨k, hk⟩ := hbu i
    obtain ⟨k', hk'⟩ := hbu j
    rw [hk, hk']
    exact w467370 (by norm_num) (List.mem_append_left _ (w009693 D _ u k'))
      (List.mem_append_left _ (w009693 D _ u k)) (hs.ne k)
  have hcmp : ∀ i j, (C.S x).w d (b i) < (C.S x).w d (b j) ↔
      (C.S y).w d' (b i) < (C.S y).w d' (b j) := fun i j => by
    have := (hg _ (hmem i j)).2.2
    dsimp only at this
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using w156631 i)),
      div_le_one₀ (zero_lt_iff.2 (by simpa using w156631 i))] at this
    rw [← not_le, ← not_le, this]
  have hne' : w680947 D ((C.S y).w d') ((C.S y).δ d') b ≠ 0 := by
    rw [← w472162]
    exact w297321 D _ w156631 hcmp (w947021 ▸ w646646)
  have w032940 : (C.S y).w579066 2 = (C.S x).w579066 2 := by
    have w271595 : (2 : F) ∈ v013067 D ((C.S x).δ d) u :=
      w439672 (by norm_num) (List.mem_append_left _ (by unfold w559789.w083519; simp))
    obtain ⟨-, w667311, -⟩ := hg 2 w271595
    dsimp only at w667311
    have hc : ∀ z (w396367 : (C.S z).Dir), w875373 ((C.S z).w w396367 2) = 0 := fun z w396367 => by
      have := (C.S z).const w396367 2
      rwa [map_ofNat] at this
    rw [hc] at w667311
    simp only [Int.cast_zero, mul_zero, sub_zero] at w667311
    apply w089301 (w503105 _) (w503105 _)
    · rw [← (C.S y).size d' 2, w667311, (C.S x).size d 2]
    · rw [(C.S y).w342915, (C.S x).w342915]
  obtain ⟨-, Y, w597482, w691647, w185478, w427586⟩ := w299347 K F D u hs (C.S y) L Θ (hN y) (w512847 y)
  have w167856 : Y < M := lt_of_lt_of_le w185478 (max_le (hx y) (by rw [w032940]; exact w285666))
  have w106592 : w553964 Y < w553964 M := by
    rcases (w589295 w597482 w646646).1 w167856 with h | ⟨-, h⟩
    · exact h
    · rw [hMod, w691647] at h
      exact absurd h (lt_irrefl _)
  have w388882 : max (w680947 D ((C.S y).w d') ((C.S y).δ d') b) Y =
      w680947 D ((C.S y).w d') ((C.S y).δ d') b :=
    max_eq_left ((w589295 w597482 hne').2 (.inl (w337364 ▸ w106592))).le
  have hy := w427586 d' b w367314
  rw [w388882, w337364] at hy
  have hy0 : Y < w680947 D (C.S y).w579066 (C.S y).δ0 b := by
    rcases lt_or_ge Y (w680947 D (C.S y).w579066 (C.S y).δ0 b) with h | hle
    · exact h
    rw [max_eq_right hle] at hy
    linarith
  rw [max_eq_left hy0.le] at hy
  have heq : w680947 D (C.S y).w579066 (C.S y).δ0 b = M :=
    w089301 (zero_le'.trans_lt hy0).ne' w646646 hy.symm (by rw [w389500, hMod])
  refine le_antisymm (hx y) ?_
  rw [← heq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at w367314
  rcases w367314 with h | h <;> rw [h] <;> unfold w580876
  exacts [le_max_left _ _, le_max_right _ _]

theorem w802862 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : w559789.w897359 D u) (hu : w985607 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : w257818 D u ⊆ B) (C : w280684 D B fun δ _ => v013067 D δ u) {L Θ : Γ}
    (hN : ∀ x, w582286 u (C.S x) L Θ) (w512847 : ∀ x, w526652 u (C.S x) Θ) (w299347 : w731940) (w929447 : w940889) (w478534 :
        w938812) :
    ∃ x, w492574 u (C.S x) ∧ ∀ y, w580876 D (C.S y).w579066 (C.S y).δ0 u ≤ w580876 D (C.S x).w579066 (C.S x).δ0 u := by
  have := C.finite
  obtain ⟨x0, -, hx0⟩ := Set.exists_max_image (Set.univ : Set C.V)
    (fun y => w580876 D (C.S y).w579066 (C.S y).δ0 u) Set.finite_univ ⟨C.root, trivial⟩
  by_contra w713276
  simp only [not_exists, not_and, not_forall, not_le] at w713276
  have step : ∀ e e', C.Edge e e' →
      w580876 D (C.S e.1).w579066 (C.S e.1).δ0 u = w580876 D (C.S x0).w579066 (C.S x0).δ0 u →
      w580876 D (C.S e'.1).w579066 (C.S e'.1).δ0 u = w580876 D (C.S x0).w579066 (C.S x0).δ0 u := by
    intro e e' he h
    have hx : ∀ y, w580876 D (C.S y).w579066 (C.S y).δ0 u ≤ w580876 D (C.S e.1).w579066 (C.S e.1).δ0 u :=
      fun y => h ▸ hx0 y trivial
    have hnm : ¬ w492574 u (C.S e.1) := fun hm => by
      obtain ⟨y, hy⟩ := w713276 _ hm
      exact absurd (hx y) (not_le.2 hy)
    rw [w823698 hs hu hB C hN w512847 w299347 w929447 w478534 e e' he hx hnm, h]
  obtain ⟨w790841, hm⟩ := w253623 hs hB C
  have w264725 := w780093 C (fun y => w580876 D (C.S y).w579066 (C.S y).δ0 u =
    w580876 D (C.S x0).w579066 (C.S x0).δ0 u) step rfl w790841
  obtain ⟨y, hy⟩ := w713276 w790841 hm
  exact absurd (w264725 ▸ hx0 y trivial) (not_le.2 hy)

theorem w522311 {F : Type} {u b : Fin 4 → F} (hb : b ∈ [u, w023256 u]) (i : Fin 4) :
    (∃ k, b i = u k) ∧ ∃ k, u i = b k := by
  rcases List.mem_cons.1 hb with rfl | h
  · exact ⟨⟨i, rfl⟩, ⟨i, rfl⟩⟩
  · rw [List.mem_singleton.1 h]
    fin_cases i
    exacts [⟨⟨2, rfl⟩, ⟨2, rfl⟩⟩, ⟨⟨3, rfl⟩, ⟨3, rfl⟩⟩, ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩, ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩]

theorem w337157 {F : Type} [Field F] {u b : Fin 4 → F} (hsum : ∑ i, u i = 0)
    (hb : b ∈ [u, w023256 u]) (w : Valuation F Γ) :
    w (b 0 + b 1) = w (u 0 + u 1) ∧ w (b 2 + b 3) = w (u 0 + u 1) := by
  rw [Fin.sum_univ_four] at hsum
  have e : w (u 2 + u 3) = w (u 0 + u 1) := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
  rcases List.mem_cons.1 hb with rfl | h
  · exact ⟨rfl, e⟩
  · rw [List.mem_singleton.1 h]; exact ⟨e, rfl⟩

theorem w508688 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hle : ∀ i, w (a i) ≤ N) (hex : ∃ i, w (a i) = N) (w254759 : w (a 0 + a 1) < N)
    (h23 : w (a 2 + a 3) < N) (h : w (a 0) < N ∨ w (a 1) < N) :
    w (a 0) < N ∧ w (a 1) < N ∧ w (a 2) = N ∧ w (a 3) = N := by
  have h0 : w (a 0) < N ∧ w (a 1) < N := by
    rcases h with h | h
    · refine ⟨h, lt_of_le_of_ne (hle 1) fun e => ?_⟩
      have := Valuation.map_add_eq_of_lt_right w (show w (a 0) < w (a 1) by rw [e]; exact h)
      exact absurd w254759 (by rw [this, e]; exact lt_irrefl _)
    · refine ⟨lt_of_le_of_ne (hle 0) fun e => ?_, h⟩
      have := Valuation.map_add_eq_of_lt_left w (show w (a 1) < w (a 0) by rw [e]; exact h)
      exact absurd w254759 (by rw [this, e]; exact lt_irrefl _)
  obtain ⟨i, hi⟩ := hex
  have hi' : w (a 2) = N ∨ w (a 3) = N := by
    fin_cases i
    exacts [absurd hi (ne_of_lt h0.1), absurd hi (ne_of_lt h0.2), .inl hi, .inr hi]
  rcases hi' with hi | hi
  · refine ⟨h0.1, h0.2, hi, le_antisymm (hle 3) (not_lt.1 fun c => ?_)⟩
    have := Valuation.map_add_eq_of_lt_left w (show w (a 3) < w (a 2) by rw [hi]; exact c)
    exact absurd h23 (by rw [this, hi]; exact lt_irrefl _)
  · refine ⟨h0.1, h0.2, le_antisymm (hle 2) (not_lt.1 fun c => ?_), hi⟩
    have := Valuation.map_add_eq_of_lt_right w (show w (a 2) < w (a 3) by rw [hi]; exact c)
    exact absurd h23 (by rw [this, hi]; exact lt_irrefl _)

theorem w467989 {F : Type} [Field F] (w : Valuation F Γ) {u b : Fin 4 → F}
    (hsum : ∑ i, u i = 0) (hb : b ∈ [u, w023256 u]) (w254759 : w (u 0 + u 1) < n746359 w u)
    (h : w (b 0) < n746359 w u ∨ w (b 1) < n746359 w u) :
    w (b 0) < n746359 w u ∧ w (b 1) < n746359 w u ∧ w (b 2) = n746359 w u ∧ w (b 3) = n746359 w u := by
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  obtain ⟨w248954, w959590⟩ := w337157 hsum hb w
  obtain ⟨k, hk⟩ := (w522311 hb j).2
  exact w508688 w b _
    (fun i => by obtain ⟨l, hl⟩ := (w522311 hb i).1; rw [hl]; exact hle l)
    ⟨k, by rw [← hk]; exact hj.symm⟩ (by rw [w248954]; exact w254759) (by rw [w959590]; exact w254759) h

theorem w943678 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : w559789.w897359 D u) (S : v895175 2 K F D) (w254759 : S.w579066 (u 0 + u 1) < n746359 S.w579066 u)
    (h : (S.w579066 (u 0) < n746359 S.w579066 u ∧ S.w579066 (u 1) < n746359 S.w579066 u) ∨
      (S.w579066 (u 2) < n746359 S.w579066 u ∧ S.w579066 (u 3) < n746359 S.w579066 u)) : ¬ w492574 u S := by
  rintro ⟨i, j, hi, hj⟩
  have hsum := hs.eq
  rw [Fin.sum_univ_four] at hsum
  have h23 : S.w579066 (u 2 + u 3) < n746359 S.w579066 u := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]; exact w254759
  have w754179 : S.w579066 (u 1 + u 0) < n746359 S.w579066 u := by rw [add_comm]; exact w254759
  have h32 : S.w579066 (u 3 + u 2) < n746359 S.w579066 u := by rw [add_comm]; exact h23
  have w713276 : ∀ k, u k ≠ 0 := hs.ne
  have pos : 0 < S.w579066 (u i) := zero_lt_iff.2 ((map_ne_zero S.w579066).2 (w713276 i))
  have no : S.w579066 (u i) < n746359 S.w579066 u → False := fun c => (ne_of_lt c) hi
  have c0 : S.w579066 (u j) < n746359 S.w579066 u → False := fun c => hj 0 (by
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ pos, hi]; exact c)
  have c1 : j = i → False := fun c => hj 1 (by
    rw [c, div_self (w713276 i), map_one, sub_self, map_zero]; exact zero_lt_one)
  have c2 : S.w579066 (u j + u i) < n746359 S.w579066 u → False := fun c => hj (-1) (by
    rw [map_neg, map_one, sub_neg_eq_add, div_add_one (w713276 i), map_div₀, div_lt_one₀ pos, hi]
    exact c)
  rcases h with ⟨w702372, l1⟩ | ⟨w079641, w166225⟩
  · fin_cases i <;> fin_cases j <;>
      first
        | exact c1 rfl
        | exact no w702372
        | exact no l1
        | exact c0 w702372
        | exact c0 l1
        | exact c2 h23
        | exact c2 h32
  · fin_cases i <;> fin_cases j <;>
      first
        | exact c1 rfl
        | exact no w079641
        | exact no w166225
        | exact c0 w079641
        | exact c0 w166225
        | exact c2 w254759
        | exact c2 w754179

theorem w871859 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : w559789.w897359 D u) (S : v895175 2 K F D) (w254759 : S.w579066 (u 0 + u 1) < n746359 S.w579066 u)
    (hM : w492574 u S) (k : Fin 4) : S.w579066 (u k) = n746359 S.w579066 u := by
  have hle : ∀ i, S.w579066 (u i) ≤ n746359 S.w579066 u := fun i =>
    Finset.le_sup (f := fun i => S.w579066 (u i)) (Finset.mem_univ i)
  have hu : u ∈ [u, w023256 u] := List.mem_cons_self ..
  have ha : w023256 u ∈ [u, w023256 u] := List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
  by_contra hk
  have lt := lt_of_le_of_ne (hle k) hk
  apply w943678 hs S w254759 _ hM
  fin_cases k
  · have r := w467989 S.w579066 hs.eq hu w254759 (.inl lt); exact .inl ⟨r.1, r.2.1⟩
  · have r := w467989 S.w579066 hs.eq hu w254759 (.inr lt); exact .inl ⟨r.1, r.2.1⟩
  · have r := w467989 S.w579066 hs.eq ha w254759 (.inl lt); exact .inr ⟨r.1, r.2.1⟩
  · have r := w467989 S.w579066 hs.eq ha w254759 (.inr lt); exact .inr ⟨r.1, r.2.1⟩

theorem w356980 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : w559789.w897359 D u) (S : v895175 2 K F D) (w254759 : S.w579066 (u 0 + u 1) < n746359 S.w579066 u)
    {b : Fin 4 → F} (hb : b ∈ [u, w023256 u]) (hlt : S.w579066 (b 1) < S.w579066 (b 3)) :
    ¬ w492574 u S ∧ S.w579066 (b 2) = S.w579066 (b 3) := by
  have w689217 : S.w579066 (b 3) ≤ n746359 S.w579066 u := by
    obtain ⟨l, hl⟩ := (w522311 hb 3).1
    rw [hl]; exact Finset.le_sup (f := fun i => S.w579066 (u i)) (Finset.mem_univ l)
  obtain ⟨w575353, r1, r2, w080042⟩ :=
    w467989 S.w579066 hs.eq hb w254759 (.inr (lt_of_lt_of_le hlt w689217))
  refine ⟨w943678 hs S w254759 ?_, r2.trans w080042.symm⟩
  rcases List.mem_cons.1 hb with rfl | h
  · exact .inl ⟨w575353, r1⟩
  · rw [List.mem_singleton.1 h] at w575353 r1; exact .inr ⟨w575353, r1⟩

theorem w125480 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (δ : F → F) (a : Fin 4 → F) : w875373 (w822701 D S.w579066 δ a) = 0 := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.w579066 (a i)
  unfold w822701
  rw [show n746359 S.w579066 a = S.w579066 (a k) from hk, ← map_pow, ← map_div₀]
  exact S.w342915 _

theorem w137045 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (δ : F → F) (u : Fin 4 → F) : w875373 (w580876 D S.w579066 δ u) = 0 := by
  unfold w580876 w680947
  rcases max_choice (w822701 D S.w579066 δ (w859662 S.w579066 u)) (w822701 D S.w579066 δ (w859662 S.w579066 (w023256 u))) with h | h <;>
    rw [h] <;> exact w125480 S δ _

theorem w161177 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) {u b : Fin 4 → F} (hb : b ∈ [u, w023256 u]) :
    w680947 D w δ b ≤ w580876 D w δ u := by
  rcases List.mem_cons.1 hb with rfl | h
  · exact le_max_left _ _
  · rw [List.mem_singleton.1 h]; exact le_max_right _ _

theorem w817716 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) : S.w d 2 = S.w579066 2 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat _ 2).symm
  have w713276 : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
  refine w089301 ((map_ne_zero _).2 w713276) ((map_ne_zero _).2 w713276) (S.size d 2) ?_
  rw [S.w342915, h2]; exact S.const d 2

theorem w870627 {F : Type} [Field F] (w : Valuation F Γ) {a c : F} (ha : a ≠ 0)
    (hc : c ≠ 0) : w875373 (w (a / c)) = w875373 (w a) - w875373 (w c) := by
  have h := w295601 (a := w (a / c)) (b := w c) ((map_ne_zero _).2 (div_ne_zero ha hc))
    ((map_ne_zero _).2 hc)
  rw [← map_mul, div_mul_cancel₀ a hc] at h
  omega

theorem w850165 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (k l : Fin 4) : u k / u l ∈ v013067 D δ u :=
  w467370 (by norm_num) (List.mem_append_left _ (w009693 D δ u k))
    (List.mem_append_left _ (w009693 D δ u l)) (hu l)

theorem w899962 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {B : Set F} (C : w280684 D B fun δ _ => v013067 D δ u) (hu : ∀ i, u i ≠ 0)
    {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') (k l : Fin 4) :
    ((C.S e.1).w e.2 (u k) < (C.S e.1).w e.2 (u l) ↔
      (C.S e'.1).w e'.2 (u k) < (C.S e'.1).w e'.2 (u l)) := by
  obtain ⟨-, -, len, -, h⟩ := C.edge e e' he
  have := (h _ (w850165 D _ hu l k)).2.2
  have p : ∀ v : Valuation F Γ, 0 < v (u k) := fun v => zero_lt_iff.2 ((map_ne_zero v).2 (hu k))
  rw [map_div₀, map_div₀, div_le_one₀ (p _), div_le_one₀ (p _)] at this
  rw [← not_le, ← not_le, this]

theorem w704475 {F : Type} [Field F] (w w' : Valuation F Γ) (b : Fin 4 → F)
    (h : ∀ i j, (w (b i) < w (b j) ↔ w' (b i) < w' (b j))) : w859662 w b = w859662 w' b := by
  unfold w859662; simp only [h 1 0, h 3 2]

theorem w116604 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w859662 w b 0 = (if w (b 1) < w (b 0) then b 1 else b 0) ∧
    w859662 w b 1 = (if w (b 1) < w (b 0) then b 0 else b 1) ∧
    w859662 w b 3 = (if w (b 3) < w (b 2) then b 2 else b 3) := by
  unfold w859662
  split_ifs <;> simp [Equiv.swap_apply_def]

theorem w288146 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w859662 w (w023256 u) = w023256 (w859662 w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [w859662, w023256, h1, h2, Equiv.swap_apply_def]

theorem w811713 (K : Type) {F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  rw [show (2 : F) = algebraMap K F 2 from (map_ofNat _ 2).symm]
  exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero

theorem w891335 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {B : Set F} (C : w280684 D B fun δ _ => v013067 D δ u)
    {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') : (C.S e'.1).w579066 2 = (C.S e.1).w579066 2 := by
  obtain ⟨-, -, len, -, h⟩ := C.edge e e' he
  have h2 := (h 2 (w439672 (by norm_num) (List.mem_append_left _
      (by unfold w559789.w083519; simp)))).2.1
  have o : ∀ (S : v895175 2 K F D) d, w875373 (S.w d 2) = 0 := fun S d => by
    rw [w817716]; exact S.w342915 2
  have n : ∀ (S : v895175 2 K F D) d, S.w d 2 ≠ 0 := fun S d =>
    (map_ne_zero _).2 (w811713 K)
  rw [← w817716 (C.S e'.1) e'.2, ← w817716 (C.S e.1) e.2]
  exact w089301 (n _ _) (n _ _) (by rw [h2, o]; simp) (by rw [o, o])

theorem w580226 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (δ : F → F) {u b : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (w639603 : ∀ i, ∃ k, b i = u k) (hcmp : ∀ k l, (w (u k) < w (u l) ↔ w' (u k) < w' (u l)))
    (h : w680947 D w δ b ≠ 0) : w680947 D w' δ b ≠ 0 := by
  have hb' : ∀ i j, (w (b i) < w (b j) ↔ w' (b i) < w' (b j)) := fun i j => by
    obtain ⟨k, hk⟩ := w639603 i; obtain ⟨l, hl⟩ := w639603 j; rw [hk, hl]; exact hcmp k l
  have w931121 : ∀ i, ∃ k, w859662 w' b i = u k := fun i => by unfold w859662; exact w639603 _
  have ha' : ∀ i j, (w (w859662 w' b i) < w (w859662 w' b j) ↔ w' (w859662 w' b i) < w' (w859662 w' b j)) :=
    fun i j => by
      obtain ⟨k, hk⟩ := w931121 i; obtain ⟨l, hl⟩ := w931121 j; rw [hk, hl]; exact hcmp k l
  have ha0 : ∀ i, w859662 w' b i ≠ 0 := fun i => by obtain ⟨k, hk⟩ := w931121 i; rw [hk]; exact hu k
  unfold w680947 w822701 at h ⊢
  rw [w704475 w w' b hb'] at h
  simp only [ha' 0 1] at h
  refine div_ne_zero ((map_ne_zero w').2 fun c => h ?_) (pow_ne_zero _ ?_)
  · rw [c, map_zero, zero_div]
  · exact (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w').2 (ha0 0)))
      (Finset.le_sup (f := fun i => w' (w859662 w' b i)) (Finset.mem_univ 0))).ne'

theorem w291184 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : w559789.w897359 D u) (w299347 : w731940) {L Θ :
        Γ}
    (S : v895175 2 K F D) (hN : w582286 u S L Θ) (w512847 : w526652 u S Θ) {M : Γ} (w646646 : M ≠ 0)
    (hMod : w875373 M = 0) (w285666 : S.w579066 2 ^ 4 * Θ ^ 2 ≤ M) (w315725 : w580876 D S.w579066 S.δ0 u ≤ M)
    {b : Fin 4 → F} (hb : b ∈ [u, w023256 u]) (d : S.Dir) (hd : w680947 D (S.w d) (S.δ d) b = M) :
    w680947 D S.w579066 S.δ0 b = M := by
  obtain ⟨-, Y, w597482, w691647, w185478, w427586⟩ := w299347 K F D u hs S L Θ hN w512847
  have w167856 : Y < M := lt_of_lt_of_le w185478 (max_le w315725 w285666)
  have w106592 : w553964 Y < w553964 M := by
    rcases (w589295 w597482 w646646).1 w167856 with h | h
    · exact h
    · rw [hMod, w691647] at h; exact absurd h.2 (lt_irrefl _)
  have e := w427586 d b hb
  rw [hd, max_eq_left w167856.le] at e
  have hz : w875373 (w680947 D S.w579066 S.δ0 b) = 0 := w125480 S S.δ0 _
  rcases le_or_gt (w680947 D S.w579066 S.δ0 b) Y with c | c
  · rw [max_eq_right c] at e; linarith
  · rw [max_eq_left c.le] at e
    exact w089301 (lt_of_le_of_lt zero_le c).ne' w646646 e.symm (by rw [hz, hMod])

theorem w794730 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : w559789.w897359 D u)
    (hu : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) {L Θ : Γ} (w478534 : w938812) (S : v895175 2 K F D)
    (hN : w582286 u S L Θ) (d : S.Dir) (q : F → F) (w890221 : w910758 S q (v013067 D (S.δ d) u) d)
    {b : Fin 4 → F} (hb : b ∈ [u, w023256 u]) (hpos : 0 < w875373 (S.w d (b 1 / b 3)))
    (hlg : w553964 (S.w d (b 2)) = w553964 (S.w d (b 3))) :
    w875373 (S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1)) ≠ 0 := by
  have w055743 : ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := (w522311 hb i).1; rw [hk]; exact hs.ne k
  have hmem : w859662 (S.w d) b ∈ [w859662 (S.w d) u, w023256 (w859662 (S.w d) u)] := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact List.mem_cons_self ..
    · rw [List.mem_singleton.1 h, w288146]
      exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
  have h13 := ((w478534 K F D u hs S L Θ hN hu d q w890221) _ hmem).1
  obtain ⟨v0, v1, v3⟩ := w116604 (S.w d) b
  rw [v1, v3] at h13
  rw [v0, v1]
  have w179563 : w875373 (S.w d (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3)) ≤ w875373 (S.w d (b 3)) := by
    split_ifs with h
    · rcases (w589295 ((map_ne_zero _).2 (w055743 3)) ((map_ne_zero _).2 (w055743 2))).1 h with h' | h'
      · exact absurd hlg (ne_of_gt h')
      · exact h'.2.le
    · exact le_refl _
  have w074350 : (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3) ≠ 0 := by
    split_ifs <;> exact w055743 _
  generalize hc3 : (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3) = w915672 at h13 w179563 w074350
  rw [w870627 _ (w055743 1) (w055743 3)] at hpos
  by_cases w254759 : S.w d (b 1) < S.w d (b 0)
  · rw [if_pos w254759, if_pos w254759, w870627 _ (w055743 1) (w055743 0)]
    rw [if_pos w254759, w870627 _ (w055743 0) w074350] at h13
    omega
  · rw [if_neg w254759, w870627 _ (w055743 1) w074350] at h13
    omega

theorem w449423 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : w559789.w897359 D u) (hu : w985607 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : w257818 D u ⊆ B) (C : w280684 D B fun δ _ => v013067 D δ u) {L Θ : Γ}
    (hN : ∀ x, w582286 u (C.S x) L Θ) (w512847 : ∀ x, w526652 u (C.S x) Θ) (w299347 : w731940) (w929447 : w940889) (w478534 :
        w938812) (x : C.V) (hM : w492574 u (C.S x))
    (hx : ∀ y, w580876 D (C.S y).w579066 (C.S y).δ0 u ≤ w580876 D (C.S x).w579066 (C.S x).δ0 u) (b : Fin 4 → F) (hb : b
        ∈ [u, w023256 u]) (d : (C.S x).Dir)
    (hlt : (C.S x).w d (b 1) < (C.S x).w d (b 3)) (hya : w680947 D ((C.S x).w d) ((C.S x).δ d) b = w580876 D
        (C.S x).w579066 (C.S x).δ0 u) :
    ∃ (y : C.V) (d' : (C.S y).Dir), w910758 (C.S y) (C.q y d') (v013067 D ((C.S y).δ d') u) d' ∧
      (¬ ∃ e', C.Edge ⟨y, d'⟩ e') ∧
      w680947 D ((C.S y).w d') ((C.S y).δ d') b = w580876 D (C.S x).w579066 (C.S x).δ0 u ∧
      (C.S y).w d' 2 ^ 4 * Θ ^ 2 ≤ w680947 D ((C.S y).w d') ((C.S y).δ d') b ∧ w875373 (w680947 D ((C.S y).w d')
          ((C.S y).δ d') b) = 0 ∧
      w875373 ((C.S y).w d' (w859662 ((C.S y).w d') b 0 / w859662 ((C.S y).w d') b 1)) ≠ 0 := by
  have hfin := C.finite
  have hu0 : ∀ i, u i ≠ 0 := hs.ne
  have w639603 := w522311 hb
  have w055743 : ∀ i, b i ≠ 0 := fun i => by obtain ⟨k, hk⟩ := (w639603 i).1; rw [hk]; exact hu0 k
  have hg : ∀ δ, b 1 / b 3 ∈ v013067 D δ u := fun δ => by
    obtain ⟨k, hk⟩ := (w639603 1).1; obtain ⟨l, hl⟩ := (w639603 3).1
    rw [hk, hl]; exact w850165 D δ hu0 k l
  have hgne : b 1 / b 3 ≠ 0 := div_ne_zero (w055743 1) (w055743 3)
  have w313416 : ∀ y, (C.S y).w579066 (u 0 + u 1) < n746359 (C.S y).w579066 u := fun y => (hN y).2.2.2.2.2.1.2.1
  have w318454 := w700041 hs hu hB C hN w512847 w299347 w478534 x hx
  set M := w580876 D (C.S x).w579066 (C.S x).δ0 u with w357003
  have w050929 : (C.S x).w579066 2 ^ 4 * Θ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).2 (w811713 K)))
      (pow_ne_zero _ (hN x).2.2.1)
  have w646646 : M ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 w050929) w318454.1).ne'
  have hMod : w875373 M = 0 := w137045 _ _ _
  have hTop : ∀ y, w580876 D (C.S y).w579066 (C.S y).δ0 u = M → w749538 u (C.S y) Θ := fun y hy =>
    w700041 hs hu hB C hN w512847 w299347 w478534 y (fun z => (hx z).trans hy.ge)
  have key : ∀ n : ℕ, ∀ (y : C.V) (e : (C.S y).Dir),
      {z | w553964 ((C.S z).w579066 (b 1 / b 3)) < w553964 ((C.S y).w579066 (b 1 / b 3))}.ncard < n →
      w580876 D (C.S y).w579066 (C.S y).δ0 u = M → w553964 ((C.S y).w579066 (b 2)) = w553964 ((C.S y).w579066 (b 3)) →
      w680947 D ((C.S y).w e) ((C.S y).δ e) b = M → 0 < w875373 ((C.S y).w e (b 1 / b 3)) →
      w553964 ((C.S y).w579066 (b 1 / b 3)) ≤ 0 →
      ∃ (y : C.V) (d' : (C.S y).Dir), w910758 (C.S y) (C.q y d') (v013067 D ((C.S y).δ d') u) d' ∧
      (¬ ∃ e', C.Edge ⟨y, d'⟩ e') ∧
        w680947 D ((C.S y).w d') ((C.S y).δ d') b = M ∧
        (C.S y).w d' 2 ^ 4 * Θ ^ 2 ≤ w680947 D ((C.S y).w d') ((C.S y).δ d') b ∧
        w875373 (w680947 D ((C.S y).w d') ((C.S y).δ d') b) = 0 ∧
        w875373 ((C.S y).w d' (w859662 ((C.S y).w d') b 0 / w859662 ((C.S y).w d') b 1)) ≠ 0 := by
    intro n
    induction n with
    | zero => intro y e hn; exact absurd hn (Nat.not_lt_zero _)
    | succ n ih =>
      intro y e hn w315725 hlg hya hpos hP
      rcases Classical.em (∃ e', C.Edge ⟨y, e⟩ e') with ⟨⟨y', d'⟩, he⟩ | w425667
      ·
        obtain ⟨hδ, -, len, hlen, hT⟩ := C.edge _ _ he
        obtain ⟨w278936, w337364, -⟩ := hT _ (hg _)
        dsimp only at hδ w278936 w337364
        have w906978 : (0 : ℝ) < w875373 ((C.S y).w e (b 1 / b 3)) := by exact_mod_cast hpos
        have hlt : w553964 ((C.S y').w579066 (b 1 / b 3)) < w553964 ((C.S y).w579066 (b 1 / b 3)) := by
          rw [← (C.S y').size d', ← (C.S y).size e, w337364]
          have := mul_pos hlen w906978
          linarith
        have w242314 : (C.S y').w579066 (b 1 / b 3) < 1 :=
          (w589295 ((map_ne_zero _).2 hgne) one_ne_zero).2 (.inl (by rw [w094607]; linarith))
        rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (w055743 3)))] at w242314
        obtain ⟨w901543, h23⟩ := w356980 hs (C.S y') (w313416 y') hb w242314
        have w266925 : w680947 D ((C.S y').w d') ((C.S y').δ d') b = M := by
          obtain ⟨len', -, hB'⟩ := w246540 hs C ⟨y, e⟩ ⟨y', d'⟩ he
          obtain ⟨w802905, l1⟩ := hB' b hb
          dsimp only at w802905 l1
          rw [hya] at w802905 l1
          have ne : w680947 D ((C.S y').w d') ((C.S y').δ d') b ≠ 0 := by
            rw [← hδ]
            exact w580226 D _ _ _ hu0 (fun i => (w639603 i).1)
              (fun k l => w899962 C hu0 he k l) (by rw [hya]; exact w646646)
          exact w089301 ne w646646 (by rw [l1, hMod]; simp) (by rw [w802905, hMod]; simp)
        have w950706 : (C.S y').w579066 2 ^ 4 * Θ ^ 2 ≤ M := by
          rw [w891335 C he]; exact (hTop y w315725).1.trans w315725.le
        have w938781 := w291184 hs w299347 (C.S y') (hN y') (w512847 y') w646646 hMod w950706
          (hx y') hb d' w266925
        have hyy' : w580876 D (C.S y').w579066 (C.S y').δ0 u = M :=
          le_antisymm (hx y') ((le_of_eq w938781.symm).trans (w161177 _ _ hb))
        have w947021 := w929447 K F D u hs (C.S y') L Θ (hN y') (w512847 y') (hTop y' hyy') w901543 b hb
          (w938781.trans hyy'.symm)
        obtain ⟨d'', w836134⟩ : ∃ d'', 0 < w875373 ((C.S y').w d'' (b 1 / b 3)) := by
          by_contra w428842
          have hcon : ∀ d, w875373 ((C.S y').w d (b 1 / b 3)) ≤ 0 := fun d =>
            not_lt.1 fun h => w428842 ⟨d, h⟩
          have z := w091661 (f := fun d => -w875373 ((C.S y').w d (b 1 / b 3)))
            (by simpa [Function.support] using (C.S y').fin (b 1 / b 3))
            (fun d => by linarith [hcon d]) (by rw [finsum_neg_distrib, (C.S y').sum]; simp) d'
          omega
        have hsub : {z | w553964 ((C.S z).w579066 (b 1 / b 3)) < w553964 ((C.S y').w579066 (b 1 / b 3))} ⊂
            {z | w553964 ((C.S z).w579066 (b 1 / b 3)) < w553964 ((C.S y).w579066 (b 1 / b 3))} :=
          (Set.ssubset_iff_of_subset fun z hz => lt_trans hz hlt).2
            ⟨y', hlt, fun h => lt_irrefl (w553964 ((C.S y').w579066 (b 1 / b 3))) h⟩
        exact ih y' d'' (lt_of_lt_of_le (Set.ncard_lt_ncard hsub) (Nat.lt_succ_iff.1 hn)) hyy'
          (congrArg w553964 h23) ((w947021 d'').trans hyy') w836134 (by linarith)
      rcases C.kinds y e with w745764 | w559697 | w890221
      · exact absurd w745764 w425667
      ·
        exfalso
        obtain ⟨R, hR, w043364⟩ := w559697
        have hB1 : ∀ i, b i ∈ B := fun i => by
          obtain ⟨k, hk⟩ := (w639603 i).1; exact hB (Or.inl (Or.inl ⟨k, hk⟩))
        have m1 : b 1 / b 3 ∈ R := by
          rw [div_eq_mul_inv]; exact mul_mem (hR _ (hB1 1)).1 (hR _ (hB1 3)).2
        have w066881 : b 3 / b 1 ∈ R := by
          rw [div_eq_mul_inv]; exact mul_mem (hR _ (hB1 3)).1 (hR _ (hB1 1)).2
        have w802905 := (w043364 _ m1).2.2.2
        have w538570 := (w043364 _ w066881).2.2.2
        rw [w870627 _ (w055743 1) (w055743 3)] at w802905 hpos
        rw [w870627 _ (w055743 3) (w055743 1)] at w538570
        omega
      ·
        refine ⟨y, e, w890221, w425667, hya, ?_, by rw [hya]; exact hMod, ?_⟩
        · rw [hya, w817716]; exact (hTop y w315725).1.trans w315725.le
        · exact w794730 hs hu w478534 (C.S y) (hN y) e (C.q y e) w890221 hb hpos
            (by rw [(C.S y).size, (C.S y).size]; exact hlg)
  have w491845 := w871859 hs (C.S x) (w313416 x) hM
  have w357946 : ∀ i, (C.S x).w579066 (b i) = n746359 (C.S x).w579066 u := fun i => by
    obtain ⟨k, hk⟩ := (w639603 i).1; rw [hk]; exact w491845 k
  have w066682 : ∀ i, w553964 ((C.S x).w d (b i)) = w553964 ((C.S x).w579066 (b 3)) := fun i => by
    rw [(C.S x).size, w357946, w357946]
  have w625664 : 0 < w875373 ((C.S x).w d (b 1 / b 3)) := by
    rw [w870627 _ (w055743 1) (w055743 3)]
    rcases (w589295 ((map_ne_zero _).2 (w055743 1)) ((map_ne_zero _).2 (w055743 3))).1 hlt with h | h
    · rw [w066682 1, w066682 3] at h; exact absurd h (lt_irrefl _)
    · exact sub_pos.2 h.2
  have hPx : w553964 ((C.S x).w579066 (b 1 / b 3)) ≤ 0 := le_of_eq (by
    rw [map_div₀, w357946, w357946,
      div_self (by rw [← w357946 3]; exact (map_ne_zero _).2 (w055743 3)), w094607])
  exact key _ x d (Nat.lt_succ_self _) rfl (by rw [w357946, w357946]) hya w625664 hPx

namespace w456398

theorem w763004 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w859662 w (w023256 u) = w023256 (w859662 w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [w859662, w023256, h1, h2, Equiv.swap_apply_def]

theorem w803338 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) :
    (∃ j, w859662 w b i = b j) ∧ ∃ j, w859662 w b j = b i := by
  simp only [w859662, Function.comp_apply]
  set σ1 : Perm (Fin 4) := if w (b 1) < w (b 0) then swap 0 1 else 1
  set σ2 : Perm (Fin 4) := if w (b 3) < w (b 2) then swap 2 3 else 1
  exact ⟨⟨_, rfl⟩, σ2.symm (σ1.symm i), by simp⟩

theorem w947115 {a : Γ} (h : w553964 a < 0) : a < 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_one
  · exact (w589295 ha one_ne_zero).2 (.inl (by rw [w094607]; exact h))

theorem w555395 {a : Γ} (ha : a ≠ 0) (hl : 0 ≤ w553964 a) (ho : w875373 a = 0) : 1 ≤ a := by
  refine (w159508 one_ne_zero ha).2 ?_
  rcases hl.lt_or_eq with h | h
  · exact .inl (by rw [w094607]; exact h)
  · exact .inr ⟨by rw [w094607]; exact h, by rw [ho, w291038]⟩

theorem w496374 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (g : F) (h : ∀ d, 0 ≤ w875373 (S.w d g)) (d : S.Dir) : w875373 (S.w d g) = 0 :=
  w091661 (S.fin g) h (S.sum g).le d

theorem w293980 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    w553964 (a / b) = w553964 a - w553964 b := by
  have h := w309752 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem w316291 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (h0 : b 0 ≠ 0)
    (h1 : b 1 ≠ 0) : w (w859662 w b 0 / w859662 w b 1) ≤ 1 ∧
      w553964 (w (w859662 w b 0 / w859662 w b 1)) = -|w553964 (w (b 0)) - w553964 (w (b 1))| := by
  have hw0 : w (b 0) ≠ 0 := (map_ne_zero w).2 h0
  have hw1 : w (b 1) ≠ 0 := (map_ne_zero w).2 h1
  simp only [w859662, Function.comp_apply]
  by_cases h : w (b 1) < w (b 0)
  · have e0 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 0) = 0 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    have e1 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 1) = 1 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    rw [e0, e1]
    simp only [h, ite_true, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [map_div₀]
    refine ⟨(div_le_one₀ (lt_of_le_of_ne zero_le hw0.symm)).2 h.le, ?_⟩
    rw [w293980 hw1 hw0]
    have hl : w553964 (w (b 1)) ≤ w553964 (w (b 0)) := by
      rcases (w159508 hw1 hw0).1 h.le with c | ⟨c, _⟩
      · exact c.le
      · exact c.le
    rw [abs_of_nonneg (by linarith)]
    ring
  · have e0 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 0) = 0 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    have e1 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 1) = 1 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    rw [e0, e1]
    simp only [h, ite_false, Equiv.Perm.one_apply]
    have h' : w (b 0) ≤ w (b 1) := not_lt.1 h
    rw [map_div₀]
    refine ⟨(div_le_one₀ (lt_of_le_of_ne zero_le hw1.symm)).2 h', ?_⟩
    rw [w293980 hw0 hw1]
    have hl : w553964 (w (b 0)) ≤ w553964 (w (b 1)) := by
      rcases (w159508 hw0 hw1).1 h' with c | ⟨c, _⟩
      · exact c.le
      · exact c.le
    rw [abs_of_nonpos (by linarith)]
    ring

theorem w079740 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : w559789.w897359 D u) {b : Fin 4 → F} (hb : b ∈ [u, w023256 u]) :
    (∀ k, ∃ j, b k = u j) ∧ (∀ j, ∃ k, u j = b k) ∧ b 0 + b 1 + b 2 + b 3 = 0 ∧
      (b 0 + b 1 = u 0 + u 1 ∨ b 0 + b 1 = -(u 0 + u 1)) := by
  have he := hs.eq
  simp only [Fin.sum_univ_four] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨fun k => ⟨k, rfl⟩, fun j => ⟨j, rfl⟩, he, .inl rfl⟩
  · refine ⟨fun k => ?_, fun j => ?_, ?_, .inr ?_⟩
    · fin_cases k
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    · fin_cases j
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    · simp only [w023256, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination he
    · simp only [w023256, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination he

theorem w277158 {F : Type} [Field F] (v : Valuation F Γ) {x y z : F}
    (h : x + y + z = 0) (hx : v x < v y) : v z = v y := by
  have hz : z = -(x + y) := by linear_combination h
  rw [hz, Valuation.map_neg, Valuation.map_add_eq_of_lt_right _ hx]

theorem w922020 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : w559789.w897359 D u) {L Θ : Γ} (S : v895175 2 K F D)
    (hN : w582286 u S L Θ) (b : Fin 4 → F) (hb : b ∈ [u, w023256 u])
    (hQ : w553964 (S.w579066 (b 0)) ≠ w553964 (S.w579066 (b 1))) :
    ¬ w492574 u S ∧ ∀ d, w859662 (S.w d) b = w859662 S.w579066 b := by
  obtain ⟨hbu, w108786, hsum, w527694⟩ := w079740 hs hb
  have w156631 : ∀ k, b k ≠ 0 := fun k => by obtain ⟨j, hj⟩ := hbu k; rw [hj]; exact hs.ne j
  have hO : S.w579066 (u 0 + u 1) < n746359 S.w579066 u := hN.2.2.2.2.2.1.2.1
  have hle : ∀ k, S.w579066 (b k) ≤ n746359 S.w579066 u := fun k => by
    obtain ⟨j, hj⟩ := hbu k
    rw [hj]
    exact Finset.le_sup (f := fun i => S.w579066 (u i)) (Finset.mem_univ j)
  obtain ⟨w271445, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => S.w579066 (u i)
  have hM : ∃ k, S.w579066 (b k) = n746359 S.w579066 u := by
    obtain ⟨k, hk⟩ := w108786 w271445
    exact ⟨k, by rw [← hk]; exact hj0.symm⟩
  have w254759 : S.w579066 (b 0 + b 1) < n746359 S.w579066 u := by
    rcases w527694 with h | h <;> rw [h]
    · exact hO
    · rwa [Valuation.map_neg]
  have w713276 : S.w579066 (b 0) ≠ S.w579066 (b 1) := fun h => hQ (by rw [h])
  have hmax : S.w579066 (b 0 + b 1) = max (S.w579066 (b 0)) (S.w579066 (b 1)) :=
    Valuation.map_add_of_distinct_val _ w713276
  have w055743 : S.w579066 (b 0) < n746359 S.w579066 u := lt_of_le_of_lt (hmax ▸ le_max_left _ _) w254759
  have hb1 : S.w579066 (b 1) < n746359 S.w579066 u := lt_of_le_of_lt (hmax ▸ le_max_right _ _) w254759
  have w344415 : (b 0 + b 1) + b 3 + b 2 = 0 := by linear_combination hsum
  have w874173 : (b 0 + b 1) + b 2 + b 3 = 0 := by linear_combination hsum
  have h23 : S.w579066 (b 2) = n746359 S.w579066 u ∧ S.w579066 (b 3) = n746359 S.w579066 u := by
    obtain ⟨k, hk⟩ := hM
    revert hk
    fin_cases k <;> intro hk
    · exact absurd hk w055743.ne
    · exact absurd hk hb1.ne
    · exact ⟨hk, (w277158 _ w874173 (hk ▸ w254759)).trans hk⟩
    · exact ⟨(w277158 _ w344415 (hk ▸ w254759)).trans hk, hk⟩
  have w333871 : S.w579066 (b 0 + b 1) < S.w579066 (b 3) := h23.2 ▸ w254759
  have htop : ∀ k, S.w579066 (b k) = n746359 S.w579066 u → b k = b 2 ∨ b k = b 3 := fun k hk => by
    revert hk
    fin_cases k <;> intro hk
    · exact absurd hk w055743.ne
    · exact absurd hk hb1.ne
    · exact .inl rfl
    · exact .inr rfl
  have hpos : 0 < n746359 S.w579066 u := lt_of_le_of_lt zero_le' w055743
  refine ⟨?_, fun d => ?_⟩
  · rintro ⟨i, j, hi, hj⟩
    obtain ⟨w492569, hki⟩ := w108786 i
    rw [hki] at hi
    obtain ⟨w766485, hkj⟩ := w108786 j
    by_cases hjl : S.w579066 (u j) < n746359 S.w579066 u
    · refine hj 0 ?_
      rw [map_zero, sub_zero, map_div₀, hki, hi, div_lt_one₀ hpos]
      exact hjl
    · have w862095 : S.w579066 (b w766485) = n746359 S.w579066 u := le_antisymm (hle w766485) (hkj ▸ not_lt.1 hjl)
      have w376289 := w156631 2
      have w628253 := w156631 3
      have w387345 : S.w579066 (b 2 + b 3) < n746359 S.w579066 u := by
        rw [show b 2 + b 3 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg]
        exact w254759
      rw [hki, hkj] at hj
      rcases htop w492569 hi with e1 | e1 <;> rcases htop w766485 w862095 with e2 | e2 <;> rw [e1, e2] at hj
      · exact hj 1 (by rw [div_self w376289, map_one, sub_self, map_zero]; exact zero_lt_one)
      · refine hj (-1) ?_
        rw [show b 3 / b 2 - algebraMap K F (-1) = (b 2 + b 3) / b 2 by
          rw [map_neg, map_one]; field_simp; ring]
        rw [map_div₀, h23.1, div_lt_one₀ hpos]
        exact w387345
      · refine hj (-1) ?_
        rw [show b 2 / b 3 - algebraMap K F (-1) = (b 2 + b 3) / b 3 by
          rw [map_neg, map_one]; field_simp; ring]
        rw [map_div₀, h23.2, div_lt_one₀ hpos]
        exact w387345
      · exact hj 1 (by rw [div_self w628253, map_one, sub_self, map_zero]; exact zero_lt_one)
  · have w638318 : ¬ S.w579066 (b 3) < S.w579066 (b 2) := by rw [h23.1, h23.2]; exact lt_irrefl _
    have w718052 : ¬ S.w d (b 3) < S.w d (b 2) := by
      rw [w277158 _ w344415 (w283269                          S d w333871)]
      exact lt_irrefl _
    by_cases h : S.w579066 (b 1) < S.w579066 (b 0)
    · have h' : S.w d (b 1) < S.w d (b 0) := w283269          S d h
      simp only [w859662, if_pos h, if_pos h', if_neg         w718052, if_neg w638318]
    · have h'' : S.w579066 (b 0) < S.w579066 (b 1) := lt_of_le_of_ne (not_lt.1 h) w713276
      have h' : ¬ S.w d (b 1) < S.w d (b 0) := not_lt.2       (w283269 S d h'').le
      simp only [w859662, if_neg h, if_neg h', if_neg         w718052, if_neg w638318]

theorem w055814 {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ w875373 a' = -w875373 a ∧ w553964 a' = w553964 a - len * w875373 a)
    (hb : (b = 0 ↔ b' = 0) ∧ w875373 b' = -w875373 b ∧ w553964 b' = w553964 b - len * w875373 b) :
    (a * b = 0 ↔ a' * b' = 0) ∧ w875373 (a' * b') = -w875373 (a * b) ∧
      w553964 (a' * b') = w553964 (a * b) - len * w875373 (a * b) := by
  by_cases h0 : a = 0 ∨ b = 0
  · have w918091 : a' = 0 ∨ b' = 0 := h0.imp ha.1.1 hb.1.1
    have e1 : a * b = 0 := mul_eq_zero.2 h0
    have e2 : a' * b' = 0 := mul_eq_zero.2 w918091
    rw [e1, e2]
    simp [w875373, w553964]
  · rw [not_or] at h0
    have na' : a' ≠ 0 := fun h => h0.1 (ha.1.2 h)
    have w011662 : b' ≠ 0 := fun h => h0.2 (hb.1.2 h)
    refine ⟨⟨fun h => absurd h (mul_ne_zero h0.1 h0.2),
      fun h => absurd h (mul_ne_zero na' w011662)⟩, ?_, ?_⟩
    · rw [w295601 na' w011662, w295601 h0.1 h0.2, ha.2.1, hb.2.1]; ring
    · rw [w309752 na' w011662, w309752 h0.1 h0.2, w295601 h0.1 h0.2, ha.2.2, hb.2.2]; push_cast; ring

theorem w489645 {len : ℝ} {a a' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ w875373 a' = -w875373 a ∧ w553964 a' = w553964 a - len * w875373 a) (n : ℕ) :
    (a ^ n = 0 ↔ a' ^ n = 0) ∧ w875373 (a' ^ n) = -w875373 (a ^ n) ∧
      w553964 (a' ^ n) = w553964 (a ^ n) - len * w875373 (a ^ n) := by
  induction n with
  | zero => simp [w291038, w094607]
  | succ n ih => rw [pow_succ, pow_succ]; exact w055814 ih ha

theorem w926800 {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ w875373 a' = -w875373 a ∧ w553964 a' = w553964 a - len * w875373 a)
    (hb : (b = 0 ↔ b' = 0) ∧ w875373 b' = -w875373 b ∧ w553964 b' = w553964 b - len * w875373 b) :
    (a / b = 0 ↔ a' / b' = 0) ∧ w875373 (a' / b') = -w875373 (a / b) ∧
      w553964 (a' / b') = w553964 (a / b) - len * w875373 (a / b) := by
  by_cases nb : b = 0
  · rw [nb, hb.1.1 nb, div_zero, div_zero]
    simp [w875373, w553964]
  have w011662 : b' ≠ 0 := fun h => nb (hb.1.2 h)
  have inv : ∀ c : Γ, c ≠ 0 → w875373 c⁻¹ = -w875373 c ∧ w553964 c⁻¹ = -w553964 c := fun c hc => by
    have h1 := w295601 (inv_ne_zero hc) hc
    have h2 := w309752 (inv_ne_zero hc) hc
    rw [inv_mul_cancel₀ hc, w291038] at h1
    rw [inv_mul_cancel₀ hc, w094607] at h2
    exact ⟨by linarith, by linarith⟩
  have hi : (b⁻¹ = 0 ↔ b'⁻¹ = 0) ∧ w875373 b'⁻¹ = -w875373 b⁻¹ ∧
      w553964 b'⁻¹ = w553964 b⁻¹ - len * w875373 b⁻¹ := by
    refine ⟨by simp [nb, w011662], ?_, ?_⟩
    · rw [(inv b nb).1, (inv b' w011662).1, hb.2.1]
    · rw [(inv b nb).2, (inv b' w011662).2, (inv b nb).1, hb.2.2]; push_cast; ring
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact w055814 ha hi

theorem w518736 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) :
    v407895 D (u i / u j) ∈ w559789.w083519 D δ u := by
  unfold w559789.w083519
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i,
    List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))

theorem w735299 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : w559789.w897359 D u) (w w' : Valuation F Γ) (δ : F → F)
    (len : ℝ) (H : ∀ g ∈ v013067 D δ u, w875373 (w' g) = -w875373 (w g) ∧
      w553964 (w' g) = w553964 (w g) - len * w875373 (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1))
    (b : Fin 4 → F) (hb : b ∈ [u, w023256 u]) :
    w859662 w' b = w859662 w b ∧ ∀ g ∈ [w859662 w b 0 / w859662 w b 1,
            w859662 w b 0 / w859662 w b 1 * w563421 D (w859662 w b) ^ 8,
            w859662 w b 0 / w859662 w b 1 * w721339 D δ (w859662 w b) ^ 8],
      w875373 (w' g) = -w875373 (w g) ∧ w553964 (w' g) = w553964 (w g) - len * w875373 (w g) := by
  have G : ∀ g ∈ v013067 D δ u, (w g = 0 ↔ w' g = 0) ∧ w875373 (w' g) = -w875373 (w g) ∧
      w553964 (w' g) = w553964 (w g) - len * w875373 (w g) := fun g hg =>
    ⟨by simp, (H g hg).1, (H g hg).2.1⟩
  have mu : ∀ i, u i ∈ v013067 D δ u := fun i =>
    w439672 (by norm_num) (List.mem_append_left _ (w009693 D δ u i))
  have hA : ∀ i j, w (u i) < w (u j) ↔ w' (u i) < w' (u j) := fun i j => by
    have h := (H _ (w467370 (by norm_num) (List.mem_append_left _ (w009693 D δ u j))
      (List.mem_append_left _ (w009693 D δ u i)) (hs.ne i))).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i])),
      div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i]))] at h
    rw [← not_le, ← not_le, h]
  obtain ⟨ρ, rfl⟩ : ∃ ρ : Perm (Fin 4), b = u ∘ ρ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨1, rfl⟩
    · refine ⟨swap 0 2 * swap 1 3, funext fun i => ?_⟩
      fin_cases i <;> simp [w023256, Equiv.swap_apply_def]
  have w066416 : w859662 w (u ∘ ρ) = w859662 w' (u ∘ ρ) := by
    simp only [w859662, Function.comp_apply, hA]
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), w859662 w (u ∘ ρ) = u ∘ τ := by
    unfold w859662
    split_ifs
    · exact ⟨ρ * swap 0 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * swap 0 1 * 1, rfl⟩
    · exact ⟨ρ * 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * 1 * 1, rfl⟩
  refine ⟨w066416.symm, ?_⟩
  rw [hτ]
  have w699616 : ∀ i j, v407895 D (u i / u j) ∈ v013067 D δ u := fun i j =>
    w439672 (by norm_num) (List.mem_append_left _ (w518736 D δ u i j))
  have gj : w721339 D δ (u ∘ τ) ∈ v013067 D δ u :=
    w439672 (by norm_num) (List.mem_append_right _ (List.mem_flatMap.2 ⟨⇑τ, by simp, by simp⟩))
  have w732227 := w926800 (G _ (mu (τ 0))) (G _ (mu (τ 1)))
  have htA := w926800 (G _ (w699616 (τ 0) (τ 1))) (G _ (w699616 (τ 1) (τ 3)))
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · simp only [Function.comp_apply, map_div₀]
    exact w732227.2
  · simp only [w563421, lam, Function.comp_apply, map_mul, map_pow, map_div₀]
    exact (w055814 w732227 (w489645 htA 8)).2
  · simp only [Function.comp_apply, map_mul, map_pow, map_div₀]
    exact (w055814 w732227 (w489645 (G _ gj) 8)).2

theorem w458216 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : w559789.w897359 D u) {B : Set F}
    (C : w280684 D B fun δ _ => v013067 D δ u) (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e')
    (b : Fin 4 → F) (hb : b ∈ [u, w023256 u]) :
    w859662 ((C.S e'.1).w e'.2) b = w859662 ((C.S e.1).w e.2) b ∧ (C.S e'.1).δ e'.2 = (C.S e.1).δ e.2 ∧
    ∃ len : ℝ, 0 < len ∧ ∀ g ∈ [w859662 ((C.S e.1).w e.2) b 0 / w859662 ((C.S e.1).w e.2) b 1,
        w859662 ((C.S e.1).w e.2) b 0 / w859662 ((C.S e.1).w e.2) b 1 * w563421 D (w859662 ((C.S e.1).w e.2) b) ^ 8,
        w859662 ((C.S e.1).w e.2) b 0 / w859662 ((C.S e.1).w e.2) b 1 *
          w721339 D ((C.S e.1).δ e.2) (w859662 ((C.S e.1).w e.2) b) ^ 8],
      w875373 ((C.S e'.1).w e'.2 g) = -w875373 ((C.S e.1).w e.2 g) ∧
      w553964 ((C.S e'.1).w e'.2 g) = w553964 ((C.S e.1).w e.2 g) - len * w875373 ((C.S e.1).w e.2 g) := by
  obtain ⟨hδ, -, len, hlen, H⟩ := C.edge e e' he
  have R := w735299 hs ((C.S e.1).w e.2) ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) len
    (fun g hg => H g hg) b hb
  exact ⟨R.1, hδ.symm, len, hlen, R.2⟩

theorem w224745 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (R : Subalgebra K F) (δ : F → F) (hR : ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R) (s : Fin 4 → F)
    (hs : ∀ i, s i ∈ R ∧ (s i)⁻¹ ∈ R) (hl : (lam D s)⁻¹ ∈ R) :
    s 0 / s 1 * w563421 D s ^ 8 ∈ R ∧ s 0 / s 1 * w721339 D δ s ^ 8 ∈ R := by
  have hc : ∀ c : K, algebraMap K F c ∈ R := R.algebraMap_mem
  have h2' : (2 : F)⁻¹ ∈ R := by have := hc 2⁻¹; rwa [map_inv₀, map_ofNat] at this
  have hd : ∀ a b : F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb => by
    rw [div_eq_mul_inv]; exact R.mul_mem ha hb
  have w157548 : ∀ i j, s i / s j ∈ R ∧ (s i / s j)⁻¹ ∈ R := fun i j => by
    rw [inv_div]
    exact ⟨hd _ _ (hs i).1 (hs j).2, hd _ _ (hs j).1 (hs i).2⟩
  have hom : ∀ i j, v407895 D (s i / s j) ∈ R := fun i j => hd _ _ (hR _ (w157548 i j).1).1 (w157548 i j).2
  have htA : w563421 D s ∈ R := hd _ _ (hom 0 1) hl
  have w257781 : w721339 D δ s ∈ R := by
    have a := w157548 0 1
    have b := w157548 1 3
    refine hd _ _ (hd _ _ (hd _ _ (R.sub_mem (R.mul_mem (hR _ a.1).2 (hR _ b.1).1)
      (R.mul_mem (hR _ b.1).2 (hR _ a.1).1)) ?_) h2') hl
    rw [mul_inv]; exact R.mul_mem a.2 b.2
  exact ⟨R.mul_mem (w157548 0 1).1 (R.pow_mem htA 8), R.mul_mem (w157548 0 1).1 (R.pow_mem w257781 8)⟩

theorem w908609 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : w559789.w897359 D u) {B : Set F} (hB : w257818 D u ⊆ B)
    (S : v895175 2 K F D) (q : F → F) (d : S.Dir) (hf : w464291 S q B d) (b : Fin 4 → F)
    (hb : b ∈ [u, w023256 u]) :
    0 ≤ w875373 (S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1 * w563421 D (w859662 (S.w d) b) ^ 8)) ∧
    0 ≤ w875373 (S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1 * w721339 D (S.δ d) (w859662 (S.w d) b) ^ 8)) := by
  obtain ⟨R, hB', hR⟩ := hf
  have hb' : b = u ∨ b = w023256 u := by simpa using hb
  have hlist : ∀ i, ∃ k, b i = u k := fun i => by
    rcases hb' with rfl | rfl
    · exact ⟨i, rfl⟩
    · fin_cases i
      exacts [⟨2, by simp [w023256]⟩, ⟨3, by simp [w023256]⟩, ⟨0, by simp [w023256]⟩,
        ⟨1, by simp [w023256]⟩]
  have w066416 : ∀ i, ∃ k, w859662 (S.w d) b i = u k := fun i => by
    simp only [w859662, Function.comp_apply]; exact hlist _
  have hu' : ∀ k, u k ∈ R ∧ (u k)⁻¹ ∈ R := fun k =>
    hB' _ (hB (Set.mem_union_left _ (Or.inl ⟨k, rfl⟩)))
  obtain ⟨a, ha⟩ := w066416 1
  obtain ⟨c, hc⟩ := w066416 3
  have hl : lam D (w859662 (S.w d) b) = v407895 D (u a / u c) := by unfold lam; rw [ha, hc]
  have hm := w224745 R (S.δ d) (fun g hg => ⟨(hR g hg).1, (hR g hg).2.1⟩)
    (w859662 (S.w d) b) (fun i => by obtain ⟨k, hk⟩ := w066416 i; rw [hk]; exact hu' k)
    (by rw [hl]; exact (hB' _ (hB (Set.mem_union_right _ (Or.inl ⟨a, c, rfl⟩)))).2)
  exact ⟨(hR _ hm.1).2.2.2, (hR _ hm.2).2.2.2⟩

theorem w126825 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : w559789.w897359 D u) (hu : w985607 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {L Θ : Γ} (S : v895175 2 K F D) (hN : w582286 u S L Θ) (w478534 : w938812) (d : S.Dir) (q : F → F)
    (w890221 : w910758 S q (v013067 D (S.δ d) u) d) (b : Fin 4 → F) (hb : b ∈ [u, w023256 u])
    (hy : w680947 D (S.w d) (S.δ d) b ≠ 0) (hy0 : w875373 (w680947 D (S.w d) (S.δ d) b) = 0) :
    0 ≤ w875373 (S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1 * w563421 D (w859662 (S.w d) b) ^ 8)) ∧
    0 ≤ w875373 (S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1 * w721339 D (S.δ d) (w859662 (S.w d) b) ^ 8)) := by
  have hb' : w859662 (S.w d) b ∈ [w859662 (S.w d) u, w023256 (w859662 (S.w d) u)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    rcases hb with rfl | rfl
    · exact .inl rfl
    · exact .inr (w763004 _ _)
  have hE := (w478534 K F D u hs S L Θ hN hu d q w890221) _ hb'
  have hy' : w822701 D (S.w d) (S.δ d) (w859662 (S.w d) b) ≠ 0 := hy
  have w049452 : w875373 (w822701 D (S.w d) (S.δ d) (w859662 (S.w d) b)) = 0 := hy0
  apply hE.2.2.1
  by_cases h0 : w875373 (S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1)) = 0
  · rw [h0]; exact dvd_zero 8
  · have w376869 := (hE.2.2.2 h0 hy' w049452).1
    rw [w376869]

theorem w751236 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : w553964 a ≤ w553964 b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  rcases (w159508 ha hb).1 h with h | h
  · exact h.le
  · exact h.1.le

theorem w424411 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    w553964 (a / b) = w553964 a - w553964 b := by
  have h := w309752 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem w334649 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w859662 w b 0 + w859662 w b 1 = b 0 + b 1 := by
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h2 : w (b 3) < w (b 2) <;>
    simp [w859662, h1, h2, Equiv.swap_apply_def, add_comm]

theorem w528016 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (w859662 w b 2) ≤ w (w859662 w b 3) := by
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h2 : w (b 3) < w (b 2) <;>
    simp [w859662, h1, h2, Equiv.swap_apply_def]
  · exact h2.le
  · exact not_lt.1 h2
  · exact h2.le
  · exact not_lt.1 h2

theorem w731610 {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (h : ∀ i, ∃ j, a i = b j) : n746359 w a ≤ n746359 w b :=
  Finset.sup_le fun i _ => by
    obtain ⟨j, hj⟩ := h i
    rw [hj]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem w898604 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : w559789.w897359 D u) {L Θ : Γ} (S : v895175 2 K F D)
    (hN : w582286 u S L Θ) (d : S.Dir) (b : Fin 4 → F) (hb : b ∈ [u, w023256 u])
    (h1 : S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1) < 1)
    (h0 : w553964 (S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1)) = 0) :
    S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1 * w563421 D (w859662 (S.w d) b) ^ 8) < 1 ∧
    S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1 * w721339 D (S.δ d) (w859662 (S.w d) b) ^ 8) < 1 := by
  obtain ⟨-, -, w423507, w512097, w650868, -, w264725⟩ := hN
  obtain ⟨-, hsum, w774246, w627908⟩ := w264725 d
  have w055743 : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact hs.ne
    · rw [List.mem_singleton.1 h]
      intro i; fin_cases i <;> simp [w023256, hs.ne]
  have w954584 : w960669 D (S.w d) (S.δ d) (w859662 (S.w d) b) Θ ∧ S.w d (b 0 + b 1) < n746359 (S.w d) b := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact ⟨w774246, hsum⟩
    · rw [List.mem_singleton.1 h, w456398.w763004]
      refine ⟨w627908, ?_⟩
      have h4 := hs.eq
      simp only [Fin.sum_univ_four] at h4
      have e1 : w023256 u 0 + w023256 u 1 = -(u 0 + u 1) := by
        simp only [w023256]; simp; linear_combination h4
      have e2 : n746359 (S.w d) (w023256 u) = n746359 (S.w d) u := le_antisymm
        (w731610 _ _ _ fun i => ⟨![2, 3, 0, 1] i, by fin_cases i <;> rfl⟩)
        (w731610 _ _ _ fun i => ⟨![2, 3, 0, 1] i, by fin_cases i <;> rfl⟩)
      rw [e1, Valuation.map_neg, e2]; exact hsum
  obtain ⟨hH, w718680⟩ := w954584
  set w := S.w d with hw
  set b' := w859662 w b with hb'
  have w878976 : ∀ i, b' i ≠ 0 := fun i => by
    obtain ⟨j, hj⟩ := (w456398.w803338 w b i).1
    rw [hb', hj]; exact w055743 j
  have hnA : n746359 w b' = n746359 w b := le_antisymm
    (w731610 w _ _ fun i => (w456398.w803338 w b i).1)
    (w731610 w _ _ fun i => by
      obtain ⟨j, hj⟩ := (w456398.w803338 w b i).2; exact ⟨j, hj.symm⟩)
  have w783437 : w (b' 0) < w (b' 1) := by
    have w860464 := h1
    rw [map_div₀] at w860464
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (w878976 1)))).1 w860464
  have w709795 : w (b' 1) < n746359 w b' := by
    rw [← Valuation.map_add_eq_of_lt_right w w783437, hb', w334649, ← hb', hnA]
    exact w718680
  have h3 : w (b' 3) = n746359 w b' := by
    by_contra w713276
    have hle : w (b' 3) ≤ n746359 w b' := Finset.le_sup (f := fun i => w (b' i)) (Finset.mem_univ 3)
    have w278696 := lt_of_le_of_ne hle w713276
    have : n746359 w b' < n746359 w b' := by
      refine (Finset.sup_lt_iff (lt_of_le_of_lt bot_le w709795)).2 fun i _ => ?_
      fin_cases i
      · exact lt_trans w783437 w709795
      · exact w709795
      · exact lt_of_le_of_lt (w528016 w b) w278696
      · exact w278696
    exact lt_irrefl _ this
  obtain ⟨hc1, -, hc3, w148024, -⟩ := hH h3
  have w416526 : S.w579066 2 ≠ 0 := (map_ne_zero _).2 (w619760 (K := K))
  have w279899 : (2 : F) ≠ 0 := fun h => w416526 (by rw [h, map_zero])
  have w503105 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 w279899
  have w079205 : w553964 (w 2) < 0 := by
    rw [hw, S.size]
    have w387345 := S.small
    have ho := S.w342915 2
    simp only [Nat.cast_ofNat] at w387345
    rcases (w589295 w416526 one_ne_zero).1 w387345 with h | h
    · rwa [w094607] at h
    · rw [w291038, ho] at h; exact absurd h.2 (lt_irrefl 0)
  have w308207 : w553964 Θ < 0 := by
    rcases (w589295 w423507 one_ne_zero).1 w650868 with h | h
    · rwa [w094607] at h
    · rw [w291038, w512097] at h; exact absurd h.2 (lt_irrefl 0)
  have w671926 : w (b' 0 / b' 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero (w878976 0) (w878976 1))
  have w802287 : 0 < w875373 (w (b' 0 / b' 1)) := by
    rcases (w589295 w671926 one_ne_zero).1 h1 with h | h
    · rw [w094607, h0] at h; exact absurd h (lt_irrefl 0)
    · exact h.2
  constructor
  · by_cases hX : w (b' 0 / b' 1 * w563421 D b' ^ 8) = 0
    · rw [hX]; exact zero_lt_one
    have key : w (b' 0 / b' 1 * w563421 D b' ^ 7) ^ 8 =
        w (b' 0 / b' 1 * w563421 D b' ^ 8) ^ 7 * w (b' 0 / b' 1) := by
      rw [← map_pow, ← map_pow, ← map_mul]; congr 1; ring
    have hT : w (b' 0 / b' 1 * w563421 D b' ^ 7) ≠ 0 := fun h => by
      have k := key
      rw [h, zero_pow (by norm_num)] at k
      exact mul_ne_zero (pow_ne_zero _ hX) w671926 k.symm
    have hl := congrArg w553964 key
    rw [w814998 hT, w309752 (pow_ne_zero _ hX) w671926, w814998 hX, h0] at hl
    have w221876 : w (b' 1 / b' 3) ≠ 0 :=
      (Valuation.ne_zero_iff w).2 (div_ne_zero (w878976 1) (w878976 3))
    have w633280 : w553964 Θ ≤ w553964 (w (b' 1 / b' 3)) := w751236 w423507 hc1
    have hM : w553964 (max (w 2 ^ 7 * Θ ^ 4 / w (b' 1 / b' 3) ^ 3) (Θ ^ 7)) < 0 := by
      rcases max_choice (w 2 ^ 7 * Θ ^ 4 / w (b' 1 / b' 3) ^ 3) (Θ ^ 7) with h | h <;> rw [h]
      · rw [w424411 (mul_ne_zero (pow_ne_zero _ w503105) (pow_ne_zero _ w423507))
          (pow_ne_zero _ w221876), w309752 (pow_ne_zero _ w503105) (pow_ne_zero _ w423507), w814998 w503105,
          w814998 w423507, w814998 w221876]
        push_cast; linarith
      · rw [w814998 w423507]; push_cast; linarith
    have w171548 := w751236 hT hc3
    push_cast at hl
    exact w456398.w947115 (by linarith)
  · by_cases hY : w (b' 0 / b' 1 * w721339 D (S.δ d) b' ^ 8) = 0
    · rw [hY]; exact zero_lt_one
    have key : w ((b' 0 / b' 1) ^ 2 * w721339 D (S.δ d) b' ^ 14) ^ 4 =
        w (b' 0 / b' 1 * w721339 D (S.δ d) b' ^ 8) ^ 7 * w (b' 0 / b' 1) := by
      rw [← map_pow, ← map_pow, ← map_mul]; congr 1; ring
    have w513829 : w ((b' 0 / b' 1) ^ 2 * w721339 D (S.δ d) b' ^ 14) ≠ 0 := fun h => by
      have k := key
      rw [h, zero_pow (by norm_num)] at k
      exact mul_ne_zero (pow_ne_zero _ hY) w671926 k.symm
    have hl := congrArg w553964 key
    rw [w814998 w513829, w309752 (pow_ne_zero _ hY) w671926, w814998 hY, h0] at hl
    push_cast at hl
    rcases max_choice (w 2 ^ 7) (w (b' 0 / b' 1) ^ 2) with h | h <;> rw [h] at w148024
    · have w055339 := w751236 w513829 w148024
      rw [w814998 w503105] at w055339
      push_cast at w055339
      exact w456398.w947115 (by linarith)
    · have w376869 : w (b' 0 / b' 1 * w721339 D (S.δ d) b' ^ 8) ^ 7 * w (b' 0 / b' 1) ≤
          w (b' 0 / b' 1) ^ 8 := by
        rw [← key, show w (b' 0 / b' 1) ^ 8 = (w (b' 0 / b' 1) ^ 2) ^ 4 by rw [← pow_mul]]
        exact pow_le_pow_left' w148024 4
      rcases (w159508 (mul_ne_zero (pow_ne_zero _ hY) w671926) (pow_ne_zero _ w671926)).1 w376869 with h | h
      · rw [w309752 (pow_ne_zero _ hY) w671926, w814998 hY, w814998 w671926, h0] at h
        push_cast at h
        exact w456398.w947115 (by linarith)
      · obtain ⟨hlg, w088828⟩ := h
        rw [w295601 (pow_ne_zero _ hY) w671926, w650837 hY, w650837 w671926] at w088828
        rw [w309752 (pow_ne_zero _ hY) w671926, w814998 hY, w814998 w671926, h0] at hlg
        push_cast at w088828 hlg
        refine (w589295 hY one_ne_zero).2 (.inr ⟨?_, ?_⟩)
        · rw [w094607]; linarith
        · rw [w291038]; linarith

theorem w168174 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (ψ : F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (h2 : (2 : F) ≠ 0)
    (hl : lam D u ≠ 0) :
    w721339 D δ u - w721339 D δ' u =
      (δ (u 0 / u 1) - δ' (u 0 / u 1) - ψ * D (u 0 / u 1)) / (2 * (u 0 / u 1)) -
        (δ (u 1 / u 3) - δ' (u 1 / u 3) - ψ * D (u 1 / u 3)) / (2 * (u 1 / u 3)) * w563421 D u := by
  have hg : u 0 / u 1 ≠ 0 := div_ne_zero (hu 0) (hu 1)
  have hh : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  simp only [w721339, w403562, symbol, w563421, lam, v407895] at hl ⊢
  generalize u 0 / u 1 = g at hg hl ⊢
  generalize u 1 / u 3 = h at hh hl ⊢
  have w706330 : D h ≠ 0 := by
    intro e
    simp [e] at hl
  field_simp
  ring

theorem w724138 {F : Type} [Field F] (v : Valuation F Γ) (x g : F)
    (h : v x ≤ v 2 * v g) : v (x / (2 * g)) ≤ 1 := by
  rw [map_div₀, map_mul]
  exact div_le_one_of_le₀ h zero_le

theorem w525491 {X T A J : Γ} (hX : X ≠ 0) (w948457 : X ≤ max 1 T) (w671926 : A ≠ 0)
    (w755786 : w875373 A = 0) (w074880 : w875373 (A * T ^ 8) = 0) (hA : A < 1) (ht : A * T ^ 8 < 1)
    (hj : 1 ≤ A * J ^ 8) : w553964 X < w553964 J := by
  have w513829 : J ≠ 0 := by
    rintro rfl
    simp at hj
  have w403622 : w553964 A < 0 := by
    rcases (w589295 w671926 one_ne_zero).1 hA with c | ⟨_, c⟩
    · simpa [w094607] using c
    · rw [w291038, w755786] at c
      exact absurd c (lt_irrefl 0)
  have w662867 : A * J ^ 8 ≠ 0 := mul_ne_zero w671926 (pow_ne_zero _ w513829)
  have w189594 := w814998 w513829 8
  push_cast at w189594
  have w482163 : 0 ≤ w553964 A + 8 * w553964 J := by
    rcases (w159508 one_ne_zero w662867).1 hj with c | ⟨c, _⟩
    · rw [w094607, w309752 w671926 (pow_ne_zero _ w513829), w189594] at c
      linarith
    · rw [w094607, w309752 w671926 (pow_ne_zero _ w513829), w189594] at c
      linarith
  have hX1 : X ≤ 1 → w553964 X ≤ 0 := by
    intro h
    rcases (w159508 hX one_ne_zero).1 h with c | ⟨c, _⟩
    · rw [w094607] at c
      linarith
    · rw [w094607] at c
      linarith
  by_cases hT : T = 0
  · subst hT
    rw [max_eq_left zero_le] at w948457
    have := hX1 w948457
    linarith
  · have w792150 : A * T ^ 8 ≠ 0 := mul_ne_zero w671926 (pow_ne_zero _ hT)
    have w046463 := w814998 hT 8
    push_cast at w046463
    have w489994 : w553964 A + 8 * w553964 T < 0 := by
      rcases (w589295 w792150 one_ne_zero).1 ht with c | ⟨_, c⟩
      · rw [w094607, w309752 w671926 (pow_ne_zero _ hT), w046463] at c
        exact c
      · rw [w291038, w074880] at c
        exact absurd c (lt_irrefl 0)
    rcases le_max_iff.1 w948457 with h | h
    · have := hX1 h
      linarith
    · rcases (w159508 hX hT).1 h with c | ⟨c, _⟩
      · linarith
      · linarith

theorem w820001 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D :
    Derivation K F F}
    (S : v895175 2 K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hA : S.w579066 (u 0 / u 1) < 1)
    (ht : S.w579066 (u 0 / u 1 * w563421 D u ^ 8) < 1) (d : S.Dir)
    (hj : 1 ≤ S.w579066 (u 0 / u 1 * w721339 D (S.δ d) u ^ 8)) (d' : S.Dir) :
    S.w d' (u 0 / u 1 * w721339 D (S.δ d') u ^ 8) = S.w d' (u 0 / u 1 * w721339 D (S.δ d) u ^ 8) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  obtain ⟨φ', hφ'⟩ := S.compat d'
  simp only [Nat.cast_ofNat] at hφ hφ'
  suffices key : S.w d' (w721339 D (S.δ d') u) = S.w d' (w721339 D (S.δ d) u) by
    rw [map_mul, map_mul, map_pow, map_pow, key]
  by_cases hab : w721339 D (S.δ d) u = w721339 D (S.δ d') u
  · rw [hab]
  have w279899 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]
    exact (map_ne_zero (algebraMap K F)).2 two_ne_zero
  have hl : lam D u ≠ 0 := by
    intro hl
    apply hab
    simp [w721339, hl]
  have hd := w168174 D (S.δ d) (S.δ d') (φ - φ') u hu w279899 hl
  have w700477 : ∀ g, S.w579066 (S.δ d g - S.δ d' g - (φ - φ') * D g) ≤ S.w579066 2 * S.w579066 g := by
    intro g
    have e : S.δ d g - S.δ d' g - (φ - φ') * D g =
        (S.δ d g - S.δ0 g - φ * D g) - (S.δ d' g - S.δ0 g - φ' * D g) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le (hφ g) (hφ' g))
  have hX : S.w579066 (w721339 D (S.δ d) u - w721339 D (S.δ d') u) ≤ max 1 (S.w579066 (w563421 D u)) := by
    rw [hd]
    refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
    · exact w724138 _ _ _ (w700477 _)
    · rw [map_mul]
      exact mul_le_of_le_one_left'
        (w724138 _ _ _ (w700477 _))
  have w713276 : w721339 D (S.δ d) u - w721339 D (S.δ d') u ≠ 0 := sub_ne_zero.2 hab
  have w671926 : S.w579066 (u 0 / u 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero (hu 0) (hu 1))
  have w074880 := S.w342915 (u 0 / u 1 * w563421 D u ^ 8)
  rw [map_mul, map_pow] at w074880 ht hj
  have hlt := w525491 ((Valuation.ne_zero_iff _).2 w713276) hX w671926 (S.w342915 _) w074880 hA ht hj
  have ha0 : w721339 D (S.δ d) u ≠ 0 := by
    intro e
    rw [e, map_zero] at hj
    simp at hj
  have hw : S.w d' (w721339 D (S.δ d) u - w721339 D (S.δ d') u) < S.w d' (w721339 D (S.δ d) u) := by
    refine (w589295 ((Valuation.ne_zero_iff _).2 w713276) ((Valuation.ne_zero_iff _).2 ha0)).2 (.inl ?_)
    rw [S.size, S.size]
    exact hlt
  have e : w721339 D (S.δ d') u = w721339 D (S.δ d) u - (w721339 D (S.δ d) u - w721339 D (S.δ d') u) := by ring
  rw [e]
  exact Valuation.map_sub_eq_of_lt_left _ hw

theorem w041613 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B :
    Set F}
    {T : (F → F) → (F → F) → Set F} (C : w280684 D B T) (P : Set C.V) (val : (Σ x, (C.S x).Dir) → Γ)
    (h1 : ∀ x ∈ P, ∀ d, val ⟨x, d⟩ ≠ 0 → 0 ≤ w553964 (val ⟨x, d⟩) →
      (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ w553964 (val ⟨x, d'⟩) = w553964 (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ w875373 (val ⟨x, d'⟩)) → ∀ d', w875373 (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → e.1 ∈ P → val e ≠ 0 → val e' ≠ 0 ∧ w875373 (val e') = -w875373 (val e) ∧
      ∃ l : ℝ, 0 < l ∧ w553964 (val e') = w553964 (val e) - l * w875373 (val e))
    (h3 : ∀ x ∈ P, ∀ d, (¬ ∃ e', C.Edge ⟨x, d⟩ e') → 0 ≤ w875373 (val ⟨x, d⟩))
    (h4 : ∀ e e', C.Edge e e' → e.1 ∈ P → e'.1 ∉ P → val e' < 1)
    (hout : ∃ x, x ∉ P) (e : Σ x, (C.S x).Dir) (he : e.1 ∈ P) (w713276 : val e ≠ 0) : w553964 (val e) < 0 :=
        by
  by_contra hc
  rw [not_lt] at hc
  have := C.finite
  let A : Set C.V := {x | x ∈ P ∧ ∃ d, val ⟨x, d⟩ ≠ 0 ∧ 0 ≤ w553964 (val ⟨x, d⟩)}
  let m : C.V → ℝ := fun x => if h : x ∈ A then w553964 (val ⟨x, h.2.choose⟩) else 0
  have hm : ∀ x ∈ P, ∀ d, val ⟨x, d⟩ ≠ 0 → 0 ≤ w553964 (val ⟨x, d⟩) → m x = w553964 (val ⟨x, d⟩) :=
    fun x hx d n c => by
      have h : x ∈ A := ⟨hx, d, n, c⟩
      simp only [m, dif_pos h]
      exact ((h1 x hx d n c).1 _).2
  obtain ⟨x0, ⟨hx0, d0, n1, w747348⟩, hx⟩ :=
    Set.exists_max_image A m (Set.toFinite _) ⟨e.1, he, e.2, w713276, hc⟩
  rw [hm x0 hx0 d0 n1 w747348] at hx
  set M := w553964 (val ⟨x0, d0⟩)
  have top : ∀ x ∈ P, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ w553964 (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ w553964 (val ⟨x, d⟩) = M ∧ w875373 (val ⟨x, d⟩) = 0 := by
    rintro x hxP ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x hxP d n (by rw [c]; exact w747348)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    by_cases hE : ∃ e', C.Edge ⟨x, d'⟩ e'
    · obtain ⟨e', w681963⟩ := hE
      obtain ⟨n', -, l, hl, el⟩ := h2 _ _ w681963 hxP (p d').1
      by_contra hn
      have : (w875373 (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < w553964 (val e') := by rw [el, (p d').2, c]; nlinarith
      by_cases hP' : e'.1 ∈ P
      · have w128421 : 0 ≤ w553964 (val ⟨e'.1, e'.2⟩) := w747348.trans lt.le
        exact absurd (hm e'.1 hP' e'.2 n' w128421 ▸ hx e'.1 ⟨hP', e'.2, n', w128421⟩) (not_le.2 lt)
      · have w258666 : 1 < val e' := (w589295 one_ne_zero n').2 (.inl (by rw [w094607]; linarith))
        exact absurd (h4 _ _ w681963 hxP hP') (not_lt.2 w258666.le)
    · exact h3 x hxP d' hE
  have all := w780093 C (fun x => x ∈ P ∧ ∃ d, val ⟨x, d⟩ ≠ 0 ∧ w553964 (val ⟨x, d⟩) = M)
    (fun e e' w681963 h => by
      obtain ⟨n, c, o⟩ := top _ h.1 h.2 e.2
      obtain ⟨n', o', l, -, el⟩ := h2 _ _ w681963 h.1 n
      have w234606 : w553964 (val e') = M := by
        rw [el, show w875373 (val e) = 0 from o, show w553964 (val e) = M from c]; simp
      have hP' : e'.1 ∈ P := by
        by_contra hP'
        have w012489 : w875373 (val e') = 0 := by rw [o', show w875373 (val e) = 0 from o]; simp
        exact absurd (h4 _ _ w681963 h.1 hP')
          (not_lt.2 (w555395 n' (by rw [w234606]; exact w747348) w012489))
      exact ⟨hP', e'.2, n', w234606⟩) ⟨hx0, d0, n1, rfl⟩
  obtain ⟨y, hy⟩ := hout
  exact hy (all y).1

theorem w937285 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  intro h
  apply two_ne_zero (α := K)
  apply (algebraMap K F).injective
  rw [map_ofNat, h, map_zero]

theorem w884286 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (g : F) (a : Fin 4 → F) :
    w875373 (S.w579066 g / n746359 S.w579066 a ^ 2) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => S.w579066 (a i)
  unfold n746359
  rw [hi, ← map_pow, ← map_div₀]
  exact S.w342915 _

theorem w919036 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (u : Fin 4 → F) : w875373 (w580876 D S.w579066 S.δ0 u) = 0 := by
  unfold w580876
  rcases max_choice (w680947 D S.w579066 S.δ0 u) (w680947 D S.w579066 S.δ0 (w023256 u)) with h | h <;> rw [h] <;>
    · unfold w680947 w822701; exact w884286 S _ _

theorem w210381 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {B : Set F} (C : w280684 D B fun δ _ => v013067 D δ u)
    (y z : C.V) : (C.S y).w579066 2 = (C.S z).w579066 2 := by
  have h2 := w937285 (K := K) (F := F)
  have hc : ∀ x d, w875373 ((C.S x).w d 2) = 0 := fun x d => by
    have := (C.S x).const d 2
    rwa [map_ofNat] at this
  refine w780093 C (fun x => (C.S x).w579066 2 = (C.S z).w579066 2) (fun e e' he h => ?_) rfl y
  have hm : (2 : F) ∈ v013067 D ((C.S e.1).δ e.2) u := by
    unfold v013067
    exact w439672 (by norm_num) (List.mem_append_left _ (by unfold w559789.w083519; simp))
  have n : (C.S e.1).w e.2 2 ≠ 0 := by simpa using h2
  obtain ⟨-, l, -, hl⟩ := w620796 C he hm n
  rw [← h]
  refine w089301 (by simpa using h2) (by simpa using h2) ?_ (by rw [(C.S _).w342915, (C.S _).w342915])
  rw [← (C.S e'.1).size e'.2, hl, hc, (C.S e.1).size]
  simp

theorem w488335 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    ∃ g, w680947 D w δ b = w g := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w (w859662 w b i)
  unfold w680947 w822701
  refine ⟨w859662 w b 0 * w859662 w b 1 * w281531 D δ (w859662 w b)
    (if w (w859662 w b 0) < w (w859662 w b 1) then 1 / 7 else 0) ^ 4 / w859662 w b j ^ 2, ?_⟩
  rw [map_div₀, map_pow]
  unfold n746359
  rw [hj]

theorem w163128 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w w' : Valuation F Γ} (δ : F → F) {b : Fin 4 → F}
    (hb : ∀ i, b i ≠ 0) (hc : ∀ i j, w (b i) < w (b j) ↔ w' (b i) < w' (b j))
    (h : w680947 D w δ b ≠ 0) : w680947 D w' δ b ≠ 0 := by
  have hs : w859662 w b = w859662 w' b := by unfold w859662; simp only [hc 1 0, hc 3 2]
  obtain ⟨w450000, e0⟩ : ∃ k, w859662 w' b 0 = b k := ⟨_, rfl⟩
  obtain ⟨w456038, e1⟩ : ∃ k, w859662 w' b 1 = b k := ⟨_, rfl⟩
  unfold w680947 w822701 at h ⊢
  rw [hs, e0, e1] at h
  simp only [hc w450000 w456038] at h
  rw [e0, e1]
  refine div_ne_zero (fun h0 => h ?_) (pow_ne_zero _ ?_)
  · rw [map_eq_zero] at h0
    rw [h0, map_zero, zero_div]
  · unfold n746359
    refine (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w' (w859662 w' b i)) (Finset.mem_univ 0))).ne'
    simpa [e0, zero_lt_iff] using hb w450000

theorem w304863 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : w559789.w897359 D u) {B : Set F}
    (C : w280684 D B fun δ _ => v013067 D δ u) (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e')
    (b : Fin 4 → F) (w367314 : b ∈ [u, w023256 u]) {M : Γ} (w646646 : M ≠ 0) (hMod : w875373 M = 0)
    (h : w680947 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) b = M) :
    w680947 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b = M := by
  obtain ⟨len, -, hBe⟩ := w246540 hs C e e' he
  obtain ⟨w278936, w337364⟩ := hBe b w367314
  rw [h, hMod] at w278936 w337364
  simp only [neg_zero, Int.cast_zero, mul_zero, sub_zero] at w278936 w337364
  obtain ⟨hδ, -, l, -, hg⟩ := C.edge e e' he
  have w472162 : (C.S e.1).δ e.2 = (C.S e'.1).δ e'.2 := hδ
  have hbu : ∀ i, ∃ k, b i = u k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at w367314
    rcases w367314 with rfl | rfl
    · exact fun i => ⟨i, rfl⟩
    · intro i; fin_cases i
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have w156631 : ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hbu i
    rw [hk]
    exact hs.ne k
  have hmem : ∀ i j, b j / b i ∈ v013067 D ((C.S e.1).δ e.2) u := fun i j => by
    obtain ⟨k, hk⟩ := hbu i
    obtain ⟨k', hk'⟩ := hbu j
    rw [hk, hk']
    exact w467370 (by norm_num) (List.mem_append_left _ (w009693 D _ u k'))
      (List.mem_append_left _ (w009693 D _ u k)) (hs.ne k)
  have hcmp : ∀ i j, (C.S e.1).w e.2 (b i) < (C.S e.1).w e.2 (b j) ↔
      (C.S e'.1).w e'.2 (b i) < (C.S e'.1).w e'.2 (b j) := fun i j => by
    have := (hg _ (hmem i j)).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using w156631 i)),
      div_le_one₀ (zero_lt_iff.2 (by simpa using w156631 i))] at this
    rw [← not_le, ← not_le, this]
  have hne' : w680947 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b ≠ 0 := by
    rw [← w472162]
    exact w163128 D _ w156631 hcmp (by rw [h]; exact w646646)
  exact w089301 hne' w646646 w337364 (w278936.trans hMod.symm)

theorem w329148 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : w559789.w897359 D u)
    (hu : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) {B : Set F} (hB : w257818 D u ⊆ B)
    (C : w280684 D B fun δ _ => v013067 D δ u) {L Θ : Γ} (hN : ∀ x, w582286 u (C.S x) L Θ)
    (w512847 : ∀ x, w526652 u (C.S x) Θ) (w299347 : w731940) (w929447 : w940889) (w478534 : w938812) (x : C.V)
    (hx : ∀ y, w580876 D (C.S y).w579066 (C.S y).δ0 u ≤ w580876 D (C.S x).w579066 (C.S x).δ0 u) (b : Fin 4 → F)
    (hb : b ∈ [u, w023256 u]) (z : C.V) (d0 : (C.S z).Dir)
    (h0 : w680947 D ((C.S z).w d0) ((C.S z).δ d0) b = w580876 D (C.S x).w579066 (C.S x).δ0 u)
    (hQ : w553964 ((C.S z).w579066 (b 0)) ≠ w553964 ((C.S z).w579066 (b 1))) :
    ∀ d, w680947 D ((C.S z).w d) ((C.S z).δ d) b = w580876 D (C.S x).w579066 (C.S x).δ0 u := by
  set M := w580876 D (C.S x).w579066 (C.S x).δ0 u with hM
  have hT := w700041 hs hu hB C hN w512847 w299347 w478534 x hx
  have h2 := w937285 (K := K) (F := F)
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have w285666 : (C.S x).w579066 2 ^ 4 * Θ ^ 2 ≤ M := hT.1
  have w646646 : M ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 4 (by simpa using h2))
    (pow_ne_zero 2 hΘ) (le_antisymm (h0 ▸ w285666) zero_le')
  have hMod : w875373 M = 0 := w919036 _ u
  obtain ⟨-, Y, w597482, w691647, w185478, w427586⟩ := w299347 K F D u hs (C.S z) L Θ (hN z) (w512847 z)
  have w167856 : Y < M := lt_of_lt_of_le w185478
    (max_le (hx z) (by rw [w210381 C z x]; exact w285666))
  have w106592 : w553964 Y < w553964 M := by
    rcases (w589295 w597482 w646646).1 w167856 with h | ⟨-, h⟩
    · exact h
    · rw [hMod, w691647] at h
      exact absurd h (lt_irrefl _)
  have hy := w427586 d0 b hb
  rw [h0, max_eq_left w167856.le] at hy
  have hy0 : Y < w680947 D (C.S z).w579066 (C.S z).δ0 b := by
    rcases lt_or_ge Y (w680947 D (C.S z).w579066 (C.S z).δ0 b) with h | hle
    · exact h
    rw [max_eq_right hle] at hy
    linarith
  rw [max_eq_left hy0.le] at hy
  have w389500 : w875373 (w680947 D (C.S z).w579066 (C.S z).δ0 b) = 0 := by
    obtain ⟨g, hg⟩ := w488335 D (C.S z).w579066 (C.S z).δ0 b
    rw [hg]
    exact (C.S z).w342915 g
  have heq : w680947 D (C.S z).w579066 (C.S z).δ0 b = M :=
    w089301 (zero_le'.trans_lt hy0).ne' w646646 hy.symm (by rw [w389500, hMod])
  have hyz : w580876 D (C.S z).w579066 (C.S z).δ0 u = M := by
    refine le_antisymm (hx z) ?_
    rw [← heq]
    have hb' := hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with h | h <;> rw [h] <;> unfold w580876
    exacts [le_max_left _ _, le_max_right _ _]
  have hxz : ∀ y', w580876 D (C.S y').w579066 (C.S y').δ0 u ≤ w580876 D (C.S z).w579066 (C.S z).δ0 u :=
    fun y' => (hx y').trans hyz.ge
  have w270907 := w700041 hs hu hB C hN w512847 w299347 w478534 z hxz
  have hnm := (w922020 hs (C.S z) (hN z) b hb hQ).1
  intro d
  rw [← hyz]
  exact w929447 K F D u hs (C.S z) L Θ (hN z) (w512847 z) w270907 hnm b hb (heq.trans hyz.symm) d

theorem w076368 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : w559789.w897359 D u) (hu : w985607 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : w257818 D u ⊆ B) (C : w280684 D B fun δ _ => v013067 D δ u) {L Θ : Γ}
    (hN : ∀ x, w582286 u (C.S x) L Θ) (w512847 : ∀ x, w526652 u (C.S x) Θ) (w299347 : w731940) (w929447 : w940889) (w478534 :
        w938812)
    (x : C.V) (hx : ∀ y, w580876 D (C.S y).w579066 (C.S y).δ0 u ≤ w580876 D (C.S x).w579066 (C.S x).δ0 u) (b : Fin 4 →
        F)
    (hb : b ∈ [u, w023256 u]) (y : C.V) (d' : (C.S y).Dir)
    (hya : w680947 D ((C.S y).w d') ((C.S y).δ d') b = w580876 D (C.S x).w579066 (C.S x).δ0 u)
    (hQ : w553964 ((C.S y).w579066 (b 0)) ≠ w553964 ((C.S y).w579066 (b 1))) :
    w580876 D (C.S x).w579066 (C.S x).δ0 u ≠ 0 ∧ w875373 (w580876 D (C.S x).w579066 (C.S x).δ0 u) = 0 ∧
    ∀ z, Relation.ReflTransGen (fun z z' : C.V => w553964 ((C.S z).w579066 (b 0)) ≠ w553964 ((C.S z).w579066 (b 1)) ∧
      w553964 ((C.S z').w579066 (b 0)) ≠ w553964 ((C.S z').w579066 (b 1)) ∧ ∃ d d'', C.Edge ⟨z, d⟩ ⟨z', d''⟩) y z →
    ∀ d, w680947 D ((C.S z).w d) ((C.S z).δ d) b = w580876 D (C.S x).w579066 (C.S x).δ0 u := by
  have hT := w700041 hs hu hB C hN w512847 w299347 w478534 x hx
  have h2 := w937285 (K := K) (F := F)
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have w646646 : w580876 D (C.S x).w579066 (C.S x).δ0 u ≠ 0 := fun h0 =>
    mul_ne_zero (pow_ne_zero 4 (by simpa using h2)) (pow_ne_zero 2 hΘ)
      (le_antisymm (h0 ▸ hT.1) zero_le')
  have hMod := w919036 (C.S x) u
  refine ⟨w646646, hMod, fun z hz => ?_⟩
  induction hz with
  | refl => exact w329148 hs hu hB C hN w512847 w299347 w929447 w478534 x hx b hb y d' hya hQ
  | tail _ hr ih =>
    obtain ⟨-, hQ', d, d'', he⟩ := hr
    exact w329148 hs hu hB C hN w512847 w299347 w929447 w478534 x hx b hb _ d''
      (w304863 hs C _ _ he b hb w646646 hMod (ih d)) hQ'

end w456398


theorem w591402 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : w559789.w897359 D u) (hu : w985607 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : w257818 D u ⊆ B) (C : w280684 D B fun δ _ => v013067 D δ u) {L Θ : Γ}
    (hN : ∀ x, w582286 u (C.S x) L Θ) (w512847 : ∀ x, w526652 u (C.S x) Θ) (w299347 : w731940) (w929447 : w940889) (w478534 :
        w938812) (x : C.V) (hM : w492574 u (C.S x))
    (hx : ∀ y, w580876 D (C.S y).w579066 (C.S y).δ0 u ≤ w580876 D (C.S x).w579066 (C.S x).δ0 u) (b : Fin 4 → F) (hb : b
        ∈ [u, w023256 u]) (y : C.V) (d' : (C.S y).Dir)
    (w890221 : w910758 (C.S y) (C.q y d') (v013067 D ((C.S y).δ d') u) d')
    (hya : w680947 D ((C.S y).w d') ((C.S y).δ d') b = w580876 D (C.S x).w579066 (C.S x).δ0 u)
    (w088828 : w875373 ((C.S y).w d' (w859662 ((C.S y).w d') b 0 / w859662 ((C.S y).w d') b 1)) ≠ 0) :
    (C.S y).w d' (w859662 ((C.S y).w d') b 0 / w859662 ((C.S y).w d') b 1 * w721339 D ((C.S y).δ d') (w859662 ((C.S
        y).w d') b) ^ 8) < 1 := by
  have w055743 : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact hs.ne
    · rw [List.mem_singleton.1 h]
      intro i; fin_cases i <;> simp [w023256, hs.ne]
  have w718680 : ∀ (w : Valuation F Γ) i, w859662 w b i ≠ 0 := fun w i => by
    obtain ⟨j, hj⟩ := (w456398.w803338 w b i).1
    rw [hj]; exact w055743 j
  have w459039 : ∀ z (d : (C.S z).Dir), w553964 ((C.S z).w d (w859662 ((C.S z).w d) b 0 / w859662 ((C.S z).w d) b 1))
      =
      -|w553964 ((C.S z).w579066 (b 0)) - w553964 ((C.S z).w579066 (b 1))| := fun z d => by
    rw [(w456398.w316291 _ b (w055743 0) (w055743 1)).2, (C.S z).size, (C.S z).size]
  have w242314 : ∀ z (d : (C.S z).Dir), w875373 ((C.S z).w d (w859662 ((C.S z).w d) b 0 / w859662 ((C.S z).w d) b
      1)) ≠ 0 →
      (C.S z).w d (w859662 ((C.S z).w d) b 0 / w859662 ((C.S z).w d) b 1) < 1 := fun z d h =>
    lt_of_le_of_ne (w456398.w316291 _ b (w055743 0) (w055743 1)).1 fun e => h (by rw [e,
        w291038])
  by_cases w611094 : w553964 ((C.S y).w579066 (b 0)) = w553964 ((C.S y).w579066 (b 1))
  · refine (w456398.w898604 hs (C.S y) (hN y) d' b hb (w242314 y d' w088828) ?_).2
    rw [w459039, w611094, sub_self, abs_zero, neg_zero]
  obtain ⟨w597482, w691647, w660042⟩ := w456398.w076368 hs hu hB C hN w512847 w299347 w929447 w478534 x
      hx b hb y d' hya w611094
  set R : C.V → C.V → Prop := fun z z' => w553964 ((C.S z).w579066 (b 0)) ≠ w553964 ((C.S z).w579066 (b 1)) ∧
    w553964 ((C.S z').w579066 (b 0)) ≠ w553964 ((C.S z').w579066 (b 1)) ∧ ∃ d d'', C.Edge ⟨z, d⟩ ⟨z', d''⟩ with hR
  set P : Set C.V := {z | Relation.ReflTransGen R y z} with hP
  have hPQ : ∀ z ∈ P, w553964 ((C.S z).w579066 (b 0)) ≠ w553964 ((C.S z).w579066 (b 1)) := fun z hz => by
    induction hz with
    | refl => exact w611094
    | tail _ h _ => exact h.2.1
  have hxP : x ∉ P := fun h => (w456398.w922020 hs (C.S x) (hN x) b hb (hPQ x
      h)).1 hM
  let w002448 : (Σ z, (C.S z).Dir) → Γ := fun e => (C.S e.1).w e.2
    (w859662 ((C.S e.1).w e.2) b 0 / w859662 ((C.S e.1).w e.2) b 1 * w563421 D (w859662 ((C.S e.1).w e.2) b) ^ 8)
  let w884106 : (Σ z, (C.S z).Dir) → Γ := fun e => (C.S e.1).w e.2
    (w859662 ((C.S e.1).w e.2) b 0 / w859662 ((C.S e.1).w e.2) b 1 *
      w721339 D ((C.S e.1).δ e.2) (w859662 ((C.S e.1).w e.2) b) ^ 8)
  have w791868 : ∀ e e', C.Edge e e' → e.1 ∈ P → w002448 e ≠ 0 → w002448 e' ≠ 0 ∧ w875373 (w002448 e') = -w875373 (w002448 e)
      ∧
      ∃ l : ℝ, 0 < l ∧ w553964 (w002448 e') = w553964 (w002448 e) - l * w875373 (w002448 e) := fun e e' he _ w713276 => by
    obtain ⟨w066416, -, l, hl, hg⟩ := w456398.w458216 hs C e e' he b hb
    have := hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [w002448] at w713276 ⊢
    rw [w066416]
    exact ⟨by simpa using w713276, this.1, l, hl, this.2⟩
  have w652714 : ∀ e e', C.Edge e e' → e.1 ∈ P → w884106 e ≠ 0 → w884106 e' ≠ 0 ∧ w875373 (w884106 e') = -w875373 (w884106 e)
      ∧
      ∃ l : ℝ, 0 < l ∧ w553964 (w884106 e') = w553964 (w884106 e) - l * w875373 (w884106 e) := fun e e' he _ w713276 => by
    obtain ⟨w066416, hδ, l, hl, hg⟩ := w456398.w458216 hs C e e' he b hb
    have := hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only [w884106] at w713276 ⊢
    rw [w066416, hδ]
    exact ⟨by simpa using w713276, this.1, l, hl, this.2⟩
  have h3 : ∀ z ∈ P, ∀ d, (¬ ∃ e', C.Edge ⟨z, d⟩ e') → 0 ≤ w875373 (w002448 ⟨z, d⟩) ∧ 0 ≤ w875373 (w884106 ⟨z, d⟩)
      :=
      fun z hz d hno => by
    rcases C.kinds z d with h | h | h
    · exact absurd h hno
    · exact w456398.w908609 hs hB (C.S z) (C.q z d) d h b hb
    · exact w456398.w126825 hs hu (C.S z) (hN z) w478534 d (C.q z d) h b hb
        (by rw [w660042 z hz d]; exact w597482) (by rw [w660042 z hz d]; exact w691647)
  have h4 : ∀ e e', C.Edge e e' → e.1 ∈ P → e'.1 ∉ P → w002448 e' < 1 ∧ w884106 e' < 1 := fun e e' he hP1
      hP2 => by
    have hQ' : w553964 ((C.S e'.1).w579066 (b 0)) = w553964 ((C.S e'.1).w579066 (b 1)) := by
      by_contra w713276
      exact hP2 (Relation.ReflTransGen.tail hP1 ⟨hPQ _ hP1, w713276, e.2, e'.2, he⟩)
    obtain ⟨w066416, -, l, hl, hg⟩ := w456398.w458216 hs C e e' he b hb
    obtain ⟨ho, hlg⟩ := hg _ (List.mem_cons_self ..)
    have h0 : w553964 ((C.S e'.1).w e'.2 (w859662 ((C.S e'.1).w e'.2) b 0 / w859662 ((C.S e'.1).w e'.2) b 1)) = 0
        := by
      rw [w459039, hQ', sub_self, abs_zero, neg_zero]
    have hneg : w553964 ((C.S e.1).w e.2 (w859662 ((C.S e.1).w e.2) b 0 / w859662 ((C.S e.1).w e.2) b 1)) < 0 :=
        by
      rw [w459039]; exact neg_neg_iff_pos.2 (abs_pos.2 (sub_ne_zero.2 (hPQ _ hP1)))
    have w278936 : w875373 ((C.S e'.1).w e'.2 (w859662 ((C.S e'.1).w e'.2) b 0 / w859662 ((C.S e'.1).w e'.2) b 1)) ≠
        0 := by
      rw [w066416, ho]
      intro h
      rw [neg_eq_zero] at h
      have w918091 := h0
      rw [w066416, hlg, h] at w918091
      simp only [Int.cast_zero, mul_zero, sub_zero] at w918091
      linarith
    exact w456398.w898604 hs (C.S e'.1) (hN e'.1) e'.2 b hb (w242314 _ _ w278936) h0
  have hT : ∀ e : Σ z, (C.S z).Dir, e.1 ∈ P → w002448 e ≠ 0 → w553964 (w002448 e) < 0 := by
    refine w456398.w041613 C P w002448 (fun z hz d w713276 _ => ?_) w791868 (fun z hz d hno
        => (h3 z hz d hno).1)
      (fun e e' he h1 h2 => (h4 e e' he h1 h2).1) ⟨x, hxP⟩
    have hc := (w456398.w922020 hs (C.S z) (hN z) b hb (hPQ z hz)).2
    have w573381 : ∀ d', w002448 ⟨z, d'⟩ = (C.S z).w d' (w859662 (C.S z).w579066 b 0 / w859662 (C.S z).w579066 b 1 *
        w563421 D (w859662 (C.S z).w579066 b) ^ 8) := fun d' => by simp only [w002448]; rw [hc d']
    simp only [w573381] at w713276 ⊢
    exact ⟨fun d' => ⟨by simpa using w713276, by rw [(C.S z).size, (C.S z).size]⟩,
      fun h => w456398.w496374 (C.S z) _ h⟩
  have w513829 : ∀ e : Σ z, (C.S z).Dir, e.1 ∈ P → w884106 e ≠ 0 → w553964 (w884106 e) < 0 := by
    refine w456398.w041613 C P w884106 (fun z hz d w713276 hlg => ?_) w652714 (fun z hz d
        hno => (h3 z hz d hno).2)
      (fun e e' he h1 h2 => (h4 e e' he h1 h2).2) ⟨x, hxP⟩
    have hc := (w456398.w922020 hs (C.S z) (hN z) b hb (hPQ z hz)).2
    set b' := w859662 (C.S z).w579066 b with hb'
    have w573381 : ∀ d', w884106 ⟨z, d'⟩ = (C.S z).w d' (b' 0 / b' 1 * w721339 D ((C.S z).δ d') b' ^ 8) := fun d'
        => by
      simp only [w884106]; rw [hc d']
    have hA : (C.S z).w579066 (b' 0 / b' 1) < 1 := by
      refine w456398.w947115 ?_
      rw [(w456398.w316291 _ b (w055743 0) (w055743 1)).2]
      exact neg_neg_iff_pos.2 (abs_pos.2 (sub_ne_zero.2 (hPQ _ hz)))
    have ht : (C.S z).w579066 (b' 0 / b' 1 * w563421 D b' ^ 8) < 1 := by
      by_cases h0 : b' 0 / b' 1 * w563421 D b' ^ 8 = 0
      · rw [h0, map_zero]; exact zero_lt_one
      have w674706 : w002448 ⟨z, d⟩ = (C.S z).w d (b' 0 / b' 1 * w563421 D b' ^ 8) := by simp only [w002448]; rw
          [hc d]
      have := hT ⟨z, d⟩ hz (by rw [w674706]; simpa using h0)
      rw [w674706, (C.S z).size] at this
      exact w456398.w947115 this
    rw [w573381] at w713276 hlg
    have hj : 1 ≤ (C.S z).w579066 (b' 0 / b' 1 * w721339 D ((C.S z).δ d) b' ^ 8) :=
      w456398.w555395 (by simpa using w713276) (by rw [← (C.S z).size d]; exact
          hlg) ((C.S z).w342915 _)
    have hu' : ∀ i, b' i ≠ 0 := w718680 _
    have key := w456398.w820001 (C.S z) b' hu' hA ht d hj
    simp only [w573381, key]
    exact ⟨fun d' => ⟨by simpa using w713276, by rw [(C.S z).size, (C.S z).size]⟩,
      fun h => w456398.w496374 (C.S z) _ h⟩
  have w883883 : y ∈ P := Relation.ReflTransGen.refl
  show w884106 ⟨y, d'⟩ < 1
  by_cases h0 : w884106 ⟨y, d'⟩ = 0
  · rw [h0]; exact zero_lt_one
  · exact w456398.w947115 (w513829 ⟨y, d'⟩ w883883 h0)

theorem w428486 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a / b) = w553964 a - w553964 b := by
  have := w309752 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at this
  linarith

theorem w547587 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (a / b) = w875373 a - w875373 b := by
  have := w295601 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at this
  omega

theorem w780984 {a0 a1 a3 T J t Θ Y Z : Γ} (h0 : a0 ≠ 0) (h1 : a1 ≠ 0) (h3 : a3 ≠ 0)
    (hT : T ≠ 0) (w513829 : J ≠ 0) (ht : t ≠ 0) (hΘ : Θ ≠ 0) (w639853 : w875373 t = 0) (w592806 : w875373 Θ = 0)
    (hY : Y = a0 * a1 * (T * J / t ^ 2) ^ 4 / a3 ^ 2)
    (w512847 : Z = a0 * a1 * (T ^ 2 / t ^ 3) ^ 4 / a3 ^ 2)
    (hq : a1 / a3 = Θ) (hj : a0 / a1 * J ^ 8 < 1) (w776354 : Z ≤ (t ^ 3) ^ 4 * Θ ^ 2)
    (w125360 : t ^ 4 * Θ ^ 2 ≤ Y) (w120939 : w875373 Y = 0) : False := by
  have nz : ∀ {x : Γ}, x ≠ 0 → ∀ n : ℕ, x ^ n ≠ 0 := fun h n => pow_ne_zero n h
  have w108215 : w553964 Y = w553964 a0 + w553964 a1 + 4 * (w553964 T + w553964 J - 2 * w553964 t) - 2 * w553964 a3 := by
    rw [hY]
    simp (disch := simp [h0, h1, h3, hT, w513829, ht]) only [w428486, w309752, w814998]
    push_cast; ring
  have w937838 : w875373 Y = w875373 a0 + w875373 a1 + 4 * (w875373 T + w875373 J - 2 * w875373 t) - 2 * w875373 a3 := by
    rw [hY]
    simp (disch := simp [h0, h1, h3, hT, w513829, ht]) only [w547587, w295601, w650837]
    push_cast; ring
  have w672429 : w553964 Z = w553964 a0 + w553964 a1 + 4 * (2 * w553964 T - 3 * w553964 t) - 2 * w553964 a3 := by
    rw [w512847]
    simp (disch := simp [h0, h1, h3, hT, w513829, ht]) only [w428486, w309752, w814998]
    push_cast; ring
  have w567568 : w875373 Z = w875373 a0 + w875373 a1 + 4 * (2 * w875373 T - 3 * w875373 t) - 2 * w875373 a3 := by
    rw [w512847]
    simp (disch := simp [h0, h1, h3, hT, w513829, ht]) only [w547587, w295601, w650837]
    push_cast; ring
  have hlq : w553964 Θ = w553964 a1 - w553964 a3 := by rw [← hq, w428486 h1 h3]
  have w024174 : w875373 Θ = w875373 a1 - w875373 a3 := by rw [← hq, w547587 h1 h3]
  have w671926 : a0 / a1 * J ^ 8 ≠ 0 := mul_ne_zero (div_ne_zero h0 h1) (nz w513829 _)
  have w403622 : w553964 (a0 / a1 * J ^ 8) = w553964 a0 - w553964 a1 + 8 * w553964 J := by
    simp (disch := simp [h0, h1, h3, hT, w513829, ht]) only [w428486, w309752, w814998]
    push_cast; ring
  have w122650 : w875373 (a0 / a1 * J ^ 8) = w875373 a0 - w875373 a1 + 8 * w875373 J := by
    simp (disch := simp [h0, h1, h3, hT, w513829, ht]) only [w547587, w295601, w650837]
    push_cast; ring
  have w819175 : (t ^ 3) ^ 4 * Θ ^ 2 ≠ 0 := mul_ne_zero (nz (nz ht _) _) (nz hΘ _)
  have hB0 : t ^ 4 * Θ ^ 2 ≠ 0 := mul_ne_zero (nz ht _) (nz hΘ _)
  have w597482 : Y ≠ 0 := by
    rw [hY]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 h1)
      (nz (div_ne_zero (mul_ne_zero hT w513829) (nz ht _)) _)) (nz h3 _)
  have w019127 : Z ≠ 0 := by
    rw [w512847]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 h1)
      (nz (div_ne_zero (nz hT _) (nz ht _)) _)) (nz h3 _)
  have w448414 : w553964 ((t ^ 3) ^ 4 * Θ ^ 2) = 12 * w553964 t + 2 * w553964 Θ := by
    simp (disch := simp [ht, hΘ]) only [w309752, w814998]
    push_cast; ring
  have w189081 : w875373 ((t ^ 3) ^ 4 * Θ ^ 2) = 12 * w875373 t + 2 * w875373 Θ := by
    simp (disch := simp [ht, hΘ]) only [w295601, w650837]
    push_cast; ring
  have w894817 : w553964 (t ^ 4 * Θ ^ 2) = 4 * w553964 t + 2 * w553964 Θ := by
    simp (disch := simp [ht, hΘ]) only [w309752, w814998]
    push_cast; ring
  have e1 := (w159508 w019127 w819175).1 w776354
  have e2 := (w159508 hB0 w597482).1 w125360
  have w694113 := (w589295 w671926 one_ne_zero).1 hj
  rw [w094607, w291038] at w694113
  rcases e1 with e1 | ⟨e1, f1⟩ <;> rcases e2 with e2 | ⟨e2, -⟩ <;> rcases w694113 with w694113 | ⟨w694113, w207706⟩ <;>
    linarith

theorem w529519 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w859662 w (w023256 u) = w023256 (w859662 w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [w859662, w023256, h1, h2, Equiv.swap_apply_def]

theorem w809465 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) :
    (∃ j, w859662 w b i = b j) ∧ ∃ j, w859662 w b j = b i := by
  simp only [w859662, Function.comp_apply]
  set σ1 : Perm (Fin 4) := if w (b 1) < w (b 0) then swap 0 1 else 1
  set σ2 : Perm (Fin 4) := if w (b 3) < w (b 2) then swap 2 3 else 1
  exact ⟨⟨_, rfl⟩, σ2.symm (σ1.symm i), by simp⟩

theorem w733170 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (w859662 w b 0) ≤ w (w859662 w b 1) ∧ w (w859662 w b 2) ≤ w (w859662 w b 3) ∧
      w859662 w b 0 + w859662 w b 1 = b 0 + b 1 := by
  simp only [w859662, Function.comp_apply]
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h2 : w (b 3) < w (b 2) <;>
    simp [h1, h2, Equiv.swap_apply_def, le_of_lt, not_lt.1, add_comm]

theorem w522572 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : w559789.w897359 D u) (hu : w985607 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {L Θ : Γ} (S : v895175 2 K F D) (hN : w582286 u S L Θ) (w478534 : w938812)
    (b : Fin 4 → F) (hb : b ∈ [u, w023256 u]) (d : S.Dir) (q : F → F) (w890221 : w910758 S q (v013067 D (S.δ
        d) u) d)
    (w459613 : w026054 u S Θ d)
    (w125360 : S.w d 2 ^ 4 * Θ ^ 2 ≤ w680947 D (S.w d) (S.δ d) b) (w389500 : w875373 (w680947 D (S.w d) (S.δ d) b) = 0)
    (w088828 : w875373 (S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1)) ≠ 0)
    (hj : S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1 * w721339 D (S.δ d) (w859662 (S.w d) b) ^ 8) < 1) : False
        := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN' := hN
  obtain ⟨-, -, w423507, w512097, -, -, w313416⟩ := hN'
  obtain ⟨-, w783437, hH, w837062⟩ := w313416 d
  have hE := (w478534 K F D u hs S L Θ hN hu d q w890221)
  have w820765 : S.w579066 8 = S.w d 8 := by
    have w533896 : (8 : F) ≠ 0 := by norm_num
    refine w089301 (by simp [w533896]) (by simp [w533896]) (S.size d 8).symm ?_
    have := S.const d 8
    rw [map_ofNat] at this
    rw [S.w342915, this]
  have w770422 : w875373 (S.w d 2) = 0 := by
    have := S.const d 2
    rwa [map_ofNat] at this
  set w := S.w d with hw
  set δ := S.δ d with hδ
  set c := w859662 w b with hc
  have hmem : c ∈ [w859662 w u, w023256 (w859662 w u)] := by
    rcases List.mem_pair.1 hb with h | h
    · rw [hc, h]; exact List.mem_cons_self
    · rw [hc, h, w529519]; simp
  have w177808 : w960669 D w δ c Θ := by
    rcases List.mem_pair.1 hmem with h | h <;> rw [h] <;> assumption
  have w908352 : ∀ i, ∃ k, c i = u k := fun i => by
    obtain ⟨j, hj⟩ := (w809465 w b i).1
    rw [show c i = b j from hj]
    rcases List.mem_pair.1 hb with h | h <;> rw [h]
    · exact ⟨j, rfl⟩
    · fin_cases j
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have w934628 : ∀ k, ∃ i, c i = u k := fun k => by
    rcases List.mem_pair.1 hb with h | h
    · obtain ⟨i, hi⟩ := (w809465 w b k).2
      exact ⟨i, (show c i = _ from hi).trans (by rw [h])⟩
    · obtain ⟨i, hi⟩ := (w809465 w b (![2, 3, 0, 1] k)).2
      exact ⟨i, (show c i = _ from hi).trans (by rw [h]; fin_cases k <;> rfl)⟩
  have w713276 : ∀ i, w (c i) ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := w908352 i
    rw [hk, Valuation.ne_zero_iff]
    exact hs.ne k
  obtain ⟨w254759, h23, hsum⟩ := w733170 w b
  have hlt : w (c 0) < w (c 1) := by
    refine lt_of_le_of_ne w254759 fun h => w088828 ?_
    rw [map_div₀, h, div_self (w713276 1), w291038]
  have w081924 : w (c 0 + c 1) = w (c 1) := Valuation.map_add_eq_of_lt_right _ hlt
  have hsum' : w (c 0 + c 1) = w (u 0 + u 1) := by
    rw [hc, hsum]
    rcases List.mem_pair.1 hb with h | h <;> rw [h]
    · have e := hs.eq
      rw [Fin.sum_univ_four] at e
      have e' : w023256 u 0 + w023256 u 1 = -(u 0 + u 1) := by
        simp only [w023256, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination e
      rw [e', Valuation.map_neg]
  have h13 : w (c 1) ≤ w (c 3) := by
    by_contra h
    rw [not_le] at h
    have hmax : n746359 w u ≤ w (c 1) := Finset.sup_le fun k _ => by
      obtain ⟨i, hi⟩ := w934628 k
      rw [← hi]
      fin_cases i
      exacts [w254759, le_rfl, h23.trans h.le, h.le]
    rw [← hsum', w081924] at w783437
    exact absurd (w783437.trans_le hmax) (lt_irrefl _)
  have h3 : w (c 3) = n746359 w c :=
    le_antisymm (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3))
      (Finset.sup_le fun i _ => by fin_cases i; exacts [w254759.trans h13, h13, h23, le_rfl])
  have hq : w (c 1 / c 3) = Θ := by
    have := (w177808 h3).2.2.2.2
    rwa [if_neg (by rw [w081924]; exact lt_irrefl _)] at this
  have h2 : w 2 ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact two_ne_zero
  have w597482 : w822701 D w δ c ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ w423507))) w125360).ne'
  obtain ⟨-, -, -, w376869⟩ := hE c hmem
  obtain ⟨w192210, w107729⟩ := w376869 w088828 w597482 w389500
  have w675658 := w459613 c hmem w192210
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have w293532 : w 8 = w 2 ^ 3 := by rw [← map_pow]; norm_num
  have hT : w (w563421 D c) ≠ 0 := fun h => w597482 (by rw [w107729]; simp [h])
  have w513829 : w (w721339 D δ c) ≠ 0 := fun h => w597482 (by rw [w107729]; simp [h])
  refine w780984 (Y := w822701 D w δ c) (Z := w (c 0 * c 1 * (w563421 D c ^ 2 / 8) ^ 4 / c 3 ^ 2))
      (w713276 0) (w713276 1) (w713276 3) hT w513829 h2 w423507
    w770422 w512097 ?_ ?_
    (by rw [← map_div₀]; exact hq) ?_ ?_ w125360 w389500
  · rw [w107729]; simp only [map_mul, map_div₀, map_pow, h4]
  · simp only [map_mul, map_div₀, map_pow, w293532]
  · simpa only [map_mul, map_div₀, map_pow] using hj
  · rwa [w820765, w293532] at w675658


end w880159

theorem w868370 : w892027 := by
  intro w299347 w929447 w245214 w478534 K F _ _ _ _ _ D u hs hu B hB C L Θ w264725
  have hN : ∀ x, w582286 u (C.S x) L Θ := fun x => (w264725 x).1
  have w512847 : ∀ x, w526652 u (C.S x) Θ := fun x => (w264725 x).2.1
  obtain ⟨x, hM, hx⟩ := w880159.w802862 hs hu hB C hN w512847 w299347 w929447 w478534
  have hT := w880159.w700041 hs hu hB C hN w512847 w299347 w478534 x hx
  obtain ⟨b, hb, d, hlt, hya⟩ := w245214 K F D u hs (C.S x) L Θ (hN x) (w512847 x) hT hM
  obtain ⟨y, d', w890221, w425667, w266925, w125360, w389500, w088828⟩ :=
    w880159.w449423 hs hu hB C hN w512847 w299347 w929447 w478534 x hM hx b hb d hlt hya
  exact w880159.w522572 hs hu (C.S y) (hN y) w478534 b hb d' (C.q y d') w890221
    (((w264725 y).2.2 d').resolve_left w425667) w125360 w389500 w088828
    (w880159.w591402 hs hu hB C hN w512847 w299347 w929447 w478534 x hM hx b hb y d' w890221 w266925 w088828)

end w439130.w165290
