import P.M31026
import P.M20330

namespace w439130.w559789
open w439130.w469703 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {w : Valuation F Γ} {δ q : F → F}
  {u : Fin 4 → F}

theorem w470706 (hu : ∀ i, u i ≠ 0) (σ : Equiv.Perm (Fin 4)) (h : o153732 D w (u ∘ σ) < f670928 D w u) : w381277 D w u := by
  rw [o153732, w216426, w216426, max_lt_iff] at h
  have p : ∀ a b, (a = σ 0 ∧ b = σ 1 ∨ a = σ 1 ∧ b = σ 0) ∨ a = σ 2 ∧ b = σ 3 ∨ a = σ 3 ∧ b = σ 2 →
      pp D w u a b < f670928 D w u := by
    rintro a b ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [h.1, (w593808 w hu _ _).trans_lt h.1, h.2, (w593808 w hu _ _).trans_lt h.2]
  obtain ⟨i, c⟩ := (by decide : ∀ σ : Equiv.Perm (Fin 4), ∃ i : Fin 3, ∀ a b,
    a = Equiv.swap 1 i.succ 0 ∧ b = Equiv.swap 1 i.succ 1 ∨ a = Equiv.swap 1 i.succ 2 ∧ b = Equiv.swap 1 i.succ 3 →
      (a = σ 0 ∧ b = σ 1 ∨ a = σ 1 ∧ b = σ 0) ∨ a = σ 2 ∧ b = σ 3 ∨ a = σ 3 ∧ b = σ 2) σ
  exact ⟨i, by
    rw [w694462, o153732, w216426, w216426]; exact max_lt (p _ _ (c _ _ (.inl ⟨rfl, rfl⟩))) (p _ _ (c _ _ (.inr ⟨rfl, rfl⟩)))⟩

theorem w202677 (s : w897359 D u) (w702372 : w (u 0) < n746359 w u) (l1 : w (u 1) < n746359 w u) : o153732 D w u < f670928 D w u := by
  obtain ⟨-, -, w780697, w991243⟩ := (w959239 s (w.map_add_lt w702372 l1)).resolve_left fun c => w702372.ne c.1
  have v2 := s.ne 2; have v3 := s.ne 3
  obtain ⟨w802905, w538570⟩ := s.w934873
  obtain ⟨i, j, n, -, e, n0⟩ := w664948 s w
  have key : ∀ (c x y f : F) k, w x ≤ w y → c * y ^ 7 = f * v602622 D u k 3 3 → w f < 1 → w (c * x ^ 7) < f670928 D w u :=
    fun c x y f k h1 h2 h3 => calc
      _ ≤ w (c * y ^ 7) := by simp only [map_mul, map_pow]; gcongr
      _ ≤ w f * f670928 D w u := by rw [h2, map_mul, ← w535065 w991243]; exact mul_le_mul_right (w848307 _ _ _ _) _
      _ < _ := mul_lt_of_lt_one_left (zero_lt_iff.2 (by rw [e]; simpa using n0)) h3
  have w942729 : ∀ {a b : F}, w a < n746359 w u → w b = n746359 w u → w (a / b) < 1 := fun h c => by
    rwa [map_div₀, c, div_lt_one₀ (zero_le'.trans_lt h)]
  have w215507 : ∀ {a : F}, w a < n746359 w u → w ((a / u 2) ^ 6) < 1 := fun h => by
    rw [map_pow]; exact pow_lt_one₀ zero_le' (w942729 h w780697) (by norm_num)
  rw [o153732, w535065 w991243, w535065 w991243, v602622, v602622, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, w802905,
    show v407895 D (u 2 / u 3) = -(u 0 * v407895 D (u 0 / u 3) / u 2 + u 1 * v407895 D (u 1 / u 3) / u 2) by
      rw [← add_div, ← neg_div, eq_div_iff v2]; linear_combination w538570]
  refine max_lt ((le_max_iff.1 (w.map_sub _ _)).elim (fun h => key _ _ _ _ 0 h ?_ (w942729 l1 w991243))
    fun h => key _ _ _ _ 1 h ?_ (w942729 w702372 w991243)) ((le_max_iff.1 ((w.map_neg _).trans_le (w.map_add _ _))).elim
      (fun h => key _ _ _ _ 0 h ?_ (w215507 w702372)) fun h => key _ _ _ _ 1 h ?_ (w215507 l1)) <;>
    unfold v602622 <;> generalize v407895 D _ = x <;> field_simp

theorem w651260 (ap : v090508 2 w δ) (w570428 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {L : Γ}
    (h2 : w (v407895 D g) ≤ L) (h3 : w (v407895 D h) ≤ L) : w (w403562 D δ (-g) (-h) - w403562 D δ g h) ≤ L := by
  have d0 : δ 0 = 0 := by simpa using ap.add 0 0
  have r : ∀ g, g ≠ 0 → w ((δ g + δ (-g)) / (2 * g)) ≤ 1 := fun g hg => by
    have := ap.add g (-g)
    rw [add_neg_cancel, d0, zero_sub, ← neg_add', w.map_neg, w.map_neg, max_self] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [w570428, hg])), map_mul]; simpa using this
  rw [show w403562 D δ (-g) (-h) - w403562 D δ g h = (δ h + δ (-h)) / (2 * h) * v407895 D g - (δ g + δ (-g)) / (2 * g) * v407895 D h by
    simp only [w403562, symbol, v407895, map_neg]; field_simp; ring]
  refine w.map_sub_le ?_ ?_ <;> rw [map_mul]
  exacts [(mul_le_of_le_one_left' (r h hh)).trans h2, (mul_le_of_le_one_left' (r g hg)).trans h3]

theorem w279187 (fr : w702175 w δ q) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {L : Γ} (h2 : w (v407895 D g) ≤ L)
    (h3 : w (v407895 D h) ≤ L) (lt : L < w (w403562 D δ g h)) : w (v489398 D δ q g h) = w (w403562 D δ g h) ^ 2 := by
  have b : ∀ a x, a ≠ 0 → w x ≤ L → w (q a / a ^ 2 * x ^ 2) ≤ L ^ 2 := fun a x ha hx => by
    rw [map_mul, map_pow w x]
    refine (mul_le_of_le_one_left' ?_).trans (pow_le_pow_left₀ zero_le' hx 2)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [ha])), map_pow]; exact fr.bound a
  rw [← map_pow, v489398, add_assoc, add_assoc]
  refine w.map_add_eq_of_lt_left (lt_of_le_of_lt (w.map_add_le (b _ _ hg h3) (w.map_add_le (b _ _ hh h2) ?_)) ?_)
  · rw [map_mul, sq]; exact mul_le_mul' h2 h3
  · rw [map_pow]; exact pow_lt_pow_left₀ lt zero_le' two_ne_zero

theorem peel {a b : F} {Y : Γ} (h : w a ≤ Y) (h' : w (a - b) ≤ Y) : w b ≤ Y := by
  simpa using w.map_sub_le h h'

theorem w859669 [CharZero K] (s : w897359 D u) (h2 : w 2 < 1) (ap : v090508 2 w δ)
    (fr : w702175 w δ q) (nz : ¬ w381277 D w u) (un : ∀ i, w (u i) = n746359 w u)
    (low : ∀ (σ : Equiv.Perm (Fin 4)) E, w293445 D w δ q (u ∘ σ) E → v885041 w (u ∘ σ) E ≤ w 2 ^ 49 * w492462 D w δ u) :
    ∃ t : F, t ≠ 0 ∧ w t ^ 98 = w492462 D w δ u ∧ (∀ i j, w (v407895 D (u i / u j)) ≤ w t) ∧ ∀ σ : Equiv.Perm (Fin 4),
      (w (v407895 D (u (σ 0) / u (σ 1))) = w t ∨ w (v407895 D (u (σ 2) / u (σ 3))) = w t) ∧
      w (v674267 D δ q (u ∘ σ)) ≤ w 2 * w t ^ 2 ∧ size D w δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)) ≤ w t ∧
      size D w δ (-u (σ 1) / u (σ 3)) (-u (σ 2) / u (σ 3)) ≤ w t := by
  have w570428 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have w314287 : n746359 w u ≠ 0 := un 0 ▸ (w.ne_zero_iff.2 (s.ne 0))
  have w575353 := fun i j => div_ne_zero (s.ne i) (s.ne j)
  have P : w (∏ i, u i) = n746359 w u ^ 4 := by simp [un]
  have p : ∀ i j, pp D w u i j = w (v407895 D (u i / u j)) ^ 7 := fun i j => by
    rw [pp, map_mul, map_mul, un, un, map_pow, ← sq, mul_div_cancel_left₀ _ (pow_ne_zero _ w314287)]
  obtain ⟨a, b, n, hn, e, n0⟩ := w664948 s w
  rw [← w535065 hn, p] at e
  have t0 : v407895 D (u a / u b) ≠ 0 := fun z => n0 (by simp [v602622, z])
  generalize v407895 D (u a / u b) = t at e t0
  have w763331 : 0 < w t := zero_lt_iff.2 (by simpa)
  have le : ∀ i j, w (v407895 D (u i / u j)) ≤ w t := fun i j =>
    le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le' (by rw [← p, ← e]; exact w848307 _ _ _ _)
  have le' : ∀ i j, w (v407895 D (-(u i / u j))) ≤ w t := fun i j => by simpa [v407895, neg_div_neg_eq] using le i j
  have H : ∀ σ : Equiv.Perm (Fin 4), w (v674267 D δ q (u ∘ σ)) ^ 49 ≤ w 2 ^ 49 * w492462 D w δ u := fun σ => by
    have := low σ _ (.inr ⟨fun i c => nz (w470706 s.ne (σ * Equiv.swap 1 i.succ)
      (c.1.trans_eq (w627610 w u (σ * Equiv.swap 1 i.succ)))), .inl ⟨(un _).trans (w877134 w u σ).symm, rfl⟩⟩)
    rw [w971804, map_div₀, map_div₀, map_pow, P, Function.comp_apply, un] at this
    convert this using 1
    field_simp
  have J : ∀ σ : Equiv.Perm (Fin 4), w t < w (w403562 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) →
      w (v674267 D δ q (u ∘ σ)) = w (w403562 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) ^ 2 := fun σ c => by
    have k := w.map_eq_of_sub_lt ((w651260 ap w570428 (w575353 _ _) (w575353 _ _) (le _ _) (le _ _)).trans_lt c)
    rw [← k, ← w279187 fr (neg_ne_zero.2 (w575353 _ _)) (neg_ne_zero.2 (w575353 _ _)) (le' _ _) (le' _ _) (c.trans_eq k.symm)]
    simp only [v674267, neg_div, Function.comp_apply]
  have X : w t ^ 98 = w492462 D w δ u := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)
    have h := H (Equiv.swap 0 k)
    have j := J (Equiv.swap 0 k)
    rw [w492462, dif_neg nz, hk, e, w648164, w877134, show ∏ i, (u ∘ Equiv.swap 0 k) i = ∏ i, u i from Equiv.prod_comp _ u,
      map_mul, P, mul_div_cancel_left₀ _ (pow_ne_zero _ w314287), map_pow] at h ⊢
    simp only [Function.comp_apply] at h ⊢
    generalize w (w403562 D δ _ _) = y at h j ⊢
    rcases le_or_gt y (w t) with c | c
    · rw [max_eq_left (pow_le_pow_left₀ zero_le' c 7), ← pow_mul]
    · rw [j c, max_eq_right (pow_le_pow_left₀ zero_le' c.le 7), ← pow_mul, ← pow_mul] at h
      exact absurd h (not_le.2 (mul_lt_of_lt_one_left (pow_pos (w763331.trans c) _) (pow_lt_one₀ zero_le' h2 (by norm_num))))
  have H2 : ∀ σ : Equiv.Perm (Fin 4), w (v674267 D δ q (u ∘ σ)) ≤ w 2 * w t ^ 2 := fun σ =>
    le_of_pow_le_pow_left₀ (n := 49) (by norm_num) zero_le' (by rw [mul_pow, ← pow_mul, X]; exact H σ)
  have w153466 : ∀ σ : Equiv.Perm (Fin 4), w (w403562 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) ≤ w t := fun σ =>
    not_lt.1 fun c => absurd ((J σ c).ge.trans (H2 σ)) (not_le.2 ((mul_le_of_le_one_left' h2.le).trans_lt
      (pow_lt_pow_left₀ c zero_le' two_ne_zero)))
  refine ⟨t, t0, X, le, fun σ => ⟨?_, H2 σ, max_le (w153466 σ) (max_le (le _ _) (le _ _)), ?_⟩⟩
  · have := not_lt.1 fun c => nz (w470706 s.ne σ c)
    rw [o153732, w216426, w216426, p, p, e, le_max_iff] at this
    exact this.imp (fun c => (le _ _).antisymm (le_of_pow_le_pow_left₀ (by norm_num) zero_le' c))
      fun c => (le _ _).antisymm (le_of_pow_le_pow_left₀ (by norm_num) zero_le' c)
  · have := w.map_add_le (w651260 ap w570428 (w575353 (σ 1) (σ 3)) (w575353 (σ 2) (σ 3)) (le _ _) (le _ _)) (w153466 σ)
    rw [sub_add_cancel] at this
    rw [neg_div, neg_div]
    exact max_le this (max_le (le' _ _) (le' _ _))

theorem w474827 [IsAlgClosed K] [CharZero K] (hK : v870906) (s : w897359 D u) (h2 : w 2 < 1) (ap : v090508 2 w δ)
    (fr : w702175 w δ q) (nz : ¬ w381277 D w u) (un : ∀ i, w (u i) = n746359 w u)
    (low : ∀ (σ : Equiv.Perm (Fin 4)) E, w293445 D w δ q (u ∘ σ) E → v885041 w (u ∘ σ) E ≤ w 2 ^ 49 * w492462 D w δ u) :
    ∃ t : F, t ≠ 0 ∧ w t ^ 98 = w492462 D w δ u ∧ ∀ σ : Equiv.Perm (Fin 4), w (v407895 D (u (σ 0) / u (σ 1))) = w t ∧
      w (w868153 D (u ∘ σ)) ≤ w 2 * w t ∧ w (v674267 D δ q (u ∘ σ)) ≤ w 2 * w t ^ 2 ∧
      size D w δ (-u (σ 1) / u (σ 3)) (-u (σ 2) / u (σ 3)) ≤ w t := by
  obtain ⟨t, t0, X, le, h⟩ := w859669 s h2 ap fr nz un low
  have w314287 : n746359 w u ≠ 0 := un 0 ▸ (w.ne_zero_iff.2 (s.ne 0))
  have w763331 : 0 < w t := zero_lt_iff.2 (by simpa)
  have m : ∀ i (τ : Equiv.Perm (Fin 4)), w (u i ^ 2 * v674267 D δ q (u ∘ τ)) ≤ w 2 * (n746359 w u * w t) ^ 2 := fun i τ => by
    rw [map_mul, map_pow, un, mul_pow, mul_left_comm]; exact mul_le_mul_right (h τ).2.1 _
  have G : ∀ σ : Equiv.Perm (Fin 4), w (v407895 D (u (σ 2) / u (σ 3))) *
      w (v407895 D (u (σ 0) / u (σ 1)) + v407895 D (u (σ 2) / u (σ 3))) ≤ w t * (w 2 * w t) := fun σ => by
    have k := (hK K F D _ (s.v639631 σ) w δ q h2 ap fr ((un _).trans (w877134 w u σ).symm)).2
    obtain ⟨τ, t1, t2, w823203, w748634⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 1 = σ 0 ∧ τ 2 = σ 2 ∧ τ 3 = σ 3 ∧
        (u ∘ σ) ∘ Equiv.swap 0 1 = u ∘ τ := ⟨σ * Equiv.swap 0 1, rfl, rfl, rfl, rfl⟩
    have a := (h τ).2.2.1
    rw [t1, t2, w823203] at a
    rw [w748634, w868153] at k
    simp only [Function.comp_apply, map_mul, un] at k
    have b : max (max (n746359 w u * size D w δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)))
        (n746359 w u * size D w δ (u (σ 0) / u (σ 3)) (u (σ 2) / u (σ 3)))) (n746359 w u * w (v407895 D (u (σ 2) / u (σ 3)))) ≤
        n746359 w u * w t :=
      max_le (max_le (mul_le_mul_right (h σ).2.2.1 _) (mul_le_mul_right a _)) (mul_le_mul_right (le _ _) _)
    have w475049 := peel (w.map_add_le (m (σ 1) σ) (m (σ 0) τ))
      (k.trans (mul_le_mul_right (pow_le_pow_left₀ zero_le' b 2) _))
    rw [map_mul, map_mul, map_mul, un, un, mul_assoc,
      show w 2 * (n746359 w u * w t) ^ 2 = n746359 w u * n746359 w u * (w t * (w 2 * w t)) by rw [sq]; ac_rfl] at w475049
    exact le_of_mul_le_mul_left w475049 (zero_lt_iff.2 (mul_ne_zero w314287 w314287))
  refine ⟨t, t0, X, fun σ => ?_⟩
  have g : w (v407895 D (u (σ 0) / u (σ 1)) + v407895 D (u (σ 2) / u (σ 3))) ≤ w 2 * w t := by
    refine le_of_mul_le_mul_left ?_ w763331
    rcases (h σ).1 with c | c
    · obtain ⟨τ, t0, t1, t2, w823203⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 0 = σ 2 ∧ τ 1 = σ 3 ∧ τ 2 = σ 0 ∧ τ 3 = σ 1 :=
        ⟨σ * (Equiv.swap 0 2 * Equiv.swap 1 3), rfl, rfl, rfl, rfl⟩
      have := G τ
      rwa [t0, t1, t2, w823203, c, add_comm] at this
    · have := G σ
      rwa [c] at this
  refine ⟨(h σ).1.elim id fun c => (w845403 ?_).trans c, g, (h σ).2.1, (h σ).2.2.2⟩
  rw [add_comm, c]; exact g.trans_lt (mul_lt_of_lt_one_left w763331 h2)

theorem w907515 : w165290.w081144 := by
  rintro ⟨hL, -, hO, hP, -, -, -, -, -, hE⟩ hQ K F _ _ _ _ _ D u s f B hB C ⟨x0, h0⟩
  obtain ⟨⟨⟨X, hX⟩, ty⟩, w020806⟩ := hQ K F D u s f B hB C
  have sub : ∀ δ q, w982453 D δ u ⊆ w606219 D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, w198150 (C.S x) t := fun x => have ⟨t, h, _⟩ := C.w928708 x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, w702175 (C.S x).w579066 (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (w957148 _).1 (C.S x).w121116 h.1
  choose q0 hq using hq
  have low := fun x => (w361507 hL hE s _ (bs x) (hq x) (C.frob x) (ty x) (C.v680926 s hB x).some).1
  have dir : ∀ x, ¬ w381277 D (C.S x).w579066 u → ∀ d, ¬ w381277 D ((C.S x).w d) u := fun x h => by
    by_cases o : w831674 (C.S x).w579066 u
    · exact (hP K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1
    · exact ((hO K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1).1
  have out := C.w946033 (fun x => ¬ w381277 D (C.S x).w579066 u) (fun e e' he h ⟨i, hi⟩ => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    exact dir _ h _ ⟨i, (w811939 s.ne (fun g hg => (t g (sub _ _ hg)).2.2) _).2 (w593884 s.ne _ e'.2 _ hi)⟩) h0
  refine ⟨fun x d m i hm hi => ?_, ?_⟩
  · obtain ⟨σ, rfl, rfl⟩ := (by decide : ∀ m i : Fin 4, i ≠ m → ∃ σ : Equiv.Perm (Fin 4), σ 0 = m ∧ σ 1 = i) m i hi
    refine (Finset.le_sup (f := fun i => (C.S x).w d (u i)) (Finset.mem_univ _)).antisymm (not_lt.1 fun c => ?_)
    exact dir x (out x) d (w470706 s.ne σ ((w202677 (s.v639631 σ) (hm.trans_eq (w877134 _ u σ).symm)
      (c.trans_eq (w877134 _ u σ).symm)).trans_eq (w627610 _ u σ)))
  obtain ⟨⟨-, -, hK, hU⟩, hS, hC, hN, hA, -⟩ := hL
  have all := fun x un => w474827 hK s (w957148 (C.S x)).1 (C.S x).w121116 (hq x) (out x) un fun σ E w680519 => by
    obtain ⟨d⟩ := C.v680926 s hB x
    have w419095 := hS K F D u s _ _ _ (w957148 (C.S x)).1 (C.S x).w121116 (hq x)
    obtain ⟨τ, E', e⟩ := (hN K F D u s _ _ _ ((w957148 _).2 d) ((C.S x).ap d) (C.frob x d)).1 (σ 0)
    have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      w293445 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(τ, E'), e⟩
    have y := w020806 x d (σ 0)
    rw [w733006, dif_pos h', w971804, h'.choose_spec.1, ← w971804] at y
    refine (w784546 _ u σ E h'.choose.2).trans (max_le (w419095.2.1 σ ▸ hA K F D _ (s.v639631 σ) _ _ _ (bs x) (hq x) (C.frob x) d
      (σ⁻¹ * h'.choose.1) _ _ (by simp [h'.choose_spec.1]) w680519 (by convert h'.choose_spec.2 using 1; ext; simp)) ?_)
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x).w579066 _ (C.S x).δ0 (q0 x)).1 fun _ _ => Iff.rfl
    have w575353 := (hS K F D u s _ _ _ ((w957148 _).2 d) ((C.S x).ap d) (C.frob x d)).1
    have w797567 := hC K F D u s _ _ _ (bs x) (hq x) (C.frob x) d
    unfold v885041 at y ⊢
    rw [← map_pow] at y ⊢
    generalize (_ : F) ^ 7 = G at y ⊢
    rcases eq_or_ne G 0 with rfl | n
    · simp
    have w570428 : (2 : F) ^ 49 ≠ 0 := fun z => n (by rw [← map_pow, z] at y; simpa using y)
    have l := w168669 (by simpa) y
    rw [← map_pow, w309752 (by simpa using w570428) w575353, w797567, (C.S x).size, (C.S x).size,
      ← w309752 (by simpa using w570428) w419095.1, g1, ← map_mul] at l
    rw [g1, ← map_pow, ← map_mul, w159508 (by simpa) (by rw [map_mul, ← g1]; exact mul_ne_zero (by simpa using w570428) w419095.1),
      (C.S x).w342915, (C.S x).w342915]
    exact l.lt_or_eq.imp_right fun c => ⟨c, le_rfl⟩
  by_cases ex : ∃ x, ∀ i, (C.S x).w579066 (u i) = n746359 (C.S x).w579066 u
  swap
  · exact ⟨1, one_ne_zero, w291038, fun x un => absurd ⟨x, un⟩ ex⟩
  obtain ⟨x1, w332052⟩ := ex
  obtain ⟨t1, n1, e1, -⟩ := all x1 w332052
  refine ⟨(C.S x1).w579066 t1, by simpa, (C.S x1).w342915 _, fun x un => ?_⟩
  obtain ⟨t, n, e, h⟩ := all x un
  rw [← (pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 (e.trans ((hX x).trans ((hX x1).symm.trans e1.symm)))]
  refine ⟨fun i j c => ?_, (h 1).2.1, fun d i j k c1 c2 w915672 => ?_⟩
  · obtain ⟨σ, rfl, rfl⟩ := (by decide : ∀ i j : Fin 4, i ≠ j → ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j) i j c
    exact (h σ).1
  · obtain ⟨σ, rfl, rfl, rfl⟩ := (by decide : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      ∃ σ : Equiv.Perm (Fin 4), σ 1 = i ∧ σ 2 = j ∧ σ 3 = k) i j k c1 c2 w915672
    have a := (hU K F D u s _ _ _ (bs x) (hq x) (C.frob x) d _ _ (div_ne_zero (neg_ne_zero.2 (s.ne (σ 1))) (s.ne (σ 3)))
      (div_ne_zero (neg_ne_zero.2 (s.ne (σ 2))) (s.ne (σ 3)))).trans
      (mul_le_mul_right (pow_le_pow_left₀ zero_le' (h σ).2.2.2 2) _)
    rw [Valuation.map_sub_swap] at a
    exact (peel (h σ).2.2.1 a).trans_lt (mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.2 (by simpa)) 2) (w957148 _).1)

end w439130.w559789
