import P.M30599
import P.M88644

noncomputable section

open MvPolynomial w439130.V.w618655
open scoped LaurentSeries

namespace w439130.w705092.w494574.w911996
open w541206

variable {g n N : ℕ} {co : Fin N → v185394 n}

private def w085762 (w734129 : Function.Injective co) (q : v185394 n) (hq : q ∈ Set.range co) : Fin N :=
  (Equiv.ofInjective co w734129).symm ⟨q, hq⟩

private theorem w597592 (w734129 : Function.Injective co) (q : v185394 n) (hq : q ∈ Set.range co) :
    co (w085762 w734129 q hq) = q :=
  Equiv.apply_ofInjective_symm w734129 ⟨q, hq⟩

private def w204912 (g : ℕ) (k : Fin (w541206.w740608 g).card) : ℕ × ℤ := ((w541206.w740608 g).equivFin.symm k).1

private theorem w178386 (g : ℕ) : Function.Injective (w204912 g) :=
  Subtype.val_injective.comp (w541206.w740608 g).equivFin.symm.injective

private theorem w657008 (g : ℕ) : Set.range (w204912 g) = w541206.w740608 g := by
  ext q
  refine ⟨fun ⟨k, hk⟩ => hk ▸ ((w541206.w740608 g).equivFin.symm k).2, fun hq => ⟨(w541206.w740608 g).equivFin ⟨q, hq⟩, ?_⟩⟩
  simp [w204912]

private theorem w747343 (hrange : Set.range co = w740608 g n) (k : Fin (w541206.w740608 g).card) :
    Sum.inl (w204912 g k) ∈ Set.range co := by
  rw [hrange, w740608, Finset.mem_coe, Finset.inl_mem_disjSum, ← Finset.mem_coe, ← w657008]
  exact ⟨k, rfl⟩

private def w002583 (w734129 : Function.Injective co) (hrange : Set.range co = w740608 g n)
    (k : Fin (w541206.w740608 g).card) : Fin N :=
  w085762 w734129 _ (w747343 hrange k)

private def w465570 {A : Type} [CommRing A] (w734129 : Function.Injective co) (z : Fin N → A) (i : Fin n) (j : ℕ) : A :=
  if j = 0 then 1 else if h : (Sum.inr (i, j) : v185394 n) ∈ Set.range co then z (w085762 w734129 _ h) else 0

private def w243327 {τ : Type} (w734129 : Function.Injective co) (v : Fin N → τ) (i : Fin n) (j : ℕ) :
    MvPolynomial τ ℤ :=
  if j = 0 then 1 else if h : (Sum.inr (i, j) : v185394 n) ∈ Set.range co then X (v (w085762 w734129 _ h)) else 0

private theorem w633839 {τ A : Type} [CommRing A] (w734129 : Function.Injective co) (v : Fin N → τ) (x : τ → A)
    (i : Fin n) (j : ℕ) : aeval x (w243327 w734129 v i j) = w465570 w734129 (x ∘ v) i j := by
  unfold w243327 w465570
  split_ifs <;> simp

private abbrev w791034 (g N : ℕ) : Type := Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)

private def w456161 (w734129 : Function.Injective co) (hrange : Set.range co = w740608 g n) :
    Fin (w541206.w740608 g).card ⊕ Fin (w541206.w740608 g).card ⊕ Fin (2 * g + 3) → w791034 g N :=
  Sum.map (w002583 w734129 hrange) (Sum.map (w002583 w734129 hrange) id)

private def w793341 (w734129 : Function.Injective co) (hrange : Set.range co = w740608 g n) :
    Fin (w541206.w740608 g).card ⊕ Fin (2 * g) → w791034 g N :=
  Sum.elim (fun k => Sum.inl (w002583 w734129 hrange k)) fun h => Sum.inr (Sum.inr (Fin.castAdd 3 h))

private def w517350 (w734129 : Function.Injective co) (hrange : Set.range co = w740608 g n) (e : ℕ)
    (T : ℕ → ℕ → MvPolynomial (Fin (w541206.w740608 g).card ⊕ Fin (2 * g)) ℤ) (i : Fin n) (l : ℕ) :
    MvPolynomial (w791034 g N) ℤ :=
  C ((small g ^ e : ℕ) : ℤ) * w243327 w734129 Sum.inl i l -
    ∑ j ∈ Finset.range (4 * g + 2), rename (w793341 w734129 hrange) (T l j) * w243327 w734129 (Sum.inr ∘ Sum.inl) i j

private def eqns (w734129 : Function.Injective co) (hrange : Set.range co = w740608 g n) (S : Finset ℕ)
    (P₁ : Fin (w531275 g) → MvPolynomial (Fin (w541206.w740608 g).card ⊕ Fin (w541206.w740608 g).card ⊕ Fin (2 * g + 3)) ℤ)
    (e : ℕ) (T : ℕ → ℕ → MvPolynomial (Fin (w541206.w740608 g).card ⊕ Fin (2 * g)) ℤ) :
    Fin (w531275 g) ⊕ (Fin n × Fin (4 * g + 2)) ⊕ (Fin n × Fin (4 * g + 2)) → MvPolynomial (w791034 g N) ℤ :=
  Sum.elim (fun i => rename (w456161 w734129 hrange) (P₁ i)) (Sum.elim (fun a => w517350 w734129 hrange e T a.1 a.2)
    fun a => if (a.2 : ℕ) ∈ S then w243327 w734129 (Sum.inr ∘ Sum.inl) a.1 a.2 else 0)

private theorem w586498 {σ : Type} {s t : ℕ} {p : MvPolynomial σ ℤ} (h : v992012 s p) (hst : s ≤ t) :
    v992012 t p :=
  (w951798 σ σ s t p p).1 hst h

private theorem w627702 (x : ℕ) : x < ex x := by
  unfold ex
  calc x < x + 2 := by omega
    _ = (x + 2) ^ 1 := (pow_one _).symm
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w192749 (x : ℕ) : (x + 2) ^ 2 ≤ ex x :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem w485003 : Monotone ex := fun a b h => by
  unfold ex
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem w237563 (k x : ℕ) : x ≤ ex^[k] x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (w627702 _).le

private theorem w336789 {k k' x x' : ℕ} (hk : k ≤ k') (hx : x ≤ x') : ex^[k] x ≤ ex^[k'] x' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Function.iterate_add_apply]
  exact w485003.iterate k (hx.trans (w237563 d x'))

private theorem w419940 : Monotone w531275 := fun a b h => by
  unfold w531275
  exact w336789 (w336789 le_rfl h) h

private theorem w229276 (g n : ℕ) :
    w531275 g + n * (4 * g + 2) + n * (4 * g + 2) ≤ w090209 g n ∧ w531275 g + (4 * g + 4) ≤ w090209 g n := by
  set H := w531275 (g + n)
  have h₁ : w531275 g ≤ H := w419940 (by omega)
  have h₂ : g + n ≤ H := w237563 _ _
  have h₃ : (H + 2) ^ 2 ≤ ex H := w192749 H
  have h₄ : (ex H + 2) ^ 2 ≤ ex (ex H) := w192749 _
  have h₅ : ex (ex H) ≤ w090209 g n := by
    show ex (ex H) ≤ ex (ex (ex H))
    exact (w627702 _).le
  have h₆ : (H + 2) ^ 4 ≤ ex (ex H) := by
    calc (H + 2) ^ 4 = ((H + 2) ^ 2) ^ 2 := by ring
      _ ≤ (ex H + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ ex (ex H) := h₄
  have hg : g ≤ H := by omega
  have hn : n ≤ H := by omega
  have h₇ : n * (4 * g + 2) ≤ H * (4 * H + 2) := Nat.mul_le_mul hn (by omega)
  constructor
  · nlinarith
  · nlinarith

private theorem w231464 {σ : Type} (s : ℕ) : v992012 s (0 : MvPolynomial σ ℤ) :=
  (w951798 σ σ s s 0 0).2.1

private theorem w721313 {σ : Type} (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (w951798 σ σ 1 1 0 0).2.2.1 i

private theorem w191211 {σ : Type} (s : ℕ) (m : ℤ) (hm : m.natAbs ≤ 2 ^ s) : v992012 s (C m : MvPolynomial σ ℤ) :=
  (w951798 σ σ s s 0 0).2.2.2.1 m hm

private theorem w480969 {σ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 s P) : v992012 s (-P) :=
  (w951798 σ σ s s P P).2.2.2.2.1 h

private theorem w996726 {σ : Type} {s : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 s P) (hQ : v992012 s Q) :
    v992012 (s + 1) (P + Q) :=
  (w951798 σ σ s s P Q).2.2.2.2.2.1 hP hQ

private theorem w248387 {σ : Type} {s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 s P) (hQ : v992012 t Q) :
    v992012 (s + t) (P * Q) :=
  (w951798 σ σ s t P Q).2.2.2.2.2.2.1 hP hQ

private theorem w903527 {σ τ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 s P) (f : σ → τ) :
    v992012 s (rename f P) :=
  (w951798 σ τ s s P P).2.2.2.2.2.2.2.2.2.1 h f

private theorem w418337 {σ τ : Type} {s : ℕ} (t : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (h : ∀ i ∈ t, v992012 s (f i)) : v992012 (s + t.card) (∑ i ∈ t, f i) :=
  ((w951798 σ τ s s 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 t f h).1

private theorem w263642 {τ : Type} (w734129 : Function.Injective co) (v : Fin N → τ) (i : Fin n) (j : ℕ) :
    v992012 1 (w243327 w734129 v i j) := by
  unfold w243327
  split_ifs
  · simpa using w191211 (σ := τ) 1 1 (by norm_num)
  · exact w721313 _
  · exact w231464 1

private theorem w254011 {ι σ : Type} [Fintype ι] {m B : ℕ} (hm : Fintype.card ι ≤ m)
    (Q : ι → MvPolynomial σ ℤ) (hQ : ∀ a, v992012 B (Q a)) :
    ∃ P : Fin m → MvPolynomial σ ℤ, (∀ k, v992012 B (P k)) ∧
      ∀ {A : Type} [CommRing A] (x : σ → A), (∀ k, aeval x (P k) = 0) ↔ ∀ a, aeval x (Q a) = 0 := by
  classical
  obtain ⟨f⟩ : Nonempty (ι ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using hm)
  refine ⟨Function.extend f Q 0, fun k => ?_, fun x => ⟨fun h a => ?_, fun h k => ?_⟩⟩
  · by_cases hk : ∃ a, f a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [f.injective.extend_apply]
      exact hQ a
    · rw [Function.extend_apply' _ _ _ hk]
      exact w231464 B
  · have := h (f a)
    rwa [f.injective.extend_apply] at this
  · by_cases hk : ∃ a, f a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [f.injective.extend_apply]
      exact h a
    · rw [Function.extend_apply' _ _ _ hk]
      simp

private theorem w025031 (w734129 : Function.Injective co) (hrange : Set.range co = w740608 g n) (S : Finset ℕ)
    (P₁ : Fin (w531275 g) → MvPolynomial (Fin (w541206.w740608 g).card ⊕ Fin (w541206.w740608 g).card ⊕ Fin (2 * g + 3)) ℤ)
    (hP₁ : ∀ i, v992012 (w531275 g) (P₁ i)) (e : ℕ)
    (T : ℕ → ℕ → MvPolynomial (Fin (w541206.w740608 g).card ⊕ Fin (2 * g)) ℤ) (he : small g ^ e ≤ 2 ^ w531275 g)
    (hT : ∀ l j, v992012 (w531275 g) (T l j)) (a) : v992012 (w531275 g + (4 * g + 4)) (eqns w734129 hrange S P₁ e T a) := by
  rcases a with i | a | a
  · exact w586498 (w903527 (hP₁ i) _) (by omega)
  · have h₁ : v992012 (w531275 g + 1) (C ((small g ^ e : ℕ) : ℤ) * w243327 w734129 (Sum.inl : Fin N → w791034 g N) a.1 a.2) :=
      w248387 (w191211 _ _ (by simpa using he)) (w263642 w734129 _ _ _)
    have h₂ := w418337 (Finset.range (4 * g + 2))
      (fun j => rename (w793341 w734129 hrange) (T a.2 j) * w243327 w734129 (Sum.inr ∘ Sum.inl : Fin N → w791034 g N) a.1 j)
      fun j _ => w248387 (w903527 (hT _ _) _) (w263642 w734129 _ _ _)
    rw [Finset.card_range] at h₂
    have := w996726 (w586498 h₁ (by omega : w531275 g + 1 ≤ w531275 g + 1 + (4 * g + 2))) (w480969 h₂)
    rw [← sub_eq_add_neg] at this
    exact w586498 this (by omega)
  · show v992012 _ (if (a.2 : ℕ) ∈ S then _ else _)
    split_ifs
    · exact w586498 (w263642 w734129 _ _ _) (by omega)
    · exact w231464 _

private theorem w919503 {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (D : v296206 A g n) (q : v185394 n) :
    (D.map ρ).v493246 q = ρ (D.v493246 q) := by
  rcases q with q | q <;> simp [v296206.v493246, v296206.map, w569116.map, w569116.c]

private theorem w340408 (hrange : Set.range co = w740608 g n) (i : Fin n) {j : ℕ} (w095346 : j ≠ 0)
    (hj : j < 4 * g + 2) : (Sum.inr (i, j) : v185394 n) ∈ Set.range co := by
  rw [hrange, w740608, Finset.mem_coe, Finset.inr_mem_disjSum]
  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
  omega

private theorem w326196 (w734129 : Function.Injective co) (hrange : Set.range co = w740608 g n) {A : Type} [CommRing A]
    (D : v296206 A g n) (i : Fin n) (hD : D.val i 0 = 1) {j : ℕ} (hj : j < 4 * g + 2) :
    w465570 w734129 (D.v493246 ∘ co) i j = D.val i j := by
  unfold w465570
  split_ifs with h₀ h
  · rw [h₀, hD]
  · simp [w597592, v296206.v493246]
  · exact absurd (w340408 hrange i h₀ hj) h

private theorem w688653 {A : Type} [CommRing A] (p : ℕ → A) (y : A⸨X⸩) (K : ℕ)
    (hy : ∀ j, K ≤ j → y.coeff (-(j : ℤ)) = 0) :
    v080867 p y = ∑ j ∈ Finset.range K, y.coeff (-(j : ℤ)) * p j := by
  unfold v080867
  refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hj (show y.coeff (-(j : ℤ)) * p j = 0 by rw [hy j (by omega), zero_mul])

private theorem w444350 {L R : Type} [CommRing L] [CommRing R] (ρ : L →+* R) (C : w569116 L g)
    (hC : C.v307400) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (hΦ : w575226 1 Φ) {l : ℕ} (hl : l < 4 * g + 2) (j : ℕ)
    (hj : 4 * g + 2 ≤ j) : (Φ ((C.map ρ).f l)).coeff (-(j : ℤ)) = 0 := by
  refine (hΦ (-(l : ℤ)) _ fun m hm => ?_).1 _ (by omega)
  have := hC l (m + l) (by omega)
  simp only [w569116.c, add_sub_cancel_right] at this
  simp [w569116.map, this]

private theorem w298415 (w734129 : Function.Injective co) (hrange : Set.range co = w740608 g n) (S : Finset ℕ)
    (P₁ : Fin (w531275 g) → MvPolynomial (Fin (w541206.w740608 g).card ⊕ Fin (w541206.w740608 g).card ⊕ Fin (2 * g + 3)) ℤ)
    (e : ℕ) (T : ℕ → ℕ → MvPolynomial (Fin (w541206.w740608 g).card ⊕ Fin (2 * g)) ℤ) {L R : Type} [CommRing L]
    [CommRing R] (ρ : L →+* R) (M : v296206 L g n) (hM : ∀ i, M.val i 0 = 1) (z : Fin N → R) (b : Fin (2 * g) → R)
    (u : Fin 3 → R) :
    (∀ a, aeval (Sum.elim (ρ ∘ M.v493246 ∘ co) (Sum.elim z (Fin.append b u))) (eqns w734129 hrange S P₁ e T a) = 0) ↔
      (∀ k, aeval (Sum.elim (ρ ∘ M.tow569116.v812463 (w204912 g))
        (Sum.elim (z ∘ w002583 w734129 hrange) (Fin.append b u))) (P₁ k) = 0) ∧
      (∀ (i : Fin n) (l : Fin (4 * g + 2)), (small g : R) ^ e * ρ (M.val i l) =
        ∑ j ∈ Finset.range (4 * g + 2),
          aeval (Sum.elim (ρ ∘ M.tow569116.v812463 (w204912 g)) b) (T l j) * w465570 w734129 z i j) ∧
      (∀ (i : Fin n) (j : Fin (4 * g + 2)), (j : ℕ) ∈ S → w465570 w734129 z i j = 0) := by
  have h₁ : Sum.elim (ρ ∘ M.v493246 ∘ co) (Sum.elim z (Fin.append b u)) ∘ w456161 w734129 hrange =
      Sum.elim (ρ ∘ M.tow569116.v812463 (w204912 g)) (Sum.elim (z ∘ w002583 w734129 hrange) (Fin.append b u)) := by
    funext v
    rcases v with k | k | k <;> simp [w456161, w002583, w597592, v296206.v493246, w569116.v812463]
  have h₂ : Sum.elim (ρ ∘ M.v493246 ∘ co) (Sum.elim z (Fin.append b u)) ∘ w793341 w734129 hrange =
      Sum.elim (ρ ∘ M.tow569116.v812463 (w204912 g)) b := by
    funext v
    rcases v with k | k <;> simp [w793341, w002583, w597592, v296206.v493246, w569116.v812463]
  have h₃ : Sum.elim (ρ ∘ M.v493246 ∘ co) (Sum.elim z (Fin.append b u)) ∘ Sum.inl = (M.map ρ).v493246 ∘ co := by
    funext p
    simp [w919503]
  have h₄ : Sum.elim (ρ ∘ M.v493246 ∘ co) (Sum.elim z (Fin.append b u)) ∘ (Sum.inr ∘ Sum.inl) = z := by
    funext p
    simp
  simp only [Sum.forall, eqns, Sum.elim_inl, Sum.elim_inr, aeval_rename, h₁, Prod.forall, w517350, map_sub, map_mul,
    map_sum, aeval_C, w633839, h₂, h₃, h₄, sub_eq_zero, apply_ite (aeval _), map_zero, ite_eq_right_iff]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun i => forall_congr' fun l => ?_) Iff.rfl)
  rw [w326196 w734129 hrange (M.map ρ) i (by simp [v296206.map, hM]) l.2]
  simp [v296206.map]

theorem w608550 : w632134 := by
  intro w436464 w158682 linear w284780 transfer g n N S₀ co hg w209012 w734129 hrange S hS
  obtain ⟨P₁, w986864, hP₁⟩ :=
    w436464.form g _ S₀ (w204912 g) hg w209012 (w178386 g) (w657008 g) S hS
  obtain ⟨e, T, he, w789912, hT⟩ := transfer g _ S₀ (w204912 g) hg w209012 (w178386 g) (w657008 g)
  obtain ⟨P, hPb, hP⟩ := w254011 (m := w090209 g n) (B := w090209 g n)
    (by have := (w229276 g n).1; simp; omega) (eqns w734129 hrange S P₁ e T)
    fun a => w586498 (w025031 w734129 hrange S P₁ w986864 e T he w789912 a) (w229276 g n).2
  refine ⟨P, hPb, fun L R _ _ _ ρ M hM z b => ?_⟩
  have w646646 : ∀ i, M.val i 0 = 1 := fun i => (hM.2.2 i).1
  simp only [hP, w298415 w734129 hrange S P₁ e T ρ M w646646]
  obtain ⟨hiff, hsub⟩ := hP₁ L R ρ M.tow569116 hM.1 (z ∘ w002583 w734129 hrange) b
  have hunit : IsUnit ((small g : R) ^ e) := by
    have h₀ : (small g : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    simpa using ((isUnit_iff_ne_zero.mpr h₀).map ρ).pow e
  have w107972 : ∀ Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩, w575226 1 Φ →
      Φ ((M.tow569116.map ρ).v688623 b) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 → ∀ (p : ℕ → R) (l : ℕ), l < 4 * g + 2 →
      ∑ j ∈ Finset.range (4 * g + 2), aeval (Sum.elim (ρ ∘ M.tow569116.v812463 (w204912 g)) b) (T l j) * p j =
        (small g : R) ^ e * v080867 p (Φ ((M.tow569116.map ρ).f l)) := by
    intro Φ hΦ hn p l hl
    rw [w688653 p _ (4 * g + 2) (w444350 ρ M.tow569116 hM.1.2.1 Φ hΦ hl), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT L R ρ M.tow569116 b Φ hM.1 hΦ hn l (by omega) j]
    ring
  refine ⟨⟨?_, ?_⟩, fun u hu u' hu' => hsub hu.1 hu'.1⟩
  · rintro ⟨D, ⟨hcs, w675665, Φ, ⟨hiso, w729648⟩, hn⟩, rfl⟩
    obtain ⟨u, hu⟩ := hiff.1 ⟨D.tow569116, hcs, by
      funext k
      simp [w002583, w597592, v296206.v493246, w569116.v812463]⟩
    refine ⟨u, hu, fun i l => ?_, fun i j hj => ?_⟩
    · have w341762 : D.val i 0 = 1 := (w675665.2 i).1
      rw [w107972 Φ hiso.1 hn _ l l.2]
      congr 1
      have h₁ := w729648 i l
      simp only [v296206.map, Function.comp_apply] at h₁
      rw [h₁, w688653 _ _ (4 * g + 2) (w444350 ρ M.tow569116 hM.1.2.1 Φ hiso.1 l.2),
        w688653 _ _ (4 * g + 2) (w444350 ρ M.tow569116 hM.1.2.1 Φ hiso.1 l.2)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [w326196 w734129 hrange D i w341762 (Finset.mem_range.1 hj)]
    · rw [w326196 w734129 hrange D i (w675665.2 i).1 j.2]
      refine (w675665.2 i).2.1 j ?_
      rw [show D.w658876 = S from hcs.1.2.2.1]
      exact hj
  · rintro ⟨u, hu, hV, hG⟩
    obtain ⟨D', hcs, w890298⟩ := hiff.2 ⟨u, hu⟩
    have w630283 : D'.v225906 := hcs.1.2.1
    have w473837 : D'.w658876 = S := hcs.1.2.2.1
    obtain ⟨Φ, hiso, hn⟩ := hcs.1.2.2.2
    have w428092 := ((w284780 L g n M hg hM.2).2.2.2.2.2.2 R ρ).1
    have w411446 : (M.tow569116.map ρ).v225906 := w428092.1
    have hex := fun i => ((w158682 R g _ w411446).2 _ (w428092.2 i)).2.2.2.2.2 D' 1 Φ w630283 hiso
    choose p' hp' using fun i => (hex i).1.exists
    refine ⟨⟨D', p'⟩, ⟨hcs, ⟨w630283, fun i => (hp' i).1⟩, Φ, ⟨hiso, fun i j => (hp' i).2 j⟩, hn⟩, ?_⟩
    funext p
    obtain ⟨q, hq⟩ : ∃ q, co p = q := ⟨_, rfl⟩
    have hmem : q ∈ w740608 g n := by rw [← hq, ← Finset.mem_coe, ← hrange]; exact ⟨p, rfl⟩
    show v296206.v493246 _ (co p) = z p
    rw [hq]
    rcases q with q | ⟨i, j⟩
    · rw [w740608, Finset.inl_mem_disjSum, ← Finset.mem_coe, ← w657008] at hmem
      obtain ⟨k, rfl⟩ := hmem
      have hk : w002583 w734129 hrange k = p := w734129 ((w597592 w734129 _ _).trans hq.symm)
      have h₁ := congrFun w890298 k
      simp only [w569116.v812463, Function.comp_apply, hk] at h₁
      simpa [v296206.v493246] using h₁
    · rw [w740608, Finset.inr_mem_disjSum] at hmem
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and] at hmem
      have hz : w465570 w734129 z i j = z p := by
        unfold w465570
        split_ifs with h₀ h₁
        · omega
        · exact congrArg z (w734129 ((w597592 w734129 _ _).trans hq.symm))
        · exact absurd ⟨p, hq⟩ h₁
      show p' i j = z p
      rw [← hz]
      refine (linear R g D' (p' i) hg w630283).2 (M.tow569116.map ρ) 1 Φ (w465570 w734129 z i) w411446 hiso
        (fun j hj => ⟨(hp' i).1.2.1 j hj, ?_⟩) (fun l hl => ?_) j (by omega)
      · rw [w473837] at hj
        have := (hS.2 j hj).2
        exact hG i ⟨j, by omega⟩ hj
      · apply hunit.mul_left_cancel
        rw [← (hp' i).2 l, ← w107972 Φ hiso.1 hn _ l (by omega)]
        exact hV i ⟨l, by omega⟩

end w439130.w705092.w494574.w911996
