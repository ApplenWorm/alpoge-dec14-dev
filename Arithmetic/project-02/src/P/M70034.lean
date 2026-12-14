import P.M30599
import P.M88644

noncomputable section

open MvPolynomial w439130.V.w618655

namespace w439130.w705092.w494574.w911996
open w541206

private theorem w485003 : Monotone ex := fun a b h =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem w603719 (a : ℕ) : a ≤ ex a :=
  (Nat.le_add_right a 2).trans (Nat.le_self_pow (by omega) _)

private theorem w611142 (k a : ℕ) : a ≤ ex^[k] a := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (w603719 _)

private theorem w591974 {k k' a a' : ℕ} (hk : k ≤ k') (ha : a ≤ a') : ex^[k] a ≤ ex^[k'] a' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Function.iterate_add_apply]
  exact (w485003.iterate k ha).trans (w485003.iterate k (w611142 d a'))

private theorem w035190 (g n : ℕ) :
    w531275 g * (4 * g + 1) ^ (n * n) ≤ w090209 g n ∧ w531275 g + n * n * 2 ≤ w090209 g n := by
  set m := w531275 (g + n) with hm
  have hg : w531275 g ≤ m := w591974 (w485003.iterate 9 (Nat.le_add_right g n)) (Nat.le_add_right g n)
  have hn : g + n ≤ m := w611142 _ _
  set Z := ex m with w512847
  have hsq : (m + 2) ^ 2 ≤ Z := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 4 * m + 1 ≤ Z := by nlinarith
  have hmm : m * m ≤ Z := by nlinarith
  have w677183 : m ≤ Z := by nlinarith
  have w081952 : 1 ≤ Z := by omega
  have w462925 : (Z + 2) ^ 2 ≤ ex Z := Nat.pow_le_pow_right (by omega) (by omega)
  have w598753 : w090209 g n = ex (ex Z) := rfl
  have w889392 : ex Z ≤ ex (ex Z) := w603719 _
  refine ⟨?_, ?_⟩
  · rw [w598753]
    refine le_trans ?_ w889392
    calc w531275 g * (4 * g + 1) ^ (n * n) ≤ Z * Z ^ Z := by
          apply Nat.mul_le_mul (hg.trans w677183)
          calc (4 * g + 1) ^ (n * n) ≤ Z ^ (n * n) := Nat.pow_le_pow_left (by omega) _
            _ ≤ Z ^ Z := Nat.pow_le_pow_right w081952 (by nlinarith)
      _ = Z ^ (Z + 1) := by ring
      _ ≤ (Z + 2) ^ (Z + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · rw [w598753]
    refine le_trans ?_ w889392
    have : n * n ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    nlinarith


section Bounds
variable {σ : Type}

private theorem w586498 {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : v992012 a P) : v992012 b P :=
  (w951798 σ σ a b P P).1 h hP

private theorem w231464 (a : ℕ) : v992012 a (0 : MvPolynomial σ ℤ) :=
  (w951798 σ σ a a 0 0).2.1

private theorem w761474 (i i' : σ) : v992012 2 (X i - X i' : MvPolynomial σ ℤ) := by
  have h := w951798 σ σ 1 1 (X i) (-X i')
  rw [sub_eq_add_neg]
  exact h.2.2.2.2.2.1 (h.2.2.1 i) ((w951798 σ σ 1 1 (X i') 0).2.2.2.2.1 (h.2.2.1 i'))

private theorem w903527 {τ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 a P) (f : σ → τ) :
    v992012 a (rename f P) :=
  (w951798 σ τ a a P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem w248387 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 a P) (hQ : v992012 b Q) :
    v992012 (a + b) (P * Q) :=
  (w951798 σ σ a b P Q).2.2.2.2.2.2.1 hP hQ

private theorem w524220 {ι : Type} {a : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, v992012 a (f i)) : v992012 (s.card * a) (∏ i ∈ s, f i) :=
  ((w951798 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).2

end Bounds

private theorem w812400 {L : Type} [Field L] {n k : ℕ} (x : Fin n → ℕ → L) :
    (∃ c : Fin n → Fin n → Fin (k + 1), ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2),
      (x q.1 ((c q.1 q.2).1 + 1) - x q.2 ((c q.1 q.2).1 + 1)) ≠ 0) ↔
      ∀ i i', i < i' → ∃ j : Fin (k + 1), x i (j.1 + 1) ≠ x i' (j.1 + 1) := by
  classical
  constructor
  · rintro ⟨c, hc⟩ i i' h
    exact ⟨c i i', sub_ne_zero.1 (Finset.prod_ne_zero_iff.1 hc (i, i') (by simp [h]))⟩
  · intro h
    refine ⟨fun i i' => if hi : i < i' then (h i i' hi).choose else 0, Finset.prod_ne_zero_iff.2 fun q hq => ?_⟩
    have hq' : q.1 < q.2 := (Finset.mem_filter.1 hq).2
    simp only [hq', ↓reduceDIte]
    exact sub_ne_zero.2 (h _ _ hq').choose_spec

private theorem w570432 (w436464 : w900437) (w158682 : w953830) {R L : Type} [CommRing R] [Field L]
    {g n : ℕ} (D : v296206 R g n) (hD : D.v225906) (ρ : R →+* L) :
    Function.Injective (D.map ρ).val ↔
      ∀ i i', i < i' → ∃ j : Fin (4 * g + 1), ρ (D.val i (j.1 + 1)) ≠ ρ (D.val i' (j.1 + 1)) := by
  constructor
  · intro hinj i i' hii'
    by_contra w264725
    push Not at w264725
    have hC : (D.tow569116.map ρ).v225906 :=
      ((w436464.cells.w930249.w814691 R g D.tow569116 hD.1).2.2.2.2.2.1 L ρ).1
    have hp : ∀ i, w884527 (D.tow569116.map ρ) (ρ ∘ D.val i) := fun i =>
      (((w158682 R g D.tow569116 hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 L ρ).1
    have heq := ((w158682 L g _ hC).2 _ (hp i)).2.2.1 (ρ ∘ D.val i') (hp i') fun j hj => by
      obtain ⟨h1, h2⟩ := Set.mem_Icc.1 hj
      have := w264725 ⟨j - 1, by omega⟩
      rw [show j - 1 + 1 = j by omega] at this
      exact this.symm
    exact hii'.ne (hinj heq.symm)
  · intro h i i' heq
    by_contra w713276
    rcases lt_or_gt_of_ne w713276 with hlt | hlt
    · obtain ⟨j, hj⟩ := h i i' hlt
      exact hj (congrFun heq (j.1 + 1))
    · obtain ⟨j, hj⟩ := h i' i hlt
      exact hj (congrFun heq (j.1 + 1)).symm

private theorem w893773 {α β γ : Type} [Zero γ] (e : α ↪ β) (f : α → γ) (φ : γ → Prop) (h0 : ¬ φ 0) :
    (∃ b, φ (Function.extend e f 0 b)) ↔ ∃ a, φ (f a) := by
  classical
  constructor
  · rintro ⟨b, hb⟩
    by_cases h : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := h
      exact ⟨a, by rwa [e.injective.extend_apply] at hb⟩
    · rw [Function.extend_apply' _ _ _ h] at hb
      exact absurd hb h0
  · rintro ⟨a, ha⟩
    exact ⟨e a, by rwa [e.injective.extend_apply]⟩


theorem w125960 : w406095 := by
  intro w436464 w158682 g n N S co hg hS w734129 hrange
  classical
  set B := w541206.w740608 g
  let w786454 : Fin B.card → ℕ × ℤ := fun k => (B.equivFin.symm k : ℕ × ℤ)
  have w964085 : Function.Injective w786454 := Subtype.val_injective.comp B.equivFin.symm.injective
  have w927217 : Set.range w786454 = B := by
    ext p
    exact ⟨fun ⟨k, hk⟩ => hk ▸ (B.equivFin.symm k).2, fun hp => ⟨B.equivFin ⟨p, hp⟩, by simp [w786454]⟩⟩
  obtain ⟨δ₀, hδ₀, w179064⟩ := w436464.discr g B.card S w786454 hg hS w964085 w927217
  have hmem : ∀ p ∈ w740608 g n, ∃ k, co k = p := fun p hp => by
    rw [← Finset.mem_coe, ← hrange] at hp
    exact hp
  have w907694 : ∀ k, (Sum.inl (w786454 k) : v185394 n) ∈ w740608 g n := fun k =>
    Finset.inl_mem_disjSum.2 (B.equivFin.symm k).2
  let w741282 : Fin B.card → Fin N := fun k => (hmem _ (w907694 k)).choose
  have w546058 : ∀ k, co (w741282 k) = Sum.inl (w786454 k) := fun k => (hmem _ (w907694 k)).choose_spec
  have w046396 : ∀ (i : Fin n) (j : Fin (4 * g + 1)), (Sum.inr (i, j.1 + 1) : v185394 n) ∈ w740608 g n := fun i j => by
    simp only [w740608, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
    omega
  let idx₁ : Fin n → Fin (4 * g + 1) → Fin N := fun i j => (hmem _ (w046396 i j)).choose
  have w819974 : ∀ i j, co (idx₁ i j) = Sum.inr (i, j.1 + 1) := fun i j => (hmem _ (w046396 i j)).choose_spec
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun q => q.1 < q.2
  let w277076 : Fin (w531275 g) × (Fin n → Fin n → Fin (4 * g + 1)) → MvPolynomial (Fin N) ℤ := fun t =>
    rename w741282 (δ₀ t.1) * ∏ q ∈ P, (X (idx₁ q.1 (t.2 q.1 q.2)) - X (idx₁ q.2 (t.2 q.1 q.2)))
  obtain ⟨w725415, hsize⟩ := w035190 g n
  have hcard : Fintype.card (Fin (w531275 g) × (Fin n → Fin n → Fin (4 * g + 1))) ≤ w090209 g n := by
    simpa [Fintype.card_prod, Fintype.card_fun, ← pow_mul] using w725415
  let e := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard)
  refine ⟨Function.extend e w277076 0, fun l => ?_, ?_⟩
  · by_cases h : ∃ t, e t = l
    · obtain ⟨t, rfl⟩ := h
      rw [e.injective.extend_apply]
      have hP : P.card ≤ n * n := (Finset.card_filter_le _ _).trans (by simp)
      exact w586498 (by omega) (w248387 (w903527 (hδ₀ t.1) w741282)
        (w524220 P _ fun q _ => w761474 _ _))
    · rw [Function.extend_apply' _ _ _ h]
      exact w231464 _
  · intro R _ D hunit hvalid hnormal w473837 L _ _ ρ
    have w459568 : (∃ l, ρ (aeval (D.v812463 w786454) (δ₀ l)) ≠ 0) ↔ IsIntegrallyClosed (D.tow569116.map ρ).ring :=
      w179064 R D.tow569116 hunit hvalid.1 hnormal w473837 L ρ
    have heval : ∀ t, ρ (aeval (D.v493246 ∘ co) (w277076 t)) = ρ (aeval (D.v812463 w786454) (δ₀ t.1)) *
        ∏ q ∈ P, (ρ (D.val q.1 ((t.2 q.1 q.2).1 + 1)) - ρ (D.val q.2 ((t.2 q.1 q.2).1 + 1))) := fun t => by
      have h₀ : (D.v493246 ∘ co) ∘ w741282 = D.v812463 w786454 := funext fun k => by
        simp [w546058, v296206.v493246, w569116.v812463]
      simp only [w277076, map_mul, map_prod, map_sub, aeval_rename, aeval_X, h₀, Function.comp_apply, w819974]
      rfl
    show (∃ l, ρ (aeval (D.v493246 ∘ co) (Function.extend e w277076 0 l)) ≠ 0) ↔
      IsIntegrallyClosed (D.tow569116.map ρ).ring ∧ Function.Injective (D.map ρ).val
    refine (w893773 e w277076 (fun P => ρ (aeval (D.v493246 ∘ co) P) ≠ 0) (by simp)).trans ?_
    rw [w570432 w436464 w158682 D hvalid ρ]
    refine Iff.trans ?_ (and_congr w459568 (w812400 (k := 4 * g) fun i j => ρ (D.val i j)))
    simp only [heval, Prod.exists, mul_ne_zero_iff]
    exact ⟨fun ⟨l, c, h₁, h₂⟩ => ⟨⟨l, h₁⟩, c, h₂⟩, fun ⟨⟨l, h₁⟩, c, h₂⟩ => ⟨l, c, h₁, h₂⟩⟩

end w439130.w705092.w494574.w911996
