import P.M30599
import P.M88644

noncomputable section

open MvPolynomial w439130.V.w618655

namespace w439130.w705092.w494574.w911996

private theorem w485003 : Monotone w541206.ex := fun a b h => by
  simp only [w541206.ex]
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w611142 (d y : ℕ) : y ≤ w541206.ex^[d] y := by
  induction d generalizing y with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans ?_ (ih _)
    simp only [w541206.ex]
    calc y ≤ y + 2 := by omega
      _ = (y + 2) ^ 1 := (pow_one _).symm
      _ ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w591974 {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : w541206.ex^[i] b ≤ w541206.ex^[j] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm i d, Function.iterate_add_apply]
  exact (w485003.iterate i hb).trans (w611142 d _)

private theorem w292839 (g n : ℕ) (hg : 0 < g) :
    (n + 1) * w541206.w531275 g ≤ w090209 g n ∧ 2 * w541206.w531275 g ≤ w090209 g n := by
  have hH : w541206.w531275 g ≤ w541206.w531275 (g + n) := by
    simp only [w541206.w531275]
    exact w591974 (w591974 le_rfl (by omega)) (by omega)
  have hgn : g + n ≤ w541206.w531275 (g + n) := by
    simp only [w541206.w531275]
    exact w611142 _ _
  have hex : w541206.ex (w541206.w531275 (g + n)) ≤ w090209 g n := by
    simpa [w090209] using w591974 (i := 1) (j := 3) (by norm_num) (le_refl (w541206.w531275 (g + n)))
  have hsq : (w541206.w531275 (g + n) + 2) * (w541206.w531275 (g + n) + 2) ≤ w541206.ex (w541206.w531275 (g + n)) := by
    simp only [w541206.ex]
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  constructor
  · exact (Nat.mul_le_mul (by omega) (by omega)).trans (hsq.trans hex)
  · exact (Nat.mul_le_mul (by omega) (by omega)).trans (hsq.trans hex)

theorem w375284 : w798618 := by
  intro w436464 values g n N S co hg hS w734129 hrange
  classical
  let B := w541206.w740608 g
  let w424920 : Fin B.card → ℕ × ℤ := fun k => (B.equivFin.symm k).1
  have w691582 : Function.Injective w424920 := fun k k' h => B.equivFin.symm.injective (Subtype.ext h)
  have w087361 : Set.range w424920 = B := by
    ext q
    constructor
    · rintro ⟨k, rfl⟩
      exact (B.equivFin.symm k).2
    · intro hq
      exact ⟨B.equivFin ⟨q, hq⟩, by simp [w424920]⟩
  have w660186 : ∀ q, q ∈ w740608 g n → ∃ k, co k = q := fun q hq => by
    have : q ∈ Set.range co := by rw [hrange]; exact hq
    exact this
  have w046396 : ∀ k, co k ∈ w740608 g n := fun k => by
    have : co k ∈ Set.range co := ⟨k, rfl⟩
    rw [hrange] at this
    exact this
  have hinl : ∀ k : Fin B.card, ∃ k', co k' = Sum.inl (w424920 k) := fun k =>
    w660186 _ (by simp only [w740608, Finset.inl_mem_disjSum]; exact (B.equivFin.symm k).2)
  have hinr : ∀ (i : Fin n) (j : Fin (4 * g + 2)), (j : ℕ) ≠ 0 → ∃ k, co k = Sum.inr (i, (j : ℕ)) :=
    fun i j hj => w660186 _ (by simp [w740608]; omega)
  choose a ha using hinl
  let b : Fin n → Fin (4 * g + 2) → Option (Fin N) := fun i j =>
    if h : (j : ℕ) = 0 then none else some (Classical.choose (hinr i j h))
  have w055743 : ∀ i (j : Fin (4 * g + 2)), (j : ℕ) = 0 → b i j = none := fun i j h => by simp only [b, h, ↓reduceDIte]
  have hb1 : ∀ i (j : Fin (4 * g + 2)) (h : (j : ℕ) ≠ 0), ∃ k, b i j = some k ∧ co k = Sum.inr (i, (j : ℕ)) :=
    fun i j h => ⟨_, by simp only [b, h, ↓reduceDIte], Classical.choose_spec (hinr i j h)⟩
  obtain ⟨E₀, w802751, w636585⟩ := w436464.point g B.card S w424920 hg hS w691582 w087361
  obtain ⟨E₁, w236102, w371426⟩ := values g B.card S w424920 hg hS w691582 w087361
  let σ : Fin n → Fin B.card ⊕ Fin (4 * g + 2) → MvPolynomial (Fin N) ℤ := fun i =>
    Sum.elim (fun k => X (a k)) fun j => (b i j).elim (C 1) X
  let G : Option (Fin n) × Fin (w541206.w531275 g) → MvPolynomial (Fin N) ℤ := fun t =>
    t.1.elim (rename a (E₀ t.2)) fun i => aeval (σ i) (E₁ t.2)

  have w075897 : ∀ t, v992012 (2 * w541206.w531275 g) (G t) := by
    rintro ⟨_ | i, r⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, w994600, -⟩ :=
        w951798 (Fin B.card) (Fin N) (w541206.w531275 g) 0 (E₀ r) 0
      exact (w951798 (Fin N) (Fin N) _ (2 * w541206.w531275 g) _ 0).1 (by omega) (w994600 (w802751 r) a)
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, w835976, -⟩ :=
        w951798 (Fin B.card ⊕ Fin (4 * g + 2)) (Fin N) (w541206.w531275 g) 1 (E₁ r) 0
      obtain ⟨-, -, hX, hC, -⟩ := w951798 (Fin N) (Fin N) 1 1 0 0
      have hσ : ∀ v, v992012 1 (σ i v) := by
        rintro (k | j)
        · exact hX _
        · simp only [σ, Sum.elim_inr]
          cases b i j with
          | none => exact hC 1 (by norm_num)
          | some k => exact hX k
      have := w835976 (w236102 r) (σ i) hσ
      exact (w951798 _ (Fin N) _ (2 * w541206.w531275 g) _ 0).1 (by omega) this
  have w992894 : ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L) (t : Option (Fin n) × Fin (w541206.w531275 g)),
      aeval x (G t) = t.1.elim (aeval (x ∘ a) (E₀ t.2))
        fun i => aeval (Sum.elim (x ∘ a) fun j => (b i j).elim 1 x) (E₁ t.2) := by
    intro L _ _ x t
    rcases t with ⟨_ | i, r⟩
    · simp [G, aeval_rename]
    · simp only [G, Option.elim_some]
      rw [show aeval (σ i) (E₁ r) = bind₁ (σ i) (E₁ r) from rfl, aeval_bind₁]
      refine congrArg (fun f => aeval f (E₁ r)) (funext fun v => ?_)
      rcases v with k | j
      · simp [σ]
      · simp only [σ, Sum.elim_inr]
        cases b i j <;> simp
  have w160903 : ∀ (L : Type) [Field L] (M : v296206 L g n) (x : Fin N → L), M.v493246 ∘ co = x →
      x ∘ a = M.tow569116.v812463 w424920 := by
    intro L _ M x hx
    funext k
    rw [← hx]
    simp [v296206.v493246, w541206.w569116.v812463, ha]
  have w289654 : ∀ (L : Type) [Field L] (M : v296206 L g n) (x : Fin N → L), M.v493246 ∘ co = x → M.v225906 →
      ∀ i (j : Fin (4 * g + 2)), M.val i j = (b i j).elim 1 x := by
    intro L _ M x hx hM i j
    by_cases hj : (j : ℕ) = 0
    · rw [w055743 i j hj, hj]
      exact (hM.2 i).1
    · obtain ⟨k, hk, w960916⟩ := hb1 i j hj
      rw [hk, ← hx]
      simp [v296206.v493246, w960916]
  have key : ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L),
      (∀ t, aeval x (G t) = 0) ↔ ∃ M : v296206 L g n, M.w232148 S ∧ M.v493246 ∘ co = x := by
    intro L _ _ x
    simp only [w992894]
    constructor
    · intro hx
      obtain ⟨C, hC, w660189⟩ := (w636585 L (x ∘ a)).1 fun r => hx (none, r)
      have hp : ∀ i, ∃ p, w884527 C p ∧ ∀ j : Fin (4 * g + 2), p j = (b i j).elim 1 x := fun i =>
        (w371426 L C _ hC).1 fun r => by rw [w660189]; exact hx (some i, r)
      choose p hp w710571 using hp
      refine ⟨⟨C, p⟩, ⟨hC, hC.1, hp⟩, ?_⟩
      funext k
      have hk := w046396 k
      rcases w960916 : co k with q | ⟨i, j⟩
      · rw [w960916] at hk
        simp only [w740608, Finset.inl_mem_disjSum] at hk
        have hq : w424920 (B.equivFin ⟨q, hk⟩) = q := by simp [w424920]
        have hak : a (B.equivFin ⟨q, hk⟩) = k := w734129 (by rw [ha, hq, w960916])
        have := congrFun w660189 (B.equivFin ⟨q, hk⟩)
        simp only [Function.comp_apply, hak, w541206.w569116.v812463, hq] at this
        simp [v296206.v493246, w960916, this]
      · rw [w960916] at hk
        simp only [w740608, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_Icc] at hk
        have hj : ((⟨j, by omega⟩ : Fin (4 * g + 2)) : ℕ) ≠ 0 := by simp; omega
        obtain ⟨k', hk', w043090⟩ := hb1 i ⟨j, by omega⟩ hj
        have w058584 : k' = k := w734129 (by rw [w043090, w960916])
        have := w710571 i ⟨j, by omega⟩
        rw [hk', w058584] at this
        simp [v296206.v493246, w960916, this]
    · rintro ⟨M, hM, w006910⟩ ⟨_ | i, r⟩
      · exact (w636585 L (x ∘ a)).2 ⟨M.tow569116, hM.1, (w160903 L M x w006910).symm⟩ r
      · simp only [Option.elim_some]
        rw [w160903 L M x w006910]
        exact (w371426 L M.tow569116 _ hM.1).2 ⟨M.val i, hM.2.2 i, w289654 L M x w006910 hM.2 i⟩ r
  let e := Fintype.equivFin (Option (Fin n) × Fin (w541206.w531275 g))
  have hcard : Fintype.card (Option (Fin n) × Fin (w541206.w531275 g)) ≤ w090209 g n := by
    simpa [Fintype.card_prod, Fintype.card_option] using (w292839 g n hg).1
  refine ⟨fun k => if h : (k : ℕ) < Fintype.card (Option (Fin n) × Fin (w541206.w531275 g))
    then G (e.symm ⟨k, h⟩) else 0, fun k => ?_, fun L _ _ x => ?_⟩
  · dsimp only
    split_ifs
    · exact (w951798 (Fin N) (Fin N) _ _ _ 0).1 (w292839 g n hg).2 (w075897 _)
    · exact (w951798 (Fin N) (Fin N) (w090209 g n) 0 0 0).2.1
  · rw [← key L x]
    constructor
    · intro hx t
      have := hx ⟨e t, (e t).2.trans_le hcard⟩
      dsimp only at this
      simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at this
      exact this
    · intro hx k
      dsimp only
      split_ifs
      · exact hx _
      · exact map_zero _

end w439130.w705092.w494574.w911996
