import P.M40951

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial

private theorem w878622 {s : ℕ} {x : Fin s → ℂ} (hx : ∀ j, x j ≠ 0)
    (v w : Fin s → ℤ) : w337575 x (v + w) = w337575 x v * w337575 x w := by
  simp only [w337575, Pi.add_apply, zpow_add₀ (hx _), Finset.prod_mul_distrib]

private theorem w207509 {s : ℕ} (x : Fin s → ℂ) (j : Fin s) (k : ℤ) :
    w337575 x (Pi.single j k) = x j ^ k := by
  unfold w337575
  rw [Finset.prod_eq_single j]
  · simp
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp

private def w069925 (D : ℕ) (t : ℤ) : ℤ := max 0 (2 * |t| - D)

private def w802129 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ := ∑ j, w069925 D (v j)

private def w033243 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ :=
  ((Finset.univ.filter fun j => ¬(-(D : ℤ) ≤ v j ∧ v j < D)).card : ℤ)

private def w012581 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ :=
  w802129 D v * (s + 1) + w033243 D v

private theorem w002385 (D : ℕ) (t : ℤ) : 0 ≤ w069925 D t := le_max_left _ _

private theorem w330462 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : 0 ≤ w802129 D v :=
  Finset.sum_nonneg fun j _ => w002385 D (v j)

private theorem w834838 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : w033243 D v ≤ s := by
  unfold w033243
  have := Finset.card_filter_le (Finset.univ : Finset (Fin s))
    (fun j => ¬(-(D : ℤ) ≤ v j ∧ v j < D))
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

private theorem w319372 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) :
    0 ≤ w012581 D v := by
  unfold w012581 w033243
  have := w330462 D v
  positivity

private theorem w705771 {s : ℕ} (D : ℕ) (v w : Fin s → ℤ) (j : Fin s) (a b : ℤ)
    (hle : ∀ l, w069925 D (w l) ≤ w069925 D (v l) + b - if l = j then a else 0) :
    w802129 D w ≤ w802129 D v + s * b - a := by
  unfold w802129
  calc ∑ l, w069925 D (w l) ≤ ∑ l, (w069925 D (v l) + b - if l = j then a else 0) :=
        Finset.sum_le_sum fun l _ => hle l
    _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp

private theorem w728464 {s : ℕ} (D : ℕ) (v w : Fin s → ℤ)
    (h : w802129 D w + 1 ≤ w802129 D v) : w012581 D w < w012581 D v := by
  unfold w012581
  have h1 := w834838 D w
  have h2 : 0 ≤ w033243 D v := by unfold w033243; positivity
  have h3 : w802129 D w * (s + 1) ≤ (w802129 D v - 1) * (s + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

private theorem w327654 (D : ℕ) (t : ℤ) (ht : (D : ℤ) ≤ t) :
    w069925 D (t + -(2 * D : ℤ)) ≤ w069925 D t + 0 - 0 := by
  unfold w069925
  rcases abs_cases t with h | h <;> rcases abs_cases (t + -(2 * D : ℤ)) with h' | h' <;> omega

private theorem w004500 (D : ℕ) (t : ℤ) (hD : 1 ≤ D) (ht : 2 * (D : ℤ) ≤ t) :
    w069925 D (t + -(2 * D : ℤ)) ≤ w069925 D t + 0 - 1 := by
  unfold w069925
  rcases abs_cases t with h | h <;> rcases abs_cases (t + -(2 * D : ℤ)) with h' | h' <;> omega

private theorem w989037 (D : ℕ) (t : ℤ) (ht : t < -(D : ℤ)) :
    w069925 D (t + (2 * D : ℤ)) ≤ w069925 D t + 0 - 0 := by
  unfold w069925
  rcases abs_cases t with h | h <;> rcases abs_cases (t + (2 * D : ℤ)) with h' | h' <;> omega

private theorem w577352 (D : ℕ) (t : ℤ) (hD : 1 ≤ D) (ht : t < -(2 * D : ℤ)) :
    w069925 D (t + (2 * D : ℤ)) ≤ w069925 D t + 0 - 1 := by
  unfold w069925
  rcases abs_cases t with h | h <;> rcases abs_cases (t + (2 * D : ℤ)) with h' | h' <;> omega

private theorem w796700 (D D₀ : ℕ) (t f : ℤ) (ht : (D : ℤ) ≤ t) (hf : |f| ≤ D₀) :
    w069925 D (t + -(D : ℤ) + f) ≤ w069925 D t + 2 * D₀ - D := by
  unfold w069925
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + -(D : ℤ) + f) with h' | h' <;> omega

private theorem w340316 (D D₀ : ℕ) (t f : ℤ) (ht : t < -(D : ℤ)) (hf : |f| ≤ D₀) :
    w069925 D (t + (D : ℤ) + f) ≤ w069925 D t + 2 * D₀ - D := by
  unfold w069925
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + (D : ℤ) + f) with h' | h' <;> omega

private theorem w079824 (D D₀ : ℕ) (t f : ℤ) (hf : |f| ≤ D₀) :
    w069925 D (t + f) ≤ w069925 D t + 2 * D₀ - 0 := by
  unfold w069925
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + f) with h' | h' <;> omega

private theorem w164826 {s : ℕ} (D : ℕ) (hD : 1 ≤ D) (v : Fin s → ℤ)
    (j : Fin s) (hj : (D : ℤ) ≤ v j) :
    w012581 D (v + Pi.single j (-(2 * D : ℤ))) < w012581 D v := by
  by_cases w965006 : 2 * (D : ℤ) ≤ v j
  · apply w728464
    have := w705771 D v (v + Pi.single j (-(2 * D : ℤ))) j 1 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using w004500 D (v l) hD w965006
      · simp [hl])
    linarith
  · have hΦ := w705771 D v (v + Pi.single j (-(2 * D : ℤ))) j 0 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using w327654 D (v l) hj
      · simp [hl])
    have hout : w033243 D (v + Pi.single j (-(2 * D : ℤ))) < w033243 D v := by
      unfold w033243
      have hss : (Finset.univ.filter fun l =>
          ¬(-(D : ℤ) ≤ (v + Pi.single j (-(2 * D : ℤ)) : Fin s → ℤ) l ∧
          (v + Pi.single j (-(2 * D : ℤ)) : Fin s → ℤ) l < D)) ⊂
          Finset.univ.filter fun l => ¬(-(D : ℤ) ≤ v l ∧ v l < D) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j, by simp; omega, by simp; omega⟩
        · intro l hl
          by_cases hlj : l = j
          · subst hlj; simp at hl; omega
          · simpa [Pi.single_eq_of_ne hlj] using hl
      exact_mod_cast Finset.card_lt_card hss
    unfold w012581
    have : w802129 D (v + Pi.single j (-(2 * D : ℤ))) * (s + 1) ≤ w802129 D v * (s + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

private theorem w245594 {s : ℕ} (D : ℕ) (hD : 1 ≤ D) (v : Fin s → ℤ)
    (j : Fin s) (hj : v j < -(D : ℤ)) :
    w012581 D (v + Pi.single j (2 * D : ℤ)) < w012581 D v := by
  by_cases w965006 : v j < -(2 * D : ℤ)
  · apply w728464
    have := w705771 D v (v + Pi.single j (2 * D : ℤ)) j 1 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using w577352 D (v l) hD w965006
      · simp [hl])
    linarith
  · have hΦ := w705771 D v (v + Pi.single j (2 * D : ℤ)) j 0 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using w989037 D (v l) hj
      · simp [hl])
    have hout : w033243 D (v + Pi.single j (2 * D : ℤ)) < w033243 D v := by
      unfold w033243
      have hss : (Finset.univ.filter fun l =>
          ¬(-(D : ℤ) ≤ (v + Pi.single j (2 * D : ℤ) : Fin s → ℤ) l ∧
          (v + Pi.single j (2 * D : ℤ) : Fin s → ℤ) l < D)) ⊂
          Finset.univ.filter fun l => ¬(-(D : ℤ) ≤ v l ∧ v l < D) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j, by simp; omega, by simp; omega⟩
        · intro l hl
          by_cases hlj : l = j
          · subst hlj; simp at hl; omega
          · simpa [Pi.single_eq_of_ne hlj] using hl
      exact_mod_cast Finset.card_lt_card hss
    unfold w012581
    have : w802129 D (v + Pi.single j (2 * D : ℤ)) * (s + 1) ≤ w802129 D v * (s + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

private theorem w502079 {s : ℕ} (D D₀ : ℕ) (hD : (D : ℤ) = 2 * s * D₀ + 1)
    (v f : Fin s → ℤ) (j : Fin s) (hj : (D : ℤ) ≤ v j) (hf : ∀ l, |f l| ≤ D₀) :
    w012581 D (v + Pi.single j (-(D : ℤ)) + f) < w012581 D v := by
  apply w728464
  have := w705771 D v (v + Pi.single j (-(D : ℤ)) + f) j D (2 * D₀) (fun l => by
    by_cases hl : l = j
    · subst hl; simpa using w796700 D D₀ (v l) (f l) hj (hf l)
    · simpa [hl, Pi.single_eq_of_ne hl] using w079824 D D₀ (v l) (f l) (hf l))
  linarith

private theorem w033845 {s : ℕ} (D D₀ : ℕ) (hD : (D : ℤ) = 2 * s * D₀ + 1)
    (v f : Fin s → ℤ) (j : Fin s) (hj : v j < -(D : ℤ)) (hf : ∀ l, |f l| ≤ D₀) :
    w012581 D (v + Pi.single j (D : ℤ) + f) < w012581 D v := by
  apply w728464
  have := w705771 D v (v + Pi.single j (D : ℤ) + f) j D (2 * D₀) (fun l => by
    by_cases hl : l = j
    · subst hl; simpa using w340316 D D₀ (v l) (f l) hj (hf l)
    · simpa [hl, Pi.single_eq_of_ne hl] using w079824 D D₀ (v l) (f l) (hf l))
  linarith

private theorem w739671 {s : ℕ} (D₀ : ℕ)
    (a : Fin s → Fin (2 * w518697 s D₀)) (f : Fin s → ℤ) (hf : ∀ l, |f l| ≤ D₀) :
    w012581 (w518697 s D₀) (w484003 (w518697 s D₀) a + f) <
      (w958964 s D₀ : ℤ) := by
  have hD : ((w518697 s D₀ : ℕ) : ℤ) = 2 * s * D₀ + 1 := by simp [w518697]
  have w167635 : ∀ l, w069925 (w518697 s D₀) ((w484003 (w518697 s D₀) a + f) l) ≤
      (w518697 s D₀ : ℤ) + 2 * D₀ := by
    intro l
    have h1 := (a l).isLt
    have h2 := hf l
    simp only [Pi.add_apply, w484003, w069925]
    rcases abs_cases (f l) with h | h <;>
      rcases abs_cases (((a l : ℕ) : ℤ) - (w518697 s D₀ : ℤ) + f l) with h' | h' <;> omega
  have hΦ : w802129 (w518697 s D₀) (w484003 (w518697 s D₀) a + f) ≤
      s * ((w518697 s D₀ : ℤ) + 2 * D₀) := by
    unfold w802129
    calc _ ≤ ∑ _l : Fin s, ((w518697 s D₀ : ℤ) + 2 * D₀) := Finset.sum_le_sum fun l _ => w167635 l
      _ = _ := by simp
  have hout := w834838 (w518697 s D₀) (w484003 (w518697 s D₀) a + f)
  unfold w012581
  have hmul : w802129 (w518697 s D₀) (w484003 (w518697 s D₀) a + f) * (s + 1) ≤
      s * ((w518697 s D₀ : ℤ) + 2 * D₀) * (s + 1) :=
    mul_le_mul_of_nonneg_right hΦ (by positivity)
  rw [hD] at hmul
  simp only [w958964]
  push_cast
  nlinarith

private def w230262 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) (w573381 : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D) :
    Fin s → Fin (2 * D) :=
  fun j => ⟨(v j + D).toNat, by have := w573381 j; omega⟩

private theorem w084790 {s : ℕ} (D : ℕ) (v : Fin s → ℤ)
    (w573381 : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D) : w484003 D (w230262 D v w573381) = v := by
  funext j
  have := w573381 j
  simp only [w484003, w230262]
  omega

def w878257 {R : Type} [CommRing R] {s m : ℕ} (D : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) : ℕ → (Fin s → ℤ) → (Fin s → Fin (2 * D)) → R[X]
  | 0, _ => 0
  | n + 1, v =>
    if w573381 : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D then Pi.single (w230262 D v w573381) 1
    else if hu : ∃ j, (D : ℤ) ≤ v j then fun b =>
      w878257 D c e n (v + Pi.single hu.choose (-(2 * D : ℤ))) b +
        ∑ i, C (-(e i hu.choose : R) * c i) * X *
          w878257 D c e n (v + Pi.single hu.choose (-(D : ℤ)) + e i) b
    else if hd : ∃ j, v j < -(D : ℤ) then fun b =>
      w878257 D c e n (v + Pi.single hd.choose (2 * D : ℤ)) b +
        ∑ i, C ((e i hd.choose : R) * c i) * X *
          w878257 D c e n (v + Pi.single hd.choose (D : ℤ) + e i) b
    else 0

private theorem w508574 {R : Type} [CommRing R] {m : ℕ} {β : Type} [Fintype β]
    (σ : R →+* ℂ) (u : ℂ) (P : β → R[X]) (Q : Fin m → β → R[X]) (a : Fin m → R) (y : β → ℂ) :
    ∑ b, (P b + ∑ i, C (a i) * X * Q i b).eval₂ σ u * y b =
      ∑ b, (P b).eval₂ σ u * y b + ∑ i, σ (a i) * u * ∑ b, (Q i b).eval₂ σ u * y b := by
  simp only [eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

private theorem w115553 {R : Type} [CommRing R] {s m : ℕ} (D D₀ : ℕ)
    (hD : (D : ℤ) = 2 * s * D₀ + 1) (σ : R →+* ℂ) (c : Fin m → R) (e : Fin m → Fin s → ℤ)
    (he : ∀ i j, |e i j| ≤ D₀) (u : ℂ) (x : Fin s → ℂ) (hx : ∀ j, x j ≠ 0)
    (hrel : ∀ j, x j ^ (D : ℤ) - x j ^ (-(D : ℤ)) =
      -u * ∑ i, (e i j : ℂ) * σ (c i) * w337575 x (e i)) :
    ∀ (n : ℕ) (v : Fin s → ℤ), w012581 D v < n →
      ∑ b, (w878257 D c e n v b).eval₂ σ u * w337575 x (w484003 D b) =
        w337575 x v := by
  intro n
  induction n with
  | zero =>
    intro v w573381
    have := w319372 D v
    push_cast at w573381
    omega
  | succ n ih =>
    intro v w573381
    have hD1 : 1 ≤ D := by
      have h0 : (0 : ℤ) ≤ 2 * s * D₀ := by positivity
      have h1 : (1 : ℤ) ≤ D := by linarith
      exact_mod_cast h1
    have w865778 : w012581 D v ≤ n := by push_cast at w573381; omega
    rw [w878257]
    split_ifs with w660186 hu hd
    · rw [Finset.sum_eq_single (w230262 D v w660186)]
      · simp [w084790]
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    · rw [w508574]
      have hj : (D : ℤ) ≤ v hu.choose := hu.choose_spec
      generalize hu.choose = j at hj ⊢
      have w137697 := w164826 D hD1 v j hj
      have w910240 := fun i => w502079 D D₀ hD v (e i) j hj (he i)
      rw [ih _ (lt_of_lt_of_le w137697 w865778)]
      have w114966 := fun i => ih _ (lt_of_lt_of_le (w910240 i) w865778)
      simp only [w114966]
      have hP : w337575 x v =
          w337575 x (v + Pi.single j (-(D : ℤ))) * x j ^ (D : ℤ) := by
        rw [← w207509 x j, ← w878622 hx, add_assoc, ← Pi.single_add]
        simp
      have hM : w337575 x (v + Pi.single j (-(2 * D : ℤ))) =
          w337575 x (v + Pi.single j (-(D : ℤ))) * x j ^ (-(D : ℤ)) := by
        rw [← w207509 x j, ← w878622 hx, add_assoc, ← Pi.single_add]
        congr 3
        ring
      have hr : x j ^ (D : ℤ) = x j ^ (-(D : ℤ)) +
          -u * ∑ i, (e i j : ℂ) * σ (c i) * w337575 x (e i) := by
        rw [← hrel j]
        ring
      rw [hP, hM, hr]
      simp only [w878622 hx, map_mul, map_neg, map_intCast, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [w508574]
      have hj : v hd.choose < -(D : ℤ) := hd.choose_spec
      generalize hd.choose = j at hj ⊢
      have w137697 := w245594 D hD1 v j hj
      have w910240 := fun i => w033845 D D₀ hD v (e i) j hj (he i)
      rw [ih _ (lt_of_lt_of_le w137697 w865778)]
      have w114966 := fun i => ih _ (lt_of_lt_of_le (w910240 i) w865778)
      simp only [w114966]
      have hP : w337575 x v =
          w337575 x (v + Pi.single j (D : ℤ)) * x j ^ (-(D : ℤ)) := by
        rw [← w207509 x j, ← w878622 hx, add_assoc, ← Pi.single_add]
        simp
      have hM : w337575 x (v + Pi.single j (2 * D : ℤ)) =
          w337575 x (v + Pi.single j (D : ℤ)) * x j ^ (D : ℤ) := by
        rw [← w207509 x j, ← w878622 hx, add_assoc, ← Pi.single_add]
        congr 3
        ring
      have hr : x j ^ (-(D : ℤ)) = x j ^ (D : ℤ) +
          u * ∑ i, (e i j : ℂ) * σ (c i) * w337575 x (e i) := by
        have := hrel j
        linear_combination -this
      rw [hP, hM, hr]
      simp only [w878622 hx, map_mul, map_intCast, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · exfalso
      apply w660186
      intro j
      constructor
      · by_contra h
        exact hd ⟨j, by omega⟩
      · by_contra h
        exact hu ⟨j, by omega⟩

private theorem w867753 {R : Type} [CommRing R] {m : ℕ} (n : ℕ) (P : R[X])
    (Q : Fin m → R[X]) (a : Fin m → R) (hP : P.natDegree ≤ n) (hQ : ∀ i, (Q i).natDegree ≤ n) :
    (P + ∑ i, C (a i) * X * Q i).natDegree ≤ n + 1 := by
  refine (natDegree_add_le _ _).trans (max_le (hP.trans (Nat.le_succ n)) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
  have h1 : (C (a i) * X : R[X]).natDegree ≤ 1 :=
    natDegree_mul_le.trans (by simp [natDegree_X_le])
  have h2 := hQ i
  omega

private theorem w806317 {R : Type} [CommRing R] {s m : ℕ} (D : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)), (w878257 D c e n v b).natDegree ≤ n := by
  intro n
  induction n with
  | zero => intro v b; simp [w878257]
  | succ n ih =>
    intro v b
    rw [w878257]
    split_ifs with w660186 hu hd
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · exact w867753 n _ _ _ (ih _ _) fun i => ih _ _
    · exact w867753 n _ _ _ (ih _ _) fun i => ih _ _
    · simp


def w906295 {R : Type} [CommRing R] {s m : ℕ} (D₀ : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) :
    Matrix (Fin s → Fin (2 * w518697 s D₀)) (Fin s → Fin (2 * w518697 s D₀)) R[X] :=
  fun a b => ∑ i, C (c i) * w878257 (w518697 s D₀) c e (w958964 s D₀)
    (w484003 (w518697 s D₀) a + e i) b

theorem w146408 {R : Type} [CommRing R] {s m : ℕ} (D₀ : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) (a b : Fin s → Fin (2 * w518697 s D₀)) :
    (w906295 D₀ c e a b).natDegree ≤ w958964 s D₀ :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    (natDegree_C_mul_le _ _).trans (w806317 _ _ _ _ _ _)

theorem w256283 {R : Type} [CommRing R] {s m : ℕ} (D₀ : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀) (σ : R →+* ℂ) (u : ℂ) (x : Fin s → ℂ)
    (hx : ∀ j, x j ≠ 0)
    (hrel : ∀ j, x j ^ (w518697 s D₀ : ℤ) - x j ^ (-(w518697 s D₀ : ℤ)) =
      -u * ∑ i, (e i j : ℂ) * σ (c i) * w337575 x (e i))
    (a : Fin s → Fin (2 * w518697 s D₀)) :
    ∑ b, (w906295 D₀ c e a b).eval₂ σ u * w337575 x (w484003 (w518697 s D₀) b) =
      w964535 (fun i => σ (c i)) e x * w337575 x (w484003 (w518697 s D₀) a) := by
  have hD : ((w518697 s D₀ : ℕ) : ℤ) = 2 * s * D₀ + 1 := by simp [w518697]
  simp only [w906295, eval₂_finsetSum, eval₂_mul, eval₂_C, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  have hi : ∀ i, ∑ b, (w878257 (w518697 s D₀) c e (w958964 s D₀)
      (w484003 (w518697 s D₀) a + e i) b).eval₂ σ u *
        w337575 x (w484003 (w518697 s D₀) b) =
      w337575 x (w484003 (w518697 s D₀) a + e i) := fun i =>
    w115553 (w518697 s D₀) D₀ hD σ c e he u x hx hrel _ _
      (w739671 D₀ a (e i) (he i))
  simp only [hi]
  unfold w964535
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [w878622 hx]; ring

theorem w055413 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {s m : ℕ} (D : ℕ)
    (c : Fin m → R) (e : Fin m → Fin s → ℤ) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)),
      (w878257 D c e n v b).map f = w878257 D (fun i => f (c i)) e n v b := by
  intro n
  induction n with
  | zero => intro v b; simp [w878257]
  | succ n ih =>
    intro v b
    rw [w878257, w878257]
    split_ifs with w660186 hu hd
    · rw [Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
    · rw [Polynomial.map_add, Polynomial.map_sum, ih]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ih]
      simp
    · rw [Polynomial.map_add, Polynomial.map_sum, ih]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ih]
      simp
    · simp

theorem w625298 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {s m : ℕ} (D₀ : ℕ)
    (c : Fin m → R) (e : Fin m → Fin s → ℤ) :
    (w906295 D₀ c e).map (Polynomial.map f) = w906295 D₀ (fun i => f (c i)) e := by
  ext a b : 1
  simp only [Matrix.map_apply, w906295, Polynomial.map_sum, Polynomial.map_mul, map_C,
    w055413]

end w439130.v447140.v204334
