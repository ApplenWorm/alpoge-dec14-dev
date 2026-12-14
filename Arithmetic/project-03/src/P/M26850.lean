module
public import P.M26121
public import P.M07896
public import P.M12819
public import P.M52950

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open Polynomial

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

private def w878257 {K : Type} [Field K] {s m : ℕ} (D : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ) : ℕ → (Fin s → ℤ) → (Fin s → Fin (2 * D)) → K[X]
  | 0, _ => 0
  | n + 1, v =>
    if w573381 : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D then Pi.single (w230262 D v w573381) 1
    else if hu : ∃ j, (D : ℤ) ≤ v j then fun b =>
      w878257 D c e n (v + Pi.single hu.choose (-(2 * D : ℤ))) b +
        ∑ i, C (-(e i hu.choose : K) * c i) * X *
          w878257 D c e n (v + Pi.single hu.choose (-(D : ℤ)) + e i) b
    else if hd : ∃ j, v j < -(D : ℤ) then fun b =>
      w878257 D c e n (v + Pi.single hd.choose (2 * D : ℤ)) b +
        ∑ i, C ((e i hd.choose : K) * c i) * X *
          w878257 D c e n (v + Pi.single hd.choose (D : ℤ) + e i) b
    else 0

private theorem w508574 {K : Type} [Field K] {m : ℕ} {β : Type} [Fintype β]
    (σ : K →+* ℂ) (u : ℂ) (P : β → K[X]) (Q : Fin m → β → K[X]) (a : Fin m → K) (y : β → ℂ) :
    ∑ b, (P b + ∑ i, C (a i) * X * Q i b).eval₂ σ u * y b =
      ∑ b, (P b).eval₂ σ u * y b + ∑ i, σ (a i) * u * ∑ b, (Q i b).eval₂ σ u * y b := by
  simp only [eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

private theorem w115553 {K : Type} [Field K] {s m : ℕ} (D D₀ : ℕ)
    (hD : (D : ℤ) = 2 * s * D₀ + 1) (σ : K →+* ℂ) (c : Fin m → K) (e : Fin m → Fin s → ℤ)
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

private theorem w867753 {K : Type} [Field K] {m : ℕ} (n : ℕ) (P : K[X])
    (Q : Fin m → K[X]) (a : Fin m → K) (hP : P.natDegree ≤ n) (hQ : ∀ i, (Q i).natDegree ≤ n) :
    (P + ∑ i, C (a i) * X * Q i).natDegree ≤ n + 1 := by
  refine (natDegree_add_le _ _).trans (max_le (hP.trans (Nat.le_succ n)) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
  have h1 : (C (a i) * X : K[X]).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  have h2 := hQ i
  omega

private theorem w806317 {K : Type} [Field K] {s m : ℕ} (D : ℕ) (c : Fin m → K)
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

private theorem w514959 {K : Type} [Field K] [NumberField K] : w321066 (0 : K) ≤ 0 := by
  have := (w317386 K).1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem w378951 {K : Type} [Field K] [NumberField K] : w321066 (1 : K) ≤ 0 := by
  have := (w317386 K).2.1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem w331414 {K : Type} [Field K] [NumberField K] (z : ℤ) (D₀ : ℕ)
    (hz : |z| ≤ D₀) (y : K) : w321066 ((z : K) * y) ≤ D₀ + w321066 y := by
  have h0 := ((w930033 w070094) K (z : K) y).1
  have h1 := (w317386 K).2.2.2.1 z
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |(z : ℝ)| + 1)
  have h3 : |(z : ℝ)| ≤ D₀ := by exact_mod_cast hz
  linarith

private theorem w677842 : Real.log 2 ≤ 1 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

private theorem w245283 {K : Type} [Field K] [NumberField K] {m : ℕ} (P : K[X])
    (Q : Fin m → K[X]) (a : Fin m → K) (F A : ℝ) (hF : 0 ≤ F) (hA : 0 ≤ A)
    (hP : ∀ l, w321066 (P.coeff l) ≤ F) (hQ : ∀ i l, w321066 ((Q i).coeff l) ≤ F)
    (ha : ∀ i, w321066 (a i) ≤ A) (l : ℕ) :
    w321066 ((P + ∑ i, C (a i) * X * Q i).coeff l) ≤ (m + 1) * (F + A + 1) := by
  have hmul := fun y z : K => (w930033 w070094) K y z
  have w056727 : ∀ i, w321066 ((X * Q i).coeff l) ≤ F := fun i => by
    cases l with
    | zero => rw [coeff_X_mul_zero]; exact w514959.trans hF
    | succ l => rw [coeff_X_mul]; exact hQ i l
  have w220495 : ∀ i, w321066 (a i * (X * Q i).coeff l) ≤ A + F := fun i =>
    (hmul _ _).1.trans (add_le_add (ha i) (w056727 i))
  have hsum := (w317386 K).1 (Fin m) Finset.univ
    (fun i => a i * (X * Q i).coeff l)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hcoeff : (P + ∑ i, C (a i) * X * Q i).coeff l =
      P.coeff l + ∑ i, a i * (X * Q i).coeff l := by
    simp only [coeff_add, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [hcoeff]
  have h1 := (hmul (P.coeff l) (∑ i, a i * (X * Q i).coeff l)).2
  have h2 : ∑ i, w321066 (a i * (X * Q i).coeff l) ≤ m * (A + F) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => w220495 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have w463900 := w677842
  have h3 : (m : ℝ) * Real.log 2 ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg m) w677842
  have h4 := hP l
  nlinarith

private theorem w583360 {K : Type} [Field K] [NumberField K] {s m : ℕ}
    (D D₀ h : ℕ) (c : Fin m → K) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (hc : ∀ i, w321066 (c i) ≤ h) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)) (l : ℕ),
      w321066 ((w878257 D c e n v b).coeff l) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by
  intro n
  induction n with
  | zero => intro v b l; simpa [w878257] using w514959
  | succ n ih =>
    intro v b l
    have hF : (0 : ℝ) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by positivity
    have hB : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by positivity
    have w424931 : ((m : ℝ) + 1) * (n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) + (D₀ + h) + 1) ≤
        ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by
      have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ n :=
        one_le_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      have h2 : (0 : ℝ) ≤ (h : ℝ) + D₀ + 1 := by positivity
      have h3 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      push_cast
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg h3 h2)]
    rw [w878257]
    split_ifs with w660186 hu hd
    · rw [Pi.single_apply]
      split_ifs
      · rw [coeff_one]
        split_ifs
        · exact w378951.trans hB
        · exact w514959.trans hB
      · rw [coeff_zero]
        exact w514959.trans hB
    · refine (w245283 _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans w424931
      have := w331414 (-e i hu.choose) D₀ (by rw [abs_neg]; exact he _ _) (c i)
      push_cast at this
      linarith [hc i]
    · refine (w245283 _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans w424931
      have := w331414 (e i hd.choose) D₀ (he _ _) (c i)
      linarith [hc i]
    · rw [Pi.zero_apply, coeff_zero]
      exact w514959.trans hB

theorem w557068 : w651625 := by
  intro K _ _ σ s m D₀ h c e he hc
  have hD : ((w518697 s D₀ : ℕ) : ℤ) = 2 * s * D₀ + 1 := by simp [w518697]
  refine ⟨fun a b => ∑ i, C (c i) * w878257 (w518697 s D₀) c e (w958964 s D₀)
    (w484003 (w518697 s D₀) a + e i) b, ?_, ?_, ?_⟩
  · intro a b
    exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le _ _).trans (w806317 _ _ _ _ _ _)
  · intro a b l
    have hR := w583360 (w518697 s D₀) D₀ h c e he hc (w958964 s D₀)
    simp only [finsetSum_coeff, coeff_C_mul]
    have w220495 : ∀ i, w321066 (c i * (w878257 (w518697 s D₀) c e (w958964 s D₀)
        (w484003 (w518697 s D₀) a + e i) b).coeff l) ≤
        h + w958964 s D₀ * ((m : ℝ) + 1) ^ w958964 s D₀ * (h + D₀ + 1) :=
      fun i => ((w930033 w070094) K _ _).1.trans
        (add_le_add (hc i) (hR _ _ _))
    have hsum := (w317386 K).1 (Fin m) Finset.univ (fun i => c i *
      (w878257 (w518697 s D₀) c e (w958964 s D₀)
        (w484003 (w518697 s D₀) a + e i) b).coeff l)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => w220495 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : (m : ℝ) * Real.log 2 ≤ m :=
      mul_le_of_le_one_right (Nat.cast_nonneg m) w677842
    have hP : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ w958964 s D₀ := by positivity
    have w660186 : (h : ℝ) + w958964 s D₀ * ((m : ℝ) + 1) ^ w958964 s D₀ * (h + D₀ + 1)
        + 1 ≤ ((m : ℝ) + 1) ^ w958964 s D₀ * (w958964 s D₀ * (h + D₀ + 1) + 1)
          + h + 1 := by nlinarith
    have hout := mul_le_mul_of_nonneg_left w660186 (Nat.cast_nonneg (α := ℝ) m)
    unfold w084524
    push_cast
    nlinarith
  · intro u x hx hrel a
    simp only [eval_map, eval₂_finsetSum, eval₂_mul, eval₂_C, Finset.sum_mul]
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

end w439130.v447140.v804606
