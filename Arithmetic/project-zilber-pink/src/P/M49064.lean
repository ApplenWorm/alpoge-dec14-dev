import Mathlib
import P.M76825
import P.M51130

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.E.w512765

open w099071

noncomputable section

theorem w974537 {g : Matrix (Fin 2) (Fin 2) ℤ} {N : ℕ} (hg : w099071.J.v785893 g)
    (hd : g.det = (N : ℤ)) (h2 : 2 ≤ N) : w099071.H.w358128 g := by
  rintro ⟨m, rfl⟩
  have hu : IsUnit m := hg m (fun a b => by
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs <;> simp)
  have w557112 : (Matrix.scalar (Fin 2) m).det = m * m := by
    rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two]
  rw [w557112] at hd
  rcases Int.isUnit_iff.mp hu with rfl | rfl <;> omega

theorem w706960 (w513829 : w099071.J.w387937) {n : ℕ} (P : w558414 n) (i k i' k' : Fin n) (X : ℝ) {u : ℂ}
    (hu : u ∈ R) {N N' : ℕ} (hN : (N : ℝ) ≤ X) (hN' : (N' : ℝ) ≤ X)
    (hr : v667774 N (w289926 (P.β u)) i k) (hr' : v667774 N' (w289926 (P.β u)) i' k') :
    u ∈ w099071.H.w351570 P i k i' k' X := by
  have hc : ∀ m, P.β u m ∈ v017302 := fun m => w099071.P.w171634.w857373 P (w788328 hu) m
  obtain ⟨g, hg, hgd, hgm⟩ := w513829 N _ _ (hc i) (hc k) hr.1
  obtain ⟨g', hg', w291961, w271825⟩ := w513829 N' _ _ (hc i') (hc k') hr'.1
  refine ⟨hu, g, g', ?_, ?_, hgm, w271825, fun h => w974537 hg hgd (hr.2 h),
    fun h => w974537 hg' w291961 (hr'.2 h)⟩
  · rw [hgd]; push_cast; exact hN
  · rw [w291961]; push_cast; exact hN'

theorem w974585 {n : ℕ} (C : w569116 n) (i k i' k' : Fin n) (X : ℝ) :
    w602502 C i k i' k' X = w602502 C i' k' i k X := by
  ext x
  constructor
  · rintro ⟨hx, N, N', h1, h2, h3, h4⟩
    exact ⟨hx, N', N, h2, h1, h4, h3⟩
  · rintro ⟨hx, N, N', h1, h2, h3, h4⟩
    exact ⟨hx, N', N, h2, h1, h4, h3⟩

theorem w838237 {n : ℕ} (S : Finset (Fin n)) (i k i' k' : Fin n) :
    w099071.H.v195999 S i k i' k' = w099071.H.v195999 S i' k' i k := by
  unfold w099071.H.v195999
  congr 1
  ext a
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem w943286 (w460004 : w099071.P.w210908) (w513829 : w099071.J.w387937) (w314605 : w099071.H.w003379) {n : ℕ} (C : w569116 n)
    (i k i' k' v1 v2 : Fin n)
    (w418712 : ∀ P : w558414 n, Over P C → Indep P (w099071.H.v195999 C.S i k i' k'))
    (w360252 : v1 ∈ C.S) (hv1 : v1 = i ∨ v1 = k) (w599530 : v1 ≠ i') (w507646 : v1 ≠ k')
    (w416164 : v2 ∈ C.S) (w291978 : v2 = i' ∨ v2 = k') (ε : ℝ) (hε : 0 < ε) :
    ∃ C0 : ℝ, ∀ X : ℝ, 1 ≤ X →
      (w602502 C i k i' k' X).Finite ∧ ((w602502 C i k i' k' X).ncard : ℝ) ≤ C0 * X ^ ε := by
  classical
  obtain ⟨B, w351976, w027163, w105420, hV0, hcov⟩ := w460004 n C ⟨v1, w360252⟩
  have hH : ∀ β ∈ B, ∃ Cb : ℝ, ∀ X : ℝ, 1 ≤ X →
      (w099071.H.w351570 β i k i' k' X).Finite ∧
        ((w099071.H.w351570 β i k i' k' X).ncard : ℝ) ≤ Cb * X ^ ε := fun β hβ =>
    w314605 n β C.S i k i' k' v1 v2 (fun k₀ hk₀ => ((w027163 β hβ).2.1 k₀ hk₀).2)
      (w418712 β (w027163 β hβ)) w360252 hv1 w599530 w507646 w416164 w291978 ε hε
  choose! Cb w155199 using hH
  set s : Finset (w558414 n) := w351976.toFinset with hs
  refine ⟨(w105420.ncard : ℝ) + ∑ β ∈ s, max (Cb β) 0, fun X hX => ?_⟩
  set W : Set (Fin n → ℂ) :=
    w105420 ∪ ⋃ β ∈ s, (fun u => w289926 (β.β u)) '' w099071.H.w351570 β i k i' k' X with hW
  have hsub : w602502 C i k i' k' X ⊆ W := by
    rintro x ⟨hxV, N, N', hN, hN', hr, hr'⟩
    rcases hcov hxV with hx0 | hx
    · exact Or.inl hx0
    · right
      simp only [Set.mem_iUnion] at hx
      obtain ⟨β, hβ, z, ⟨u, hu, rfl⟩, rfl⟩ := hx
      exact Set.mem_biUnion (w351976.mem_toFinset.2 hβ) ⟨u, w706960 w513829 β i k i' k' X hu hN hN' hr hr', rfl⟩
  have w310884 : ∀ β ∈ s, ((fun u => w289926 (β.β u)) '' w099071.H.w351570 β i k i' k' X).Finite :=
    fun β hβ => ((w155199 β (w351976.mem_toFinset.1 hβ) X hX).1).image _
  have w383449 : (⋃ β ∈ s, (fun u => w289926 (β.β u)) '' w099071.H.w351570 β i k i' k' X).Finite :=
    Set.Finite.biUnion s.finite_toSet fun β hβ => w310884 β hβ
  have w833597 : W.Finite := hV0.union w383449
  refine ⟨w833597.subset hsub, ?_⟩
  have h1 : (w602502 C i k i' k' X).ncard ≤ W.ncard := Set.ncard_le_ncard hsub w833597
  have h2 : W.ncard ≤ w105420.ncard +
      (⋃ β ∈ s, (fun u => w289926 (β.β u)) '' w099071.H.w351570 β i k i' k' X).ncard :=
    Set.ncard_union_le _ _
  have h3 := Finset.set_ncard_biUnion_le s
    (fun β => (fun u => w289926 (β.β u)) '' w099071.H.w351570 β i k i' k' X)
  have h4 : ∀ β ∈ s, (((fun u => w289926 (β.β u)) '' w099071.H.w351570 β i k i' k' X).ncard : ℝ) ≤
      max (Cb β) 0 * X ^ ε := by
    intro β hβ
    have hb := w155199 β (w351976.mem_toFinset.1 hβ) X hX
    have hi : ((fun u => w289926 (β.β u)) '' w099071.H.w351570 β i k i' k' X).ncard ≤
        (w099071.H.w351570 β i k i' k' X).ncard := Set.ncard_image_le hb.1
    have hXe : 0 ≤ X ^ ε := Real.rpow_nonneg (by linarith) ε
    calc (((fun u => w289926 (β.β u)) '' w099071.H.w351570 β i k i' k' X).ncard : ℝ)
        ≤ (w099071.H.w351570 β i k i' k' X).ncard := by exact_mod_cast hi
      _ ≤ Cb β * X ^ ε := hb.2
      _ ≤ max (Cb β) 0 * X ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hXe
  have hX1 : (1 : ℝ) ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have h5 : ((w602502 C i k i' k' X).ncard : ℝ) ≤ (w105420.ncard : ℝ) +
      ∑ β ∈ s, (((fun u => w289926 (β.β u)) '' w099071.H.w351570 β i k i' k' X).ncard : ℝ) := by
    have := h1.trans (h2.trans (Nat.add_le_add_left h3 _))
    exact_mod_cast this
  calc ((w602502 C i k i' k' X).ncard : ℝ)
      ≤ (w105420.ncard : ℝ) +
        ∑ β ∈ s, (((fun u => w289926 (β.β u)) '' w099071.H.w351570 β i k i' k' X).ncard : ℝ) := h5
    _ ≤ (w105420.ncard : ℝ) * X ^ ε + ∑ β ∈ s, max (Cb β) 0 * X ^ ε := by
        gcongr with β hβ
        · exact le_mul_of_one_le_right (Nat.cast_nonneg _) hX1
        · exact h4 β hβ
    _ = ((w105420.ncard : ℝ) + ∑ β ∈ s, max (Cb β) 0) * X ^ ε := by
        rw [add_mul, Finset.sum_mul]

theorem w469304 (w878361 : w099071.J.w935334) {n : ℕ} (C : w569116 n) (T : Fin n → Prop)
    (w624850 : ∀ a, T a → a ∉ C.S → ¬ w974330 (C.c a))
    (w126389 : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ w528275 N (C.c a) (C.c b))
    {x : Fin n → ℂ} (hx : x ∈ C.V) {a b : Fin n} (ha : T a) (hb : T b) (haS : a ∉ C.S)
    (w418262 : b ∉ C.S) {M : ℕ} (hr : v667774 M x a b) : False := by
  have hxa : x a = C.c a := C.const a haS x hx
  have hxb : x b = C.c b := C.const b w418262 x hx
  have hm := hr.1
  rw [hxa, hxb] at hm
  by_cases hab : a = b
  · subst hab
    exact w624850 a ha haS ((w878361 _).2 ⟨M, hr.2 rfl, hm⟩)
  · exact w126389 a b ha hb haS w418262 hab M hm

theorem v537254 (w380577 : w099071.J.w684487) (w878361 : w099071.J.w935334) {n : ℕ} (C : w569116 n) (T : Fin n → Prop)
    (w624850 : ∀ a, T a → a ∉ C.S → ¬ w974330 (C.c a))
    (w126389 : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ w528275 N (C.c a) (C.c b))
    (i k i' k' : Fin n) (hTi : T i) (w630199 : T k) (w632190 : T i') (w895362 : T k')
    {x : Fin n → ℂ} (hx : x ∈ C.V) {N N' : ℕ} (hr : v667774 N x i k) (hr' : v667774 N' x i' k')
    (a v : Fin n) (ha : a = i ∨ a = k) (w350689 : a ≠ i') (w158765 : a ≠ k') (haS : a ∉ C.S)
    (w651042 : v ∈ C.S) (w573381 : v = i ∨ v = k) (hv' : v = i' ∨ v = k')
    (w266882 : ∀ w ∈ C.S, (w = i' ∨ w = k') → (w = i ∨ w = k)) : False := by
  have w553500 : T a := by rcases ha with rfl | rfl <;> assumption
  have hav : a ≠ v := fun h => haS (h ▸ w651042)
  have hva : w528275 N (x v) (x a) := by
    rcases ha with rfl | rfl <;> rcases w573381 with rfl | rfl
    · exact absurd rfl hav
    · exact w380577.1 _ _ _ hr.1
    · exact hr.1
    · exact absurd rfl hav
  obtain ⟨a', ha', w544177, hrefl⟩ : ∃ a', (a' = i' ∨ a' = k') ∧ w528275 N' (x v) (x a') ∧
      (v = a' → 2 ≤ N') := by
    rcases hv' with rfl | rfl
    · exact ⟨k', Or.inr rfl, hr'.1, hr'.2⟩
    · exact ⟨i', Or.inl rfl, w380577.1 _ _ _ hr'.1, fun h => hr'.2 h.symm⟩
  have w418285 : T a' := by rcases ha' with rfl | rfl <;> assumption
  have hxa : x a = C.c a := C.const a haS x hx
  by_cases w920957 : v = a'
  · have w672386 : w974330 (x v) := (w878361 _).2 ⟨N', hrefl w920957, by rw [w920957] at w544177 ⊢; exact w544177⟩
    have w863633 : w974330 (x a) := (w380577.2.2 _ _ _ hva).1 w672386
    rw [hxa] at w863633
    exact w624850 a w553500 haS w863633
  · have w547128 : a' ∉ C.S := by
      intro h
      have h1 := w266882 a' h ha'
      have : a' = a := by
        simp only [Fin.ext_iff] at *
        omega
      rw [this] at ha'
      rcases ha' with h | h
      · exact w350689 h
      · exact w158765 h
    have w988971 : a ≠ a' := by
      intro h
      rw [← h] at ha'
      rcases ha' with h | h
      · exact w350689 h
      · exact w158765 h
    obtain ⟨K, hK⟩ := w380577.2.1 _ _ _ _ _ (w380577.1 _ _ _ hva) w544177
    have w322756 : x a' = C.c a' := C.const a' w547128 x hx
    rw [hxa, w322756] at hK
    exact w126389 a a' w553500 w418285 haS w547128 w988971 K hK

theorem w092724 (w380577 : w099071.J.w684487) (w878361 : w099071.J.w935334) {n : ℕ} (C : w569116 n) (T : Fin n → Prop)
    (w624850 : ∀ a, T a → a ∉ C.S → ¬ w974330 (C.c a))
    (w126389 : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ w528275 N (C.c a) (C.c b))
    (i k i' k' : Fin n) (hTi : T i) (w630199 : T k) (w632190 : T i') (w895362 : T k')
    (w713276 : s(i, k) ≠ s(i', k'))
    (h1 : ¬ ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧
      v2 ∈ C.S ∧ (v2 = i' ∨ v2 = k'))
    (h2 : ¬ ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i' ∨ v1 = k') ∧ v1 ≠ i ∧ v1 ≠ k ∧
      v2 ∈ C.S ∧ (v2 = i ∨ v2 = k))
    {x : Fin n → ℂ} (hx : x ∈ C.V) {N N' : ℕ} (hr : v667774 N x i k) (hr' : v667774 N' x i' k') :
    False := by
  by_cases hA : ∃ v, v ∈ C.S ∧ (v = i ∨ v = k)
  swap
  · have hi : i ∉ C.S := fun h => hA ⟨i, h, Or.inl rfl⟩
    have hk : k ∉ C.S := fun h => hA ⟨k, h, Or.inr rfl⟩
    exact w469304 w878361 C T w624850 w126389 hx hTi w630199 hi hk hr
  by_cases hB : ∃ v, v ∈ C.S ∧ (v = i' ∨ v = k')
  swap
  · have hi : i' ∉ C.S := fun h => hB ⟨i', h, Or.inl rfl⟩
    have hk : k' ∉ C.S := fun h => hB ⟨k', h, Or.inr rfl⟩
    exact w469304 w878361 C T w624850 w126389 hx w632190 w895362 hi hk hr'
  obtain ⟨v, w651042, w573381⟩ := hA
  obtain ⟨w, w945463, hw⟩ := hB
  have w319936 : ∀ u ∈ C.S, (u = i ∨ u = k) → (u = i' ∨ u = k') := by
    intro u hu hu'
    by_contra hc
    exact h1 ⟨u, w, hu, hu', fun e => hc (Or.inl e), fun e => hc (Or.inr e), w945463, hw⟩
  have w184867 : ∀ u ∈ C.S, (u = i' ∨ u = k') → (u = i ∨ u = k) := by
    intro u hu hu'
    by_contra hc
    exact h2 ⟨u, v, hu, hu', fun e => hc (Or.inl e), fun e => hc (Or.inr e), w651042, w573381⟩
  have four : ¬ ((i = i' ∨ i = k') ∧ (k = i' ∨ k = k') ∧ (i' = i ∨ i' = k) ∧
      (k' = i ∨ k' = k)) := by
    intro h
    apply w713276
    rw [Sym2.eq_iff]
    simp only [Fin.ext_iff] at h ⊢
    omega
  by_cases c1 : i = i' ∨ i = k'
  · by_cases c2 : k = i' ∨ k = k'
    · by_cases w915672 : i' = i ∨ i' = k
      · by_cases w905775 : k' = i ∨ k' = k
        · exact four ⟨c1, c2, w915672, w905775⟩
        · replace w905775 := not_or.1 w905775
          have hS : k' ∉ C.S := fun h => by
            rcases w184867 k' h (Or.inr rfl) with h' | h'
            · exact w905775.1 h'
            · exact w905775.2 h'
          exact v537254 w380577 w878361 C T w624850 w126389 i' k' i k w632190 w895362 hTi w630199 hx hr' hr k' w
            (Or.inr rfl) w905775.1 w905775.2 hS w945463 hw (w184867 w w945463 hw) w319936
      · replace w915672 := not_or.1 w915672
        have hS : i' ∉ C.S := fun h => by
          rcases w184867 i' h (Or.inl rfl) with h' | h'
          · exact w915672.1 h'
          · exact w915672.2 h'
        exact v537254 w380577 w878361 C T w624850 w126389 i' k' i k w632190 w895362 hTi w630199 hx hr' hr i' w
          (Or.inl rfl) w915672.1 w915672.2 hS w945463 hw (w184867 w w945463 hw) w319936
    · replace c2 := not_or.1 c2
      have hS : k ∉ C.S := fun h => by
        rcases w319936 k h (Or.inr rfl) with h' | h'
        · exact c2.1 h'
        · exact c2.2 h'
      exact v537254 w380577 w878361 C T w624850 w126389 i k i' k' hTi w630199 w632190 w895362 hx hr hr' k v
        (Or.inr rfl) c2.1 c2.2 hS w651042 w573381 (w319936 v w651042 w573381) w184867
  · replace c1 := not_or.1 c1
    have hS : i ∉ C.S := fun h => by
      rcases w319936 i h (Or.inl rfl) with h' | h'
      · exact c1.1 h'
      · exact c1.2 h'
    exact v537254 w380577 w878361 C T w624850 w126389 i k i' k' hTi w630199 w632190 w895362 hx hr hr' i v
      (Or.inl rfl) c1.1 c1.2 hS w651042 w573381 (w319936 v w651042 w573381) w184867

end

end w099071.E.w512765

namespace w099071.E

open w099071

theorem w234956 : w575447 := by
  intro w460004 w784426 w956486 w504551 w314605 n C i k i' k' w713276 w418712 w624850 w126389 ε hε
  classical
  let T : Fin n → Prop := fun a => a = i ∨ a = k ∨ a = i' ∨ a = k'
  have hT : ∀ a, T a → a ∈ ({i, k, i', k'} : Finset (Fin n)) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have w875768 : ∀ a, T a → a ∉ C.S → ¬ w974330 (C.c a) := fun a ha haS => w624850 a (hT a ha) haS
  have w471994 : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ,
      ¬ w528275 N (C.c a) (C.c b) := fun a b ha hb haS w418262 hab =>
    w126389 a (hT a ha) b (hT b hb) haS w418262 hab
  have hTi : T i := Or.inl rfl
  have w630199 : T k := Or.inr (Or.inl rfl)
  have w632190 : T i' := Or.inr (Or.inr (Or.inl rfl))
  have w895362 : T k' := Or.inr (Or.inr (Or.inr rfl))
  by_cases h1 : ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧
      v2 ∈ C.S ∧ (v2 = i' ∨ v2 = k')
  · obtain ⟨v1, v2, a1, a2, a3, w560602, w531508, w142267⟩ := h1
    exact w512765.w943286 w460004 w784426.2 w314605 C i k i' k' v1 v2 w418712 a1 a2 a3 w560602 w531508 w142267 ε hε
  by_cases h2 : ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i' ∨ v1 = k') ∧ v1 ≠ i ∧ v1 ≠ k ∧
      v2 ∈ C.S ∧ (v2 = i ∨ v2 = k)
  · obtain ⟨v1, v2, a1, a2, a3, w560602, w531508, w142267⟩ := h2
    have w520289 : ∀ P : w558414 n, Over P C → Indep P (w099071.H.v195999 C.S i' k' i k) := fun P hP => by
      rw [← w512765.w838237]
      exact w418712 P hP
    obtain ⟨C0, w819175⟩ :=
      w512765.w943286 w460004 w784426.2 w314605 C i' k' i k v1 v2 w520289 a1 a2 a3 w560602 w531508 w142267 ε hε
    refine ⟨C0, fun X hX => ?_⟩
    rw [w512765.w974585]
    exact w819175 X hX
  have hempty : ∀ X : ℝ, w602502 C i k i' k' X = ∅ := by
    intro X
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx, N, N', -, -, hr, hr'⟩
    exact w512765.w092724 w956486 w504551.2.1 C T w875768 w471994 i k i' k' hTi w630199 w632190 w895362 w713276 h1 h2
      hx hr hr'
  refine ⟨0, fun X _ => ?_⟩
  rw [hempty X]
  simp

end w099071.E
