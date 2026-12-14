module
public import P.M39853
public import P.M38416
public import P.M22641
public import P.M58749

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w925054
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n r : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

theorem w128394 (x y : W.M.F) :
    w628217.w220534 (w143928.v254319 (w702044 p) p) (x ⊞₂ y) = w628217.w220534 (w143928.v254319 (w702044 p) p) x ⊞₂ w628217.w220534 (w143928.v254319 (w702044 p) p) y := by
  refine w628217.w028829 _ _ fun s => ?_
  rw [w628217.w714518, w628217.w649441]
  · rw [w628217.w714518, w628217.w714518]
  · rw [w628217.w714518, w628217.w714518, w628217.w528445]

theorem w727559 (x y : W.M.F) :
    dist (w628217.w220534 (w143928.v254319 (w702044 p) p) x) (w628217.w220534 (w143928.v254319 (w702044 p) p) y) = dist x y := by
  have hn : ∀ z : W.M.F, w225675 (w628217.w220534 (w143928.v254319 (w702044 p) p) z) = w225675 z := fun z => by
    rw [← w628217.w528274 (ξ := w628217.w220534 (w143928.v254319 (w702044 p) p) z) (s := OnePoint.infty), w628217.w714518]
  have h := v758105 (w628217.w220534 (w143928.v254319 (w702044 p) p) x) (w628217.w220534 (w143928.v254319 (w702044 p) p) y)
  rw [hn, hn, w628217.w528445, ← v758105 x y] at h
  calc dist (w628217.w220534 (w143928.v254319 (w702044 p) p) x) (w628217.w220534 (w143928.v254319 (w702044 p) p) y)
      = √(dist (w628217.w220534 (w143928.v254319 (w702044 p) p) x) (w628217.w220534 (w143928.v254319 (w702044 p) p) y) ^ 2) :=
        (Real.sqrt_sq dist_nonneg).symm
    _ = √(dist x y ^ 2) := by rw [h]
    _ = dist x y := Real.sqrt_sq dist_nonneg

theorem w513683 : w628217.w220534 (w143928.v254319 (w702044 p) p) (0 : W.M.F) = 0 := by
  have h := w628217.w591086 (Λ := w143928.v254319 (w702044 p) p) (z := (0 : W.M.F)) 0
  simpa using h

theorem w008404 (X X' Y Y' : W.M.F) :
    w530770 X Y - w530770 X' Y' ≤ dist X X' * w225675 Y + w225675 X' * dist Y Y' := by
  have h1 := w366186 Y X X'
  have h2 := w366186 X' Y Y'
  rw [w044525 Y X, w044525 Y X'] at h1
  have h3 := (abs_le.1 h1).2
  have h4 := (abs_le.1 h2).2
  linarith

theorem w618053 {α : Type} (m : List α) (x : α → W.M.F) (ξ : w250134 p W.M) :
    (m.map fun k => w530770 (w628217.w220534 (w143928.v254319 (w702044 p) p) (x k)) ξ).sum ≤
      w530770 (w628217.w220534 (w143928.v254319 (w702044 p) p) ((m.map x).foldr (· ⊞₂ ·) 0)) ξ := by
  induction m with
  | nil => simp [w513683]
  | cons a m ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [w128394]
    have h := w828581 ξ (w628217.w220534 (w143928.v254319 (w702044 p) p) (x a))
      (w628217.w220534 (w143928.v254319 (w702044 p) p) ((m.map x).foldr (· ⊞₂ ·) 0))
    rw [w044525 ξ, w044525 ξ, w044525 ξ] at h
    linarith

theorem w136895 (hW : w883580.w356041) (hn : 1 ≤ n) (w512847 : w369767 Z) {σ : w228079 r}
    (hσ : w192414 n σ) (w097013 : w948984 p σ) {J : Type} [Fintype J] (y : J → w228079 r) (hy : ∀ j, w192414 n (y j))
    {δ : ℝ} (hδ : 0 < δ) : Nonempty (w311222 S n σ Z y δ) := by
  classical
  have hloc : Loc Z := w512847.1
  have w254702 : ∀ {b : w228079 r}, w192414 n b → ∀ v w : v617641, w225675 (w497057 S n b Z v) = w225675 (w497057 S n b Z w) := by
    intro b hb v w
    have h1 := w157749 S hb hb w512847 v
    have h2 := w157749 S hb hb w512847 w
    rw [w206583] at h1 h2
    have h3 := h1.trans h2.symm
    calc w225675 (w497057 S n b Z v) = √(w225675 (w497057 S n b Z v) ^ 2) := (Real.sqrt_sq (w603083 _)).symm
      _ = √(w225675 (w497057 S n b Z w) ^ 2) := by rw [h3]
      _ = w225675 (w497057 S n b Z w) := Real.sqrt_sq (w603083 _)
  have w928440 : w192414 n (σ ∘ Fin.rev) := fun i => hσ (Fin.rev i)
  set w398977 : ℝ := w225675 (w497057 S n σ Z none) with w117268
  set w858438 : ℝ := w225675 (w497057 S n (σ ∘ Fin.rev) Z none) with w583792
  set w623803 : ℝ := ∑ j, w225675 (w497057 S n (y j) Z none) with w771466
  have w479036 : 0 ≤ w398977 := w603083 _
  have w394291 : 0 ≤ w858438 := w603083 _
  have w889664 : 0 ≤ w623803 := Finset.sum_nonneg fun j _ => w603083 _
  have hny : ∀ j (v : v617641), w225675 (w497057 S n (y j) Z v) ≤ w623803 := fun j v => by
    rw [w254702 (hy j) v none]
    exact Finset.single_le_sum (f := fun j => w225675 (w497057 S n (y j) Z none)) (fun j _ => w603083 _)
      (Finset.mem_univ j)
  obtain ⟨w809602, w681239, w691230⟩ := w289589 p n r
  obtain ⟨w227138, w010415, w243701⟩ := w853422 p n r
  set M : ℝ := w809602 + w227138 + 2 * w398977 + w858438 + 2 * w623803 + 4 with hM
  have w646646 : 0 < M := by rw [hM]; linarith
  set δ₀ : ℝ := min 1 ((δ / M) ^ 2) with hδ₀
  have w740712 : 0 < δ₀ := lt_min one_pos (pow_pos (div_pos hδ w646646) 2)
  set ε : ℝ := √δ₀ with hε
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have w316566 : ε ≤ 1 := by
    rw [hε, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (min_le_left _ _)
  have w247811 : ε * M ≤ δ := by
    have h : ε ≤ δ / M := by
      rw [hε]
      calc √δ₀ ≤ √((δ / M) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = δ / M := Real.sqrt_sq (div_pos hδ w646646).le
    calc ε * M ≤ δ / M * M := mul_le_mul_of_nonneg_right h w646646.le
      _ = δ := div_mul_cancel₀ _ w646646.ne'
  have w890153 : ∀ x, x ≤ M → ε * x ≤ δ := fun x hx => (mul_le_mul_of_nonneg_left hx hε0).trans w247811
  have w243958 : ε * ε ≤ ε := mul_le_of_le_one_right hε0 w316566
  let a : Option J → w228079 r := fun o => o.elim σ y
  have ha : ∀ o, w192414 n (a o) := by
    rintro (_ | j)
    · exact hσ
    · exact hy j
  obtain ⟨ι, hι, U, μ, hUp, w563258, -, hμU, happ⟩ := w435568 (p := p) hW a ha w740712
  have w262958 : ∀ k, MeasurableSet (U k) := fun k => (hUp k).1.measurableSet
  have hUI : ∀ k, U k ⊆ v383305 p := fun k => (hUp k).2.1
  have w590971 : ∀ k, μ k ∈ v383305 p := fun k => hUI k (hμU k)
  set cf : Option J → ι → Fin (r + 1) → ℕ → ℝ≥0 := fun o k => w112503 (a o) (μ k) with hcf
  have w251034 : ∀ o k, w228431 n (cf o k) := fun o k => w591011 (ha o) (μ k)
  set l : List ι := (Finset.univ : Finset ι).toList with hl
  have w354894 : l.Nodup := Finset.nodup_toList _
  have w979111 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k') := fun k _ k' _ h => w563258 h
  have w941848 : ∀ e : ι → Fin (r + 1) → ℕ → ℝ≥0, (∀ k, w228431 n (e k)) → w192414 n (w921867 l e U) := fun e he =>
    w282112 l (fun k _ => he k) (fun k _ => w262958 k) (fun k _ => hUI k)
  have w701971 : ∀ e : Fin (r + 1) → ℕ → ℝ≥0, w228431 n e → ∀ k, w192414 n (w908345 e (U k)) := fun e he k =>
    w786595 he (w262958 k) (hUI k)
  have w560031 : ∀ {β : Type} [AddCommMonoid β] (s : Finset ι) (f : ι → β),
      (s.toList.map f).sum = ∑ k ∈ s, f k := fun s f => by
    rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]
  have w168498 : ∀ (s : Finset ι) (f : ι → ℝ), (s.toList.map f).sum = ∑ k ∈ s, f k := fun s f => w560031 s f
  have w502324 : ∀ o, ∑ i, w883580.Cone.w521941 p n (a o i) (w921867 l (cf o) U i) ≤ δ₀ := fun o => by
    have h := happ o
    have e : ∀ i, w921867 l (cf o) U i = ∑ k, w908345 (cf o k) (U k) i := fun i => by
      show ((l.map fun k => w908345 (cf o k) (U k)).sum) i = _
      rw [hl, w560031, Finset.sum_apply]
    simp only [e]
    exact h
  have hdist : ∀ o (v : v617641), dist (w497057 S n (a o) Z v) (w497057 S n (w921867 l (cf o) U) Z v) ≤ ε := fun o v => by
    have h := w849652 S w512847 (ha o) (w941848 _ (w251034 o)) v
    calc dist (w497057 S n (a o) Z v) (w497057 S n (w921867 l (cf o) U) Z v)
        = √(dist (w497057 S n (a o) Z v) (w497057 S n (w921867 l (cf o) U) Z v) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ = √(∑ i, w883580.Cone.w521941 p n (a o i) (w921867 l (cf o) U i)) := by rw [h]
      _ ≤ ε := Real.sqrt_le_sqrt (w502324 o)
  have hdiag : ∀ e e' : ι → Fin (r + 1) → ℕ → ℝ≥0, (∀ k, w228431 n (e k)) → (∀ k, w228431 n (e' k)) →
      w183652 p n (w921867 l e U) (w921867 l e' U) = ∑ k, w183652 p n (w908345 (e k) (U k)) (w908345 (e' k) (U k)) := by
    intro e e' he w681963
    rw [w481181 l (fun k _ => he k) (fun k _ => w262958 k) (fun k _ => hUI k) (w941848 e' w681963), hl, w168498]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [w953755 l (fun k _ => w681963 k) (fun k _ => w262958 k) (fun k _ => hUI k) (w701971 _ (he k) k), hl,
      w168498]
    refine Finset.sum_eq_single k (fun k' _ hk' => w917297 (w563258 (Ne.symm hk')) _ _) (by simp)
  have w730263 : ∀ k, ∃ F : ℤ → (Fin (r + 1) → ℕ → ℝ≥0) → w250134 p W.M,
      (∀ v₀ c, w228431 n c → w769085 S n (U k) Z v₀ c (F v₀ c)) ∧
      ∀ v₀ c w641753 c', w228431 n c → w228431 n c' → w948984 p (w908345 c' (U k)) →
        w530770 (F v₀ c) (F w641753 c') = w183652 p n (w908345 c (U k)) (w908345 c' (U k)) := fun k => by
    obtain ⟨lam, ok⟩ := (hUp k).2.2
    exact w915471 S hW (hUp k).1 (hUI k) ok w512847 hn
  choose F w261015 hFi using w730263
  set c : ι → Fin (r + 1) → ℕ → ℝ≥0 := cf none with hc
  have w906234 : ∀ k, w948984 p (w908345 (c k) (U k)) := fun k => w660950 w097013 (w590971 k) (U k)
  set T : ι → w250134 p W.M := fun k => F k 0 (c k) with hT
  have w421401 : ∀ k, w769085 S n (U k) Z 0 (c k) (T k) := fun k => w261015 k 0 (c k) (w251034 none k)
  obtain ⟨hfin, w375690, hfix, w973840, w278946⟩ := w170238 S w512847 l w354894 (fun k _ => (hUp k).1) (fun k _ => hUI k)
    w979111 (fun k _ => w251034 none k) (fun k _ => w906234 k) (fun k _ => w421401 k)
  set η := w473946 l T with hη
  have w156758 : ∀ ξ : w250134 p W.M, ∑ k, w530770 ξ (T k) ≤ w530770 ξ η := fun ξ => by
    have h := w278946 ξ
    rwa [hl, w168498] at h
  have w735590 : ∀ k (u : W.M.F), w406324 u → 0 ≤ w530770 (w628217.w220534 _ u) (T k) := fun k => (w421401 k).pos
  have w117014 : ∀ u : W.M.F, w406324 u → 0 ≤ w530770 (w628217.w220534 _ u) η := fun u hu =>
    (Finset.sum_nonneg fun k _ => w735590 k u hu).trans (w156758 _)
  have w548040 : w225675 η ≤ w398977 + ε := by
    have h1 : dist (w497057 S n σ Z none) (w497057 S n (w921867 l c U) Z none) ≤ ε := hdist none none
    rw [← w628217.w528274 (ξ := η) (s := v617641.v749107 p none), w973840 none]
    have h2 := dist_triangle (w497057 S n (w921867 l c U) Z none) (w497057 S n σ Z none) 0
    have e1 : w225675 (w497057 S n (w921867 l c U) Z none) = dist (w497057 S n (w921867 l c U) Z none) 0 := rfl
    have e2 : w398977 = dist (w497057 S n σ Z none) 0 := rfl
    rw [dist_comm] at h1
    linarith
  have w167635 : ∀ (e : Fin (r + 1) → ℕ → ℝ≥0), w228431 n e → ∀ k (v : v617641), w406324 (w497057 S n (w908345 e (U k)) Z v) :=
    fun e he k v => (w119199 S (w701971 e he k) w512847 v).w982659 hloc
  have w018976 : ∀ (b b' : w228079 r), w192414 n b → w192414 n b' → ∀ j,
      w183652 p n (y j) b - w183652 p n (w921867 l (cf (some j)) U) b' ≤
        ε * w225675 (w497057 S n b Z none) + (w623803 + ε) * dist (w497057 S n b Z none) (w497057 S n b' Z none) := by
    intro b b' hb hb' j
    rw [← w157749 S (hy j) hb w512847 none, ← w157749 S (w941848 _ (w251034 (some j))) hb' w512847 none]
    have h1 := w008404 (w497057 S n (y j) Z none) (w497057 S n (w921867 l (cf (some j)) U) Z none)
      (w497057 S n b Z none) (w497057 S n b' Z none)
    have h2 : dist (w497057 S n (y j) Z none) (w497057 S n (w921867 l (cf (some j)) U) Z none) ≤ ε := hdist (some j) none
    have h3 : w225675 (w497057 S n (w921867 l (cf (some j)) U) Z none) ≤ w623803 + ε := by
      have h4 := dist_triangle (w497057 S n (w921867 l (cf (some j)) U) Z none) (w497057 S n (y j) Z none) 0
      have e1 : w225675 (w497057 S n (w921867 l (cf (some j)) U) Z none) =
          dist (w497057 S n (w921867 l (cf (some j)) U) Z none) 0 := rfl
      have e2 : w225675 (w497057 S n (y j) Z none) = dist (w497057 S n (y j) Z none) 0 := rfl
      rw [dist_comm] at h2
      linarith [hny j none]
    have h5 := mul_le_mul_of_nonneg_right h2 (w603083 (w497057 S n b Z none))
    have w911673 := mul_le_mul_of_nonneg_right h3 (dist_nonneg (x := w497057 S n b Z none) (y := w497057 S n b' Z none))
    linarith
  refine ⟨⟨η, hfin, hfix, ?_, w117014, ?_, ?_, ?_, ?_⟩⟩
  ·
    intro v
    have h1 : dist (w497057 S n σ Z v) (w497057 S n (w921867 l c U) Z v) ≤ ε := hdist none v
    have h2 : η.v892529 (v343061 (K := w702044 p) p (v.v500975 p)) = w497057 S n (w921867 l c U) Z v := w973840 v
    rw [h2, dist_comm]
    exact h1.trans ((le_mul_of_one_le_right hε0 (by rw [hM]; linarith)).trans w247811)
  ·
    intro B
    have h1 := w156758 (w628217.w220534 _ (B.v480196 W))
    have h2 : ∑ k, -w790473 p n (w908345 (c k) (U k)) ≤ ∑ k, w530770 (w628217.w220534 _ (B.v480196 W)) (T k) :=
      Finset.sum_le_sum fun k _ => (w421401 k).neg B
    have h3 : w790473 p n (w921867 l c U) = ∑ k, w790473 p n (w908345 (c k) (U k)) := by
      rw [w758778 l (fun k _ => w251034 none k) (fun k _ => w262958 k) (fun k _ => hUI k), hl, w168498]
    have h4 := w691230 (w921867 l c U) σ (w941848 _ (w251034 none)) hσ
    have h5 : √(∑ i, w883580.Cone.w521941 p n (σ i) (w921867 l c U i)) ≤ ε := Real.sqrt_le_sqrt (w502324 none)
    have w911673 := mul_le_mul_of_nonneg_left h5 w681239
    have h7 := w890153 w809602 (by rw [hM]; linarith)
    rw [Finset.sum_neg_distrib] at h2
    linarith
  ·
    have h1 : ∑ k, (T k).v201174 ≤ ∑ k, w852782 p n (w908345 (c k) (U k)) :=
      Finset.sum_le_sum fun k _ => (w421401 k).dg (w906234 k).1
    have h0 : (l.map fun k => (T k).v201174).sum = ∑ k, (T k).v201174 := by rw [hl, w168498]
    have h3 : w852782 p n (w921867 l c U) = ∑ k, w852782 p n (w908345 (c k) (U k)) := by
      rw [w481177 l (fun k _ => w251034 none k) (fun k _ => w262958 k) (fun k _ => hUI k), hl, w168498]
    have h4 := w243701 (w921867 l c U) σ (w941848 _ (w251034 none)) hσ
    have h5 : √(∑ i, w883580.Cone.w521941 p n (σ i) (w921867 l c U i)) ≤ ε := Real.sqrt_le_sqrt (w502324 none)
    have w911673 := mul_le_mul_of_nonneg_left h5 w010415
    have h7 := w890153 w227138 (by rw [hM]; linarith)
    rw [h0] at w375690
    linarith
  ·
    intro j w764736 v
    have w418463 : ∀ k, w518834 p (w908345 (cf (some j) k) (U k)) := fun k => w152075 w764736 (w590971 k) (U k)
    have w294601 : dist (w497057 S n (y j) Z v) (w497057 S n (w921867 l (cf (some j)) U) Z v) ≤ ε := hdist (some j) v
    have h1 : w530770 (w628217.w220534 _ (w497057 S n (w921867 l (cf (some j)) U) Z v)) η -
        w530770 (w628217.w220534 _ (w497057 S n (y j) Z v)) η ≤ w225675 η * ε := by
      have h := w366186 η (w628217.w220534 (w143928.v254319 (w702044 p) p) (w497057 S n (w921867 l (cf (some j)) U) Z v))
        (w628217.w220534 (w143928.v254319 (w702044 p) p) (w497057 S n (y j) Z v))
      rw [w727559, w044525 η, w044525 η, dist_comm] at h
      have h' := (abs_le.1 h).2
      have h'' := mul_le_mul_of_nonneg_left w294601 (w603083 η)
      linarith
    have w187204 := w947854 S w512847 l (fun k _ => w251034 (some j) k) (fun k _ => w262958 k) (fun k _ => hUI k) v
    have h2 : ∀ k, w362081 p n (w908345 (cf (some j) k) (U k)) (w908345 (c k) (U k)) ≤
        w530770 (w628217.w220534 _ (w497057 S n (w921867 l (cf (some j)) U) Z v)) (T k) := fun k => by
      rw [w187204]
      refine le_trans ?_ (w618053 l (fun k' => w497057 S n (w908345 (cf (some j) k') (U k')) Z v) (T k))
      rw [hl, w168498]
      have hg := (w421401 k).gen (w906234 k).1 (cf (some j) k) (w251034 (some j) k) (w418463 k) v
      rw [← hg]
      exact Finset.single_le_sum
        (f := fun k' => w530770 (w628217.w220534 (w143928.v254319 (w702044 p) p) (w497057 S n (w908345 (cf (some j) k') (U k')) Z v)) (T k))
        (fun k' _ => w735590 k _ (w167635 _ (w251034 (some j) k') k' v)) (Finset.mem_univ k)
    have h3 := w156758 (w628217.w220534 _ (w497057 S n (w921867 l (cf (some j)) U) Z v))
    have h4 : w362081 p n (w921867 l (cf (some j)) U) (w921867 l c U) =
        ∑ k, w362081 p n (w908345 (cf (some j) k) (U k)) (w908345 (c k) (U k)) := by
      have w652731 : ∀ k, w228431 n (c k ∘ Fin.rev) := fun k =>
        ⟨fun i => (w251034 none k).1 (Fin.rev i), fun i m hm => (w251034 none k).2 (Fin.rev i) m hm⟩
      show w183652 p n (w921867 l (cf (some j)) U) (w921867 l c U ∘ Fin.rev) = _
      rw [w775706, hdiag _ _ (w251034 (some j)) w652731]
      rfl
    have h5 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h2 k
    have w501435 : w192414 n (w921867 l c U ∘ Fin.rev) := fun i => w941848 _ (w251034 none) (Fin.rev i)
    have w911673 := w018976 (σ ∘ Fin.rev) (w921867 l c U ∘ Fin.rev) w928440 w501435 j
    rw [← w583792] at w911673
    have h7 : dist (w497057 S n (σ ∘ Fin.rev) Z none) (w497057 S n (w921867 l c U ∘ Fin.rev) Z none) ≤ ε := by
      have h := w849652 S w512847 w928440 w501435 none
      have e : ∑ i, w883580.Cone.w521941 p n ((σ ∘ Fin.rev) i) ((w921867 l c U ∘ Fin.rev) i) =
          ∑ i, w883580.Cone.w521941 p n (σ i) (w921867 l c U i) :=
        Equiv.sum_comp Fin.revPerm (fun i => w883580.Cone.w521941 p n (σ i) (w921867 l c U i))
      calc dist (w497057 S n (σ ∘ Fin.rev) Z none) (w497057 S n (w921867 l c U ∘ Fin.rev) Z none)
          = √(dist (w497057 S n (σ ∘ Fin.rev) Z none) (w497057 S n (w921867 l c U ∘ Fin.rev) Z none) ^ 2) :=
            (Real.sqrt_sq dist_nonneg).symm
        _ = √(∑ i, w883580.Cone.w521941 p n (σ i) (w921867 l c U i)) := by rw [h, e]
        _ ≤ ε := Real.sqrt_le_sqrt (w502324 none)
    have w376869 := mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℝ) ≤ w623803 + ε)
    have w004267 := mul_le_mul_of_nonneg_right w548040 hε0
    have w754179 := w890153 (w858438 + w623803 + w398977 + 2) (by rw [hM]; linarith)
    show w362081 p n (y j) σ - δ ≤ _
    have e1 : w362081 p n (y j) σ = w183652 p n (y j) (σ ∘ Fin.rev) := rfl
    have e2 : w362081 p n (w921867 l (cf (some j)) U) (w921867 l c U) =
        w183652 p n (w921867 l (cf (some j)) U) (w921867 l c U ∘ Fin.rev) := rfl
    rw [e1]
    rw [e2] at h4
    linarith
  ·
    intro j w328243 v w573381
    show w183652 p n (y j) σ - δ ≤ w628217.v748064 (v617641.v749107 p v) (w497057 S n (y j) Z v) η
    have w588365 : ∀ k, c k ≠ 0 → w118923 p (w868153 (U k)) (w908345 (cf (some j) k) (U k)) := fun k hk => by
      apply w634341 (w590971 k)
      intro i m
      apply w328243 i m (μ k) (w590971 k)
      by_contra w713276
      simp only [not_exists, ne_eq, not_not] at w713276
      apply hk
      funext i' m'
      show σ i' m' (μ k) / (μ k).toNNReal = 0
      rw [w713276 i' m', zero_div]
    have hτ : ∀ (v' : ℤ) k, w183652 p n (w908345 (cf (some j) k) (U k)) (w908345 (c k) (U k)) ≤ w530770 (F k v' (cf (some j) k)) η :=
      fun v' k => by
        have h1 := w156758 (F k v' (cf (some j) k))
        have h2 : ∀ k', 0 ≤ w530770 (F k v' (cf (some j) k)) (T k') := fun k' =>
          w550278 hloc (w261015 k v' (cf (some j) k) (w251034 (some j) k)).fix (w735590 k')
        have h3 := Finset.single_le_sum (f := fun k' => w530770 (F k v' (cf (some j) k)) (T k'))
          (fun k' _ => h2 k') (Finset.mem_univ k)
        have h4 := hFi k v' (cf (some j) k) 0 (c k) (w251034 (some j) k) (w251034 none k) (w906234 k)
        have h5 : w530770 (F k v' (cf (some j) k)) (T k) = w183652 p n (w908345 (cf (some j) k) (U k)) (w908345 (c k) (U k)) := h4
        linarith
    set P : Finset ι := Finset.univ.filter fun k => c k ≠ 0 with hP
    set Q : Finset ι := Finset.univ.filter fun k => ¬ c k ≠ 0 with hQ
    have hPc : ∀ k ∈ P.toList, c k ≠ 0 := fun k hk => (Finset.mem_filter.1 (Finset.mem_toList.1 hk)).2
    have w492776 : ∑ k ∈ P, w183652 p n (w908345 (cf (some j) k) (U k)) (w908345 (c k) (U k)) ≤
        w628217.v748064 (v617641.v749107 p v) (w497057 S n (w921867 P.toList (cf (some j)) U) Z v) η := by
      rcases v with _ | v'
      · have hfy := w573381 rfl
        have w418463 : ∀ k, w518834 p (w908345 (cf (some j) k) (U k)) := fun k => w152075 hfy (w590971 k) (U k)
        have h := w833572 S hW w512847 P.toList (Finset.nodup_toList _) (fun k _ => (hUp k).1)
          (fun k _ => hUI k) (fun k _ k' _ h => w563258 h) (fun k _ => w251034 (some j) k) (fun k _ => w418463 k)
          (fun k hk => w588365 k (hPc k hk)) (v := 0) (τ := fun k => F k 0 (cf (some j) k))
          (fun k _ => w261015 k 0 (cf (some j) k) (w251034 (some j) k)) hfin
        rw [w168498] at h
        exact le_trans (Finset.sum_le_sum fun k _ => hτ 0 k) h
      · have h := w781578 S hW w512847 P.toList (Finset.nodup_toList _) (fun k _ => (hUp k).1)
          (fun k _ => hUI k) (fun k _ k' _ h => w563258 h) (fun k _ => w251034 (some j) k)
          (fun k hk => w588365 k (hPc k hk)) (v := v') (τ := fun k => F k v' (cf (some j) k))
          (fun k _ => w261015 k v' (cf (some j) k) (w251034 (some j) k)) hfin
        rw [w168498] at h
        exact le_trans (Finset.sum_le_sum fun k _ => hτ v' k) h
    have hsplit : w921867 l (cf (some j)) U = w921867 P.toList (cf (some j)) U + w921867 Q.toList (cf (some j)) U := by
      simp only [w921867]
      rw [hl, w560031, w560031, w560031]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have w293186 : ∀ s : Finset ι, w192414 n (w921867 s.toList (cf (some j)) U) := fun s =>
      w282112 _ (fun k _ => w251034 (some j) k) (fun k _ => w262958 k) (fun k _ => hUI k)
    have w790002 := w293186 P
    have w869645 := w293186 Q
    have w081924 := w758648 S w790002 w869645 w512847 v
    have w046396 := w628217.w935685 (ξ := η) (s := v617641.v749107 p v) (z := w497057 S n (w921867 P.toList (cf (some j)) U) Z v)
      (z' := w497057 S n (w921867 Q.toList (cf (some j)) U) Z v)
    have w332728 := w117014 _ ((w119199 S w869645 w512847 v).w982659 hloc)
    rw [← w081924, ← hsplit] at w046396
    have w491845 : ∑ k ∈ P, w183652 p n (w908345 (cf (some j) k) (U k)) (w908345 (c k) (U k)) =
        w183652 p n (w921867 l (cf (some j)) U) (w921867 l c U) := by
      rw [hdiag _ _ (w251034 (some j)) (w251034 none), hP]
      refine Finset.sum_filter_of_ne fun k _ w713276 => ?_
      intro w960916
      apply w713276
      rw [w960916]
      simp [w183652, w883580.Cone.v376252, w908345, w025060, w883580.v036057]
    have hlip := w628217.w887848 (ξ := η) (s := v617641.v749107 p v) (z := w497057 S n (w921867 l (cf (some j)) U) Z v)
      (z' := w497057 S n (y j) Z v)
    have w294601 : dist (w497057 S n (y j) Z v) (w497057 S n (w921867 l (cf (some j)) U) Z v) ≤ ε := hdist (some j) v
    rw [dist_comm] at hlip
    have hm1 := mul_le_mul_of_nonneg_right w294601 (w603083 η)
    have w304552 := mul_le_mul_of_nonneg_left w548040 hε0
    have w911673 := w018976 σ (w921867 l c U) hσ (w941848 _ (w251034 none)) j
    rw [← w117268] at w911673
    have h7 : dist (w497057 S n σ Z none) (w497057 S n (w921867 l c U) Z none) ≤ ε := hdist none none
    have w376869 := mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℝ) ≤ w623803 + ε)
    have w754179 := w890153 (2 * w398977 + w623803 + 2) (by rw [hM]; linarith)
    linarith

end w920300.w047857.w925054
