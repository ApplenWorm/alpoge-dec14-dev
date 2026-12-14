import P.M39371
import P.M37035

noncomputable section

namespace w439130.w705092.Cone
open MvPolynomial NumberField Height Module Real w439130.V.w618655 w374723 v746865

private lemma w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w586498 h hb, he⟩

private lemma w590140 {n r : ℕ} {X : w523590 n} {e : Fin r → X.K} {s s' : ℕ} (h : s ≤ s') (he : X.w889322 s e) :
    X.w889322 s' e :=
  ⟨he.1.trans h, fun i => w968506 h (he.2 i)⟩

private lemma w462990 {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K} {g g' : ℕ} (h : g ≤ g')
    (hz : w678714 g z) : w678714 g' z := by
  obtain ⟨hi, hn, k, hk, w, hw, hg⟩ := hz
  exact ⟨hi, hn.trans h, k, hk.trans h, w, fun l => w968506 h (hw l), hg⟩

private lemma w666759 {Q : System} {s s' : ℕ} (h : s ≤ s') (hQ : Q.v074912 s) : Q.v074912 s' :=
  ⟨hQ.1.trans h, fun i => ⟨w586498 h (hQ.2 i).1,
    fun S => ⟨w586498 h ((hQ.2 i).2 S).1, w586498 h ((hQ.2 i).2 S).2⟩⟩⟩

private lemma w594278 {Q : System} {n : ℕ} {X : w523590 n} {x : Fin Q.N → X.K} {s s' : ℕ} (h : s ≤ s')
    (hx : Q.w131981 X s x) : Q.w131981 X s' x := by
  obtain ⟨hQ, w217862, ⟨h1, h2, h3, h4, h5⟩, hz⟩ := hx
  refine ⟨w666759 h hQ, w462990 h w217862, ⟨h1, h2, h3.trans (by exact_mod_cast h), h4, h5⟩, fun w hw => ?_⟩
  obtain ⟨hf, hd⟩ := hz w hw
  exact ⟨w590140 h hf, fun p hp => (hd p hp).imp fun a ha => ⟨w968506 h ha.1, ha.2⟩⟩

private lemma w706634 {Q : System} {n : ℕ} {X : w523590 n} {x : Fin Q.N → X.K} {s s' m j L : ℕ} {f : X.K}
    (h : s' ≤ s) (hf : Q.w884518 X x s m j L f) : Q.w884518 X x s' m j L f := by
  intro p a ha hp w994966
  obtain ⟨h1, h2⟩ := hf p a ha hp (w968506 h w994966)
  exact ⟨fun r t ht hb => h1 r t (w590140 h ht) hb, h2⟩

private lemma w635280 {n : ℕ} {X : w523590 n} {E : Type} [Field E] {z : w267866 X.K E} {e e' : ℕ} (h : e' ≤ e)
    (hz : X.w597018 z e) : X.w597018 z e' :=
  fun f hf => hz f (w968506 h hf)

private lemma w028185 {n : ℕ} {X : w523590 n} {F E : Type} [Field F] [Field E] [Algebra F E] {z : w267866 X.K E}
    {s s' : ℕ} (h : s ≤ s') (hz : X.Over z F s) : X.Over z F s' := by
  obtain ⟨hn, w573381, r, w, hw, hg, ha⟩ := hz
  exact ⟨hn.trans h, w573381, r, w, w590140 h hw, hg, ha⟩

private lemma w565302 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith

private lemma w991492 {G G' : ℕ → ℕ} (hG : Lift G G') {s s₁ k : ℕ} (hs₁ : s₁ ≤ G s) (hk : k ≤ G (s₁ + 1)) :
    G (s₁ + k + G (s₁ + 1)) ≤ G (G (s₁ + k + G (s₁ + 1))) ∧ G (G (s₁ + k + G (s₁ + 1))) ≤ G' s := by
  have hmono := hG.1.1
  have hle := w565302 hG.1
  refine ⟨by have := hle (G (s₁ + k + G (s₁ + 1))); omega, ?_⟩
  have h1 : s₁ + 1 ≤ G (G s) := by have := hle (G s); omega
  have h2 : G (s₁ + 1) ≤ G (G (G s)) := hmono h1
  have h3 : G s ≤ G (G (G s)) := by have := hle (G s); have := hle (G (G s)); omega
  have h4 : s₁ + k + G (s₁ + 1) ≤ G (G (G (G s))) := by have := hle (G (G (G s))); omega
  have h5 : G (G (s₁ + k + G (s₁ + 1))) ≤ G (G (G (G (G (G s))))) := hmono (hmono h4)
  have w911673 : G^[6] s ≤ G^[99] s := by
    have w759487 : id ≤ G := fun b => by have := hle b; simp only [id]; omega
    have := Function.id_le_iterate_of_id_le w759487 93 (G^[6] s)
    rw [id, ← Function.iterate_add_apply] at this
    exact this
  exact h5.trans (w911673.trans (hG.2 s))


private lemma w267866.w557432 {K F : Type} [Field K] [Field F] {z : w267866 K F} {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [w267866.val, h]

private lemma w267866.v939105 {K F : Type} [Field K] [Field F] {z : w267866 K F} {y y' : K} (h : y ∈ z.A)
    (h' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  rw [w267866.w557432 (z.A.mul_mem h h'), w267866.w557432 h, w267866.w557432 h', ← map_mul]
  rfl

private lemma w267866.v855644 {K F : Type} [Field K] [Field F] {z : w267866 K F} {y : K} (h : y ∈ z.A) (k : ℕ) :
    z.val (y ^ k) = z.val y ^ k := by
  rw [w267866.w557432 (z.A.pow_mem h k), w267866.w557432 h, ← map_pow]
  rfl

private lemma w267866.v511997 {K F : Type} [Field K] [Field F] (z : w267866 K F) : z.val 1 = 1 := by
  rw [w267866.w557432 z.A.one_mem, ← map_one z.φ]
  rfl

private lemma w267866.v767216 {K F : Type} [Field K] [Field F] (z : w267866 K F) : z.val 0 = 0 := by
  rw [w267866.w557432 z.A.zero_mem, ← map_zero z.φ]
  rfl

private lemma System.v027533 {Q : System} {K F : Type} [Field K] [Field F] {z : w267866 K F} {x : Fin Q.N → K}
    {p : Fin Q.N} (h : x p ∈ z.A) : Q.pow x p ∈ z.A := by
  unfold System.pow
  split_ifs
  · exact z.A.pow_mem h _
  · exact z.A.zero_mem

private lemma System.v855644 {Q : System} {K F : Type} [Field K] [Field F] {z : w267866 K F} {x : Fin Q.N → K}
    {p : Fin Q.N} (h : x p ∈ z.A) : z.val (Q.pow x p) = Q.pow (z.val ∘ x) p := by
  unfold System.pow
  split_ifs
  · exact w267866.v855644 h _
  · exact w267866.v767216 z

private lemma w877358.v678537 (hPL : w110534) {E : Type} [Field E] [NumberField E] (w : w877358 E) (y : E) (k : ℕ) :
    w.norm (y ^ k) = w.norm y ^ k := by
  induction k with
  | zero =>
    have h₁ : w.norm 1 = w.norm 1 * w.norm 1 := by simpa using ((hPL E).1 w 1 1).1
    have h₂ : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hPL E).1 w 1 1).2.2.2.1).1 h)
    rw [pow_zero, pow_zero]
    exact mul_left_cancel₀ h₂ (by rw [mul_one, ← h₁])
  | succ k ih => rw [pow_succ, ((hPL E).1 w _ _).1, ih, pow_succ]

private lemma w658893 (hPL : w110534) {E : Type} [Field E] [NumberField E] (v : FinitePlace E)
    {W N : ℕ} (hW : 0 < W) (w556780 : W ∣ N) (hN : v (N : E) = 1) : v (W : E) = 1 := by
  obtain ⟨c, rfl⟩ := w556780
  have w579418 : ∀ y : E, v y = 0 ↔ y = 0 := fun y => ((hPL E).1 (Sum.inr v) y 0).2.2.2.1
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h
      rw [mul_zero, Nat.cast_zero, (w579418 0).2 rfl] at hN
      exact absurd hN zero_ne_one
    · exact h
  have w947525 := (hPL E).2.1 (Sum.inr v) ⟨W, hW⟩ ⟨c, hc⟩
  have hc1 := ((hPL E).2.1 (Sum.inr v) ⟨c, hc⟩ ⟨c, hc⟩).1
  have hb : w877358.bound (Sum.inr v : w877358 E) (⟨W, hW⟩ * ⟨c, hc⟩) = 1 := by
    have he : (((⟨W, hW⟩ * ⟨c, hc⟩ : ℕ+) : ℕ) : E) = ((W * c : ℕ) : E) := rfl
    simp only [w877358.bound, w877358.norm]
    rw [he, hN, inv_one, max_self]
  rw [w947525.2.1] at hb
  have w537358 : w877358.bound (Sum.inr v : w877358 E) ⟨W, hW⟩ = 1 := by nlinarith [w947525.1]
  simp only [w877358.bound, w877358.norm, PNat.mk_coe] at w537358
  have hpos : 0 < v (W : E) := lt_of_le_of_ne (((hPL E).1 (Sum.inr v) (W : E) 0).2.2.1)
    (fun h => (Nat.cast_ne_zero.2 hW.ne') ((w579418 _).1 h.symm))
  have h₁ : v (W : E) ≤ 1 := (le_max_left _ _).trans w537358.le
  have h₂ : (v (W : E))⁻¹ ≤ 1 := (le_max_right _ _).trans w537358.le
  exact le_antisymm h₁ ((inv_le_one₀ hpos).1 h₂)

private lemma w959417 (hPL : w110534) {E : Type} [Field E] [NumberField E] {k : ℕ} (P A : w877358 E → E) (φ : E)
    (h : Fin (k + 1) → E) (T : Set (w877358 E)) (L j : ℕ) (c : ℝ) (hT : T.Finite) (hP : ∀ w, P w ≠ 0)
    (hA : ∀ w, A w ≠ 0) (hφ : φ ≠ 0) (hh : h 0 = 1) (hle : ∀ (w : w877358 E) i, w.norm (h i) ≤ w.norm (P w))
    (hout : ∀ w ∉ T, w.norm (P w) = 1 ∧ w.norm (A w) = 1) (hL : 1 ≤ L)
    (hV : ∑ᶠ w : w877358 E, log (w.norm (P w ^ L * A w ^ j * φ)) ≤ c + logHeight h) :
    j * (∑ v : InfinitePlace E, v.mult * log (v (A (.inl v))) + ∑ᶠ v : FinitePlace E, log (v (A (.inr v)))) ≤ c := by
  have w353703 := hPL E
  have hmul : ∀ (w : w877358 E) (x y : E), w.norm (x * y) = w.norm x * w.norm y := fun w x y => (w353703.1 w x y).1
  have hpos : ∀ (w : w877358 E) (x : E), x ≠ 0 → 0 < w.norm x := fun w x hx =>
    lt_of_le_of_ne (w353703.1 w x x).2.2.1 (fun h' => hx ((w353703.1 w x x).2.2.2.1.1 h'.symm))
  have w313712 : ∀ w : w877358 E, w.norm 1 = 1 := by
    intro w
    have h₁ := (w353703.1 w 1 1).1
    rw [one_mul] at h₁
    exact (mul_left_cancel₀ (hpos w 1 one_ne_zero).ne' (by rw [mul_one]; exact h₁)).symm
  have hsplit : ∀ w : w877358 E, log (w.norm (P w ^ L * A w ^ j * φ)) =
      L * log (w.norm (P w)) + j * log (w.norm (A w)) + log (w.norm φ) := by
    intro w
    have h₁ := hpos w _ (hP w)
    have h₂ := hpos w _ (hA w)
    have h₃ := hpos w _ hφ
    rw [hmul, hmul, w877358.v678537 hPL, w877358.v678537 hPL, Real.log_mul (by positivity) h₃.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have w060250 : (Function.support fun w : w877358 E => log (w.norm (P w))) ⊆ T := by
    intro w hw
    by_contra w738511
    exact hw (by simp [(hout w w738511).1])
  have w404379 : (Function.support fun w : w877358 E => log (w.norm (A w))) ⊆ T := by
    intro w hw
    by_contra w738511
    exact hw (by simp [(hout w w738511).2])
  have he : (Function.support fun w : w877358 E => log (w.norm φ)).Finite := by
    refine ((w353703.2.2.1 φ hφ).1).subset fun w hw => ?_
    intro h₁
    exact hw (by simp [h₁])
  have hg : (Function.support fun w : w877358 E => log (w.norm (P w))).Finite := hT.subset w060250
  have ha : (Function.support fun w : w877358 E => log (w.norm (A w))).Finite := hT.subset w404379
  have h0 : h ≠ 0 := fun h₀ => by
    have := congrFun h₀ 0
    rw [hh] at this
    exact one_ne_zero this
  have hH : logHeight h = ∑ᶠ w : w877358 E, log (⨆ i, w.norm (h i)) := w353703.2.2.2.2 (Fin (k + 1)) h h0
  have hbdd : ∀ w : w877358 E, BddAbove (Set.range fun i => w.norm (h i)) := fun w => (Set.finite_range _).bddAbove
  have w168018 : ∀ w : w877358 E, 1 ≤ ⨆ i, w.norm (h i) := fun w => by
    have := le_ciSup (hbdd w) 0
    rwa [hh, w313712] at this
  have w783283 : ∀ w : w877358 E, log (⨆ i, w.norm (h i)) ≤ log (w.norm (P w)) := fun w =>
    Real.log_le_log (by linarith [w168018 w]) (ciSup_le fun i => hle w i)
  have w152520 : ∀ w : w877358 E, 0 ≤ log (⨆ i, w.norm (h i)) := fun w => Real.log_nonneg (w168018 w)
  have hg0 : ∀ w : w877358 E, 0 ≤ log (w.norm (P w)) := fun w => (w152520 w).trans (w783283 w)
  have hHs : (Function.support fun w : w877358 E => log (⨆ i, w.norm (h i))).Finite := by
    refine hg.subset fun w hw => ?_
    intro h₁
    exact hw (le_antisymm ((w783283 w).trans_eq h₁) (w152520 w))
  have w506912 : ∑ᶠ w : w877358 E, log (⨆ i, w.norm (h i)) ≤ ∑ᶠ w : w877358 E, log (w.norm (P w)) :=
    finsum_le_finsum hHs hg w783283
  have w880711 : 0 ≤ ∑ᶠ w : w877358 E, log (w.norm (P w)) := finsum_nonneg hg0
  have he0 : ∑ᶠ w : w877358 E, log (w.norm φ) = 0 := (w353703.2.2.1 φ hφ).2
  have w387345 : ∀ (r : ℝ) (u : w877358 E → ℝ), u.support.Finite → (Function.support fun w => r * u w).Finite :=
    fun r u hu => hu.subset (Function.support_mul_subset_right (fun _ => r) u)
  simp_rw [hsplit] at hV
  rw [finsum_add_distrib (((w387345 _ _ hg).union (w387345 _ _ ha)).subset (Function.support_add _ _)) he,
    finsum_add_distrib (w387345 _ _ hg) (w387345 _ _ ha),
    ← mul_finsum, ← mul_finsum, he0, hH] at hV
  have w859586 : ∑ᶠ w : w877358 E, log (w.norm (P w)) ≤ L * ∑ᶠ w : w877358 E, log (w.norm (P w)) := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have hsum : ∑ᶠ w : w877358 E, log (w.norm (A w)) =
      ∑ v : InfinitePlace E, v.mult * log (v (A (.inl v))) + ∑ᶠ v : FinitePlace E, log (v (A (.inr v))) := by
    rw [← finsum_mem_univ, ← Set.range_inl_union_range_inr,
      finsum_mem_union' Set.isCompl_range_inl_range_inr.disjoint (ha.subset Set.inter_subset_right)
        (ha.subset Set.inter_subset_right), finsum_mem_range Sum.inl_injective, finsum_mem_range Sum.inr_injective,
      finsum_eq_sum_of_fintype]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    show log (v (A (.inl v)) ^ v.mult) = _
    rw [Real.log_pow]
  rw [← hsum]
  linarith

private lemma w762841 {s t m j : ℕ} {d K C C' σ : ℝ} (w082701 : s + 1 ≤ t) (w242643 : t * m ≤ (t + 1) * j) (hj : 0 < j)
    (hd : 1 ≤ d) (hK : 0 ≤ K) (hC : C ≤ C') (hC' : 0 ≤ C') (h : j * σ ≤ m * (d * K) + C) :
    σ ≤ d * ((1 + 1 / (s + 1)) * K + C') := by
  have w083233 : (s + 1) * m ≤ (s + 2) * j := by
    by_contra hc
    push Not at hc
    have h1 : (s + 1) * (t * m) ≤ (s + 1) * ((t + 1) * j) := Nat.mul_le_mul_left _ w242643
    nlinarith
  have hs : (0 : ℝ) < s + 1 := by positivity
  have w693883 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hm : (m : ℝ) ≤ j * (1 + 1 / (s + 1)) := by
    have : ((s : ℝ) + 1) * m ≤ (s + 2) * j := by exact_mod_cast w083233
    have e : (j : ℝ) * (1 + 1 / (s + 1)) = j * (s + 2) / (s + 1) := by field_simp; ring
    rw [e, le_div_iff₀ hs]
    linarith
  have w041014 : 0 ≤ d * K := mul_nonneg (by linarith) hK
  have h2 : (j : ℝ) * σ ≤ j * ((1 + 1 / (s + 1)) * (d * K) + C') := by
    have := mul_le_mul_of_nonneg_right hm w041014
    nlinarith
  have h3 : σ ≤ (1 + 1 / (s + 1)) * (d * K) + C' := le_of_mul_le_mul_left h2 (by linarith)
  nlinarith

theorem w216731 : w502539 := by
  classical
  intro hPL w572634 G G' w922230 w658921 w352265 w403742 w123472 w820612 w939350 s n Q X F E _ _ _ _ _ _ z x S hQ hQF hR w960237 w795580
    w319278 hS w694793 w926297
  have hR₀ := hR
  obtain ⟨hQs, w217862, ⟨w167635, -, -, ⟨p₀, w042023, w299240⟩, hτ⟩, hfm⟩ := hR
  obtain ⟨s₁, hss₁, w959196, w274997⟩ := w820612 s
  obtain ⟨m, j, L, f, hm, hj, hL, w500503, w929243, w029106, w431586, w114966⟩ :=
    w123472 (s₁ + 1) n Q X x hQ hQF (w594278 (by omega) hR₀)
  have w878701 : Q.w884518 X x s₁ m j L f := w706634 (by omega) w114966
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = s₁ + (j + L) + G (s₁ + 1) := ⟨_, rfl⟩
  obtain ⟨w388534, w005566⟩ := w991492 w922230 w959196 (k := j + L) (by omega)
  rw [← hs₂] at w388534 w005566
  have w993374 : s₂ ≤ G s₂ := by have := w565302 w922230.1 s₂; omega
  have w818192 : X.w597018 z (G s₂) := w635280 (w388534.trans w005566) w319278
  have w327958 : X.w597018 z (G (G s₂)) := w635280 w005566 w319278
  have w977062 : s ≤ s₂ := by omega
  have hn : n ≤ s := w217862.2.1
  have hW : Q.W ≤ s := by have := hQs.1; omega
  have w547309 : 0 < Q.W := hQ.weights.1
  have hbase : (Q.base, x) ∈ Q.w382262 x := (hQ.point X.K x w167635).1
  have hxs : ∀ p, w854558 s X.τ (x p) := fun p => (hfm _ hbase).1.2 p
  have hfs₂ : w854558 s₂ X.τ f := w968506 (by omega) w431586
  have w207513 : ∀ y, w854558 s₂ X.τ y → y ∈ z.A := fun y hy => w818192 y (w968506 w993374 hy)
  have hxA : ∀ p, x p ∈ z.A := fun p => w207513 _ (w968506 w977062 (hxs p))
  have w135205 : ∀ y, y ≠ 0 → w854558 s₂ X.τ y → z.val y ≠ 0 :=
    fun y hy w336925 => ((w403742 s₂ n X E z (by omega) w818192).2.1 y hy w336925).1
  have w194551 : Q.pow x p₀ = 1 := by simp [System.pow, w042023, w299240]
  have w462368 : ∀ p, Q.pow x p ≠ 0 → z.val (Q.pow x p) ≠ 0 := by
    intro p hp
    rw [System.v855644 (hxA p)]
    unfold System.pow at hp ⊢
    split_ifs at hp ⊢
    · rcases eq_or_ne (x p) 0 with h0 | h0
      · rw [h0] at hp
        rw [Function.comp_apply, h0, w267866.v767216]
        have hk : Q.W / (Q.wt p).toNat = 0 := by
          by_contra hk
          exact hp (zero_pow hk)
        rw [hk, pow_zero]
        exact one_ne_zero
      · exact pow_ne_zero _ (w135205 _ h0 (w968506 w977062 (hxs p)))
    · exact absurd rfl hp
  have w510773 : ∀ w : w877358 E, w.norm 0 = 0 := fun w => ((hPL E).1 w 0 0).2.2.2.1.2 rfl
  have w816570 : ∀ w : w877358 E, ∃ p, Q.pow x p ≠ 0 ∧
      ∀ p', w.norm (z.val (Q.pow x p')) ≤ w.norm (z.val (Q.pow x p)) := by
    intro w
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun p => Q.pow x p ≠ 0)
      (fun p => w.norm (z.val (Q.pow x p))) ⟨p₀, by simp [w194551]⟩
    refine ⟨p, (Finset.mem_filter.1 hp).2, fun p' => ?_⟩
    by_cases hp' : Q.pow x p' = 0
    · rw [hp', w267866.v767216, w510773]
      exact ((hPL E).1 w _ 0).2.2.1
    · exact hmax p' (by simp [hp'])
  choose p hp0 w271331 using w816570
  obtain ⟨N, w169734, w150559⟩ := w939350 (G s₂)
  have w556780 : Q.W ∣ N := (Nat.dvd_factorial w547309 (hW.trans (w977062.trans w993374))).trans w169734
  have w372956 := fun q (hq : Q.pow x q ≠ 0) => w274997 s₂ n m j L Q X F E z x f q hQ hR₀ w878701 (by omega) w029106 hfs₂
    w818192 w694793 hq
  have hinf : ∀ v : InfinitePlace E, ∃ a, w854558 s X.τ a ∧ Q.w652623 (z.val ∘ x) v.1 (z.val a) ∧
      X.w588642 X.w611105 z.val (.inl v) (G s₂) m (Q.pow x (p (.inl v)) ^ L * a ^ j * f) :=
    fun v => (w372956 (p (.inl v)) (hp0 _)).1 v
  have hfin : ∀ v : FinitePlace E, ∃ a, w854558 s X.τ a ∧ Q.w652623 (z.val ∘ x) v.1 (z.val a) ∧
      ((v ∈ v834982 E S ∨ v (N : E) ≠ 1) →
        X.w588642 X.w611105 z.val (.inr v) (G s₂) m (Q.pow x (p (.inr v)) ^ L * a ^ j * f)) ∧
      (v ∉ v834982 E S → v (N : E) = 1 → X.w419391 z F v (G s₂) m (Q.pow x (p (.inr v)) ^ L * a ^ j * f)) := by
    intro v
    obtain ⟨w463900, hreg⟩ := (w372956 (p (.inr v)) (hp0 _)).2 v
    by_cases w573381 : v ∉ v834982 E S ∧ v (N : E) = 1
    · obtain ⟨a, ha, hab, w870350⟩ := hreg (w926297 v w573381.1 (w658893 hPL v w547309 w556780 w573381.2))
      exact ⟨a, ha, hab, fun h => h.elim (fun h' => absurd h' w573381.1) (fun h' => absurd w573381.2 h'),
        fun _ _ => w870350⟩
    · obtain ⟨a, ha, hab, w789970⟩ := w463900
      exact ⟨a, ha, hab, fun _ => w789970, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ w573381⟩
  choose w465623 w591379 w700256 w492861 using hinf
  choose w975834 w342137 w523149 w548028 w296544 using hfin
  let a : w877358 E → X.K := Sum.elim w465623 w975834
  have haS : ∀ w, w854558 s X.τ (a w) := fun w => by cases w <;> simp [a, w591379, w342137]
  have ha0 : ∀ w, z.val (a w) ≠ 0 := fun w => by
    cases w with
    | inl v => exact (w700256 v).1
    | inr v => exact (w523149 v).1
  have w772803 : ∀ w, a w ∈ z.A := fun w => w207513 _ (w968506 w977062 (haS w))
  let C : Set X.K := {y | y ≠ 0 ∧ w854558 s₂ X.τ y}
  let B : w198150 := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hC : C.Finite := ((w352265 B s₂ (by simp [B]; omega)).1).subset fun y hy => hy.2
  let T : Set (w877358 E) := ⋃ y ∈ C, {w : w877358 E | w.norm (z.val y) ≠ 1}
  have hT : T.Finite := hC.biUnion fun y hy => ((hPL E).2.2.1 (z.val y) (w135205 y hy.1 hy.2)).1
  have hunit : ∀ w ∉ T, ∀ y, y ≠ 0 → w854558 s₂ X.τ y → w.norm (z.val y) = 1 := by
    intro w hw y hy w336925
    by_contra h
    exact hw (Set.mem_biUnion (x := y) ⟨hy, w336925⟩ h)
  have hout : ∀ w ∉ T, w.norm (z.val (Q.pow x (p w))) = 1 ∧ w.norm (z.val (a w)) = 1 := by
    intro w hw
    refine ⟨?_, hunit w hw _ (fun h => ha0 w (by rw [h, w267866.v767216])) (w968506 w977062 (haS w))⟩
    have hq := hp0 w
    rw [System.v855644 (hxA _)]
    unfold System.pow at hq ⊢
    split_ifs at hq ⊢
    · rw [w877358.v678537 hPL]
      rcases eq_or_ne (x (p w)) 0 with h0 | h0
      · rw [h0] at hq
        rw [Function.comp_apply, h0, w267866.v767216]
        have hk : Q.W / (Q.wt (p w)).toNat = 0 := by
          by_contra hk
          exact hq (zero_pow hk)
        rw [hk, pow_zero]
      · rw [Function.comp_apply, hunit w hw _ h0 (w968506 w977062 (hxs _)), one_pow]
    · exact absurd rfl hq
  have hfA : f ∈ z.A := w207513 f hfs₂
  let b : w877358 E → X.K := fun w => Q.pow x (p w) ^ L * a w ^ j * f
  have hb : ∀ w, z.val (b w) = z.val (Q.pow x (p w)) ^ L * z.val (a w) ^ j * z.val f := by
    intro w
    have h₁ := z.A.pow_mem (System.v027533 (hxA (p w))) L
    have h₂ := z.A.pow_mem (w772803 w) j
    rw [w267866.v939105 (z.A.mul_mem h₁ h₂) hfA, w267866.v939105 h₁ h₂, w267866.v855644 (System.v027533 (hxA (p w))),
      w267866.v855644 (w772803 w)]
  have w213324 : {w : w877358 E | w.norm (z.val (b w)) ≠ 1}.Finite := by
    refine hT.subset fun w hw => ?_
    by_contra w738511
    apply hw
    rw [hb w, ((hPL E).1 w _ _).1, ((hPL E).1 w _ _).1, w877358.v678537 hPL, w877358.v678537 hPL,
      (hout w w738511).1, (hout w w738511).2, hunit w w738511 f w029106 hfs₂]
    simp
  have hV := w150559 n m X F E z S b (w028185 (by omega) w960237) hm (by omega) (by omega) w327958 hS w213324
    (fun v => w492861 v) (fun v => ⟨w548028 v, w296544 v⟩)
  simp_rw [hb] at hV
  unfold w523590.v319926 at hV
  have w359813 := w959417 hPL (fun w => z.val (Q.pow x (p w))) (fun w => z.val (a w)) (z.val f)
    (Fin.cons 1 (z.val ∘ X.τ)) T L j
    (m * (finrank F E * (w563039 S + log |(discr F : ℝ)|)) + G (G s₂)) hT (fun w => w462368 _ (hp0 w)) ha0
    (w135205 f w029106 hfs₂) rfl (fun w i => by
      refine Fin.cases ?_ (fun l => ?_) i
      · rw [Fin.cons_zero, ← w267866.v511997 z, ← w194551]
        exact w271331 w p₀
      · obtain ⟨q, hq⟩ := hτ l
        rw [Fin.cons_succ, Function.comp_apply, ← hq]
        exact w271331 w q) hout hL (by linarith)
  refine ⟨fun v => z.val (w465623 v), fun v => z.val (w975834 v), w700256, w523149, ?_, ?_⟩
  · refine (hT.preimage Sum.inr_injective.injOn).subset fun v w573381 => ?_
    by_contra h
    exact w573381 (hout (.inr v) h).2
  · have hd : (1 : ℝ) ≤ finrank F E := by exact_mod_cast Module.finrank_pos
    have hK : 0 ≤ w563039 S + log |(discr  F : ℝ)| := by
      refine add_nonneg (w572634.1 F S S).1 (Real.log_nonneg ?_)
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    exact w762841 (t := s₁ + 1) (by omega) w929243 hj hd hK (by exact_mod_cast w005566) (Nat.cast_nonneg _) w359813

end w439130.w705092.Cone
