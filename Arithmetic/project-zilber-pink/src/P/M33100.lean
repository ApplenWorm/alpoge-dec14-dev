import P.M51982

set_option autoImplicit false
noncomputable section
namespace w581521.w167885
open Matrix w581521.w933418 w128585 w778853
open w397618.w534253 (w644635 w652441 w584038)
theorem v150566 (a1 : v191352) (w097175 : w397094) (w225675 : H.w876214) (w456816 : v132643.w968467) : v011509 := fun D C T o m is => by
  classical
  obtain ⟨ζ, w821149, w083164⟩ := is.w083164
  obtain ⟨ζ', w072422, w962180⟩ : ∃ ζ' : ℂ, IsAlgebraic ℚ ζ' ∧ ((∀ i, D.w387038 3 T.k fun y => C.θ 3 y i) → ∀ σ x x' x'' u u'' α β, σ ζ' = ζ' →
      D.v463352 D α → D.v463352 D β → C.w180751 σ x x' u → C.w180751 σ (v159054 α x) x'' u'' → w502244 u u'' α β → ∀ i j,
        σ (C.θ 3 (v159054 α x) i / (D.w825404 (v083616 α) x ^ T.k * C.θ 3 x j)) = C.θ 3 (v159054 β x') i / (D.w825404 (v083616 β) x' ^ T.k * C.θ 3 x' j)) := by
    by_cases h : ∀ i, D.w387038 3 T.k fun y => C.θ 3 y i
    · exact (w225675 D C T.k h).imp fun _ p => ⟨p.1, fun _ => p.2⟩
    · exact ⟨0, isAlgebraic_zero, fun p => (h p).elim⟩
  refine ⟨.adjoin ℚ {ζ, ζ', C.ζ 3}, IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | rfl | rfl)
    exacts [w821149.isIntegral, w072422.isIntegral, (C.base 3 three_pos dvd_rfl).2.isIntegral]), fun s K ε W ψ l H N w344057 le => ?_⟩
  obtain ⟨-, den, pull, val, -, w441847, reg, -⟩ := a1 D C s K T o m ε W ψ l H N w344057
  have pl : ∀ {M γ}, γ ∈ D.w499190 M → ∀ {y}, y ∈ D.X → ∀ a z, W.w820043 y (W.π (w277309 γ.1) a) z ↔ W.w820043 (v089970 γ y) a z := fun g _ t a z =>
    w149260 _ _ ▸ pull 1 _ (w316940 g) _ t a z
  refine ⟨fun σ y y' u fx m₀ => ?_, fun M l a h => ?_⟩
  swap
  · obtain ⟨A, hA⟩ := w046201 w344057 w456816 l h
    refine ⟨insert ⟨ζ, mem_algebraicClosure_iff.2 w821149⟩ (insert ⟨C.ζ M, mem_algebraicClosure_iff.2 (C.base M l.1 l.2).2⟩ A), fun σ f => ?_⟩
    have w020316 : σ (C.ζ M) = C.ζ M := f _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨y', u, m₀, c⟩ := (C.ex M σ l.1 l.2 w020316).1 _ (mem_connectedComponentIn D.mem)
    obtain ⟨Φ, w942729, -, mv⟩ := w083164 σ _ _ u (f _ (Finset.mem_insert_self _ _)) m₀ (C.wf _ _ _ _ m₀).2.2.1
    obtain ⟨Ψ, hΨ⟩ := lift (W := W) (ψ := ψ) w942729.2.1
    have := w391106 w344057 m₀ w942729.2.1 mv hΨ l h
    rw [hA (fun c p => f c (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem p))) w020316 m₀ c w942729.2.1 mv hΨ] at this
    exact ⟨⟨_, _, _, m₀, c⟩, fun x x' v z mk c' => this x x' v z mk (w917721 c' (w125699 c))⟩
  have w001209 : ∀ c ∈ ({ζ, ζ', C.ζ 3} : Set ℂ), σ c = c := fun c p => fx c (le (IntermediateField.subset_adjoin _ _ p))
  obtain ⟨Φ, w942729, w733844, mv⟩ := w083164 σ _ _ u (w001209 _ (.inl rfl)) m₀ (C.wf _ _ _ _ m₀).2.2.1
  obtain ⟨Ψ, hΨ⟩ := lift (W := W) (ψ := ψ) w942729.2.1
  have w012244 : ∀ {M a}, w143928 M → a ∈ W.v080436 M → W.w773707 σ M (u M) a (Ψ a) := w391106 w344057 m₀ w942729.2.1 mv hΨ
  have w684590 : ∀ (a b : W.F) (S : Finset W.F) (L : ℕ), 0 < L → (∀ x x' v, (∀ c ∈ S, ∃ z, W.w820043 x c z) → C.w180751 σ x x' v →
      w217210 L (v L) (u L) → ∃ z, W.w820043 x' (Ψ a) z ∧ W.w820043 x' b z) → Ψ a = b := fun a b S L p h => by
    obtain ⟨M, l, q⟩ := w441847 (a - Ψ.symm b)
    obtain ⟨x, t, e⟩ := den (insert (a - Ψ.symm b) S)
    obtain ⟨z, e1, e2⟩ := e _ (Finset.mem_insert_self _ _)
    have p' := mul_pos p l.1
    obtain ⟨x', v, mk, c⟩ := w178232 m₀ p' (l.2.mul_left L) t
    obtain ⟨w, w247127, w187560⟩ := h x x' v (fun c p => (e c (Finset.mem_insert_of_mem p)).imp fun _ p => p.1) mk
      (v105279 mk m₀ p' (dvd_mul_right _ _) c)
    have := w012244 l q x x' v z mk (v105279 mk m₀ p' (dvd_mul_left _ _) c) e1
    rw [map_sub, Ψ.apply_symm_apply] at this
    rw [sub_eq_zero.1 (e2 ((map_eq_zero σ).1 ((w536402 this (w606434 w247127 w187560)).trans (sub_self w)))), Ψ.apply_symm_apply]
  have w959335 : ∀ l, T.φ (ψ (W.ζ 1 l)) = T.ι (m.z (ε.symm l)) / T.ι T.ν := fun l => by
    have := w344057.w959335 1 l
    rw [map_one, inv_one, map_one] at this
    exact eq_div_of_mul_eq ((map_ne_zero_iff _ w644635).2 T.w450665.1) this
  refine ⟨Ψ, fun c c' e => ψ.injective (T.φ.injective ?_), fun i l => ψ.injective (T.φ.injective ?_), fun M l a =>
    ⟨⟨fun h => w002804.2 fun γ g => ?_, fun h => w002804.2 fun γ g => (w684590 a _ {a} M l.1 fun x x' v e mk c => ?_).symm⟩, w012244 l⟩,
    fun d α β x₁ x₁' u₁ h h' m₁ l₁ i l => ?_⟩
  · rw [hΨ, w344057.cs, w344057.cs, w584038]
    exact congrArg _ (w652441 fun x => (w942729.1 c x).trans (e.symm.trans (AlgHom.commutes (T.ev x) c').symm))
  · rw [hΨ, w128585.f, map_div₀, map_div₀, w959335, w959335, div_div_div_cancel_right₀ ((map_ne_zero_iff _ w644635).2 T.w450665.1), map_div₀, w584038, w584038, w733844, w733844]
  · obtain ⟨M₁, l₁, q⟩ := w441847 a
    obtain ⟨x, t, e⟩ := den {a, W.π (w277309 γ.1) a, W.π (w277309 γ.1) a - a}
    obtain ⟨z₁, e1, -⟩ := e a (by simp)
    obtain ⟨z₂, e2, -⟩ := e (W.π (w277309 γ.1) a) (by simp)
    obtain ⟨z, w694113, w033666⟩ := e (W.π (w277309 γ.1) a - a) (by simp)
    have p := mul_pos l.1 l₁.1
    obtain ⟨x', v, mk, c⟩ := w178232 m₀ p (l.2.mul_right M₁) t
    obtain ⟨x'', v', mk', c'⟩ := w178232 m₀ p (l.2.mul_right M₁) (w893910 g t)
    obtain ⟨δ, d3, rfl, w439957⟩ := w355095 mk (w825972 mk' (w912113 l.2 g) t)
    have w069117 : δ ∈ D.w499190 M := w257436.2 ⟨(w257436.1 d3).1, w014140.2 (w573817 mk l.1 (by
      rw [← map_mul, ← w014140.1 (w439957 M l.1), map_mul, w014140.1 (w257436.1 g).2, map_one, mul_one, one_mul,
        w014140.1 (v105279 mk' mk p (dvd_mul_right _ _) (w917721 c' (w125699 c)))]))⟩
    have k := (pl w069117 (C.wf _ _ _ _ mk).2.1 _ _).2 (w012244 l₁ q _ _ v' z₂ mk' (v105279 mk' m₀ p (dvd_mul_left _ _) c') ((pl g t _ _).1 e2))
    rw [w002804.1 h δ w069117] at k
    exact sub_eq_zero.1 (w033666 ((w536402 w694113 (w606434 e2 e1)).trans (sub_eq_zero.2 (σ.injective
      (w536402 k (w012244 l₁ q _ _ v z₁ mk (v105279 mk m₀ p (dvd_mul_left _ _) c) e1))))))
  · obtain ⟨z, e⟩ := e a (Finset.mem_singleton_self a)
    exact ⟨σ z, w012244 l h _ _ v z mk c e, (pl g (C.wf _ _ _ _ mk).2.1 _ _).2 (w012244 l h _ _ _ z (v539314 mk (w912113 l.2 g))
      (one_mul (u M) ▸ w204442 (w257436.1 g).2 c) e)⟩
  · obtain z0 | z0 := eq_or_ne (W.ζ 1 i) 0
    · rw [z0, div_zero, div_zero, map_zero]
    obtain ⟨M, w234606, q⟩ := w441847 (W.ζ α l / W.ζ 1 i)
    have p := mul_pos three_pos (pow_pos h.1 2)
    refine w684590 _ _ (Finset.univ.image (W.f i)) (M * (3 * d ^ 2)) (mul_pos w234606.1 p) fun x x' v e mk c => ?_
    obtain ⟨t, t', w915672, -⟩ := C.wf _ _ _ _ mk
    have w010263 : C.θ 3 x i ≠ 0 := fun z => by
      obtain ⟨I, n, -⟩ := m.w729444 (o.sec x)
      obtain ⟨a, ha⟩ := w344057.is.2.1.2
      rw [map_mul, ha x t] at n
      have n' := right_ne_zero_of_mul (left_ne_zero_of_mul n)
      obtain ⟨-, w747348, w583709⟩ := (((val 1 1 w150567 _ i).2 x t).2 n').2
      obtain ⟨w, -, w247127, -⟩ := e (W.f i (ε (I 0))) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have := map_mul (W.ev x) ⟨_, w247127⟩ ⟨_, w747348⟩
      rw [w583709, z, zero_div, mul_zero, show (⟨_, w247127⟩ * ⟨_, w747348⟩ : W.L x) = 1 from Subtype.ext (show W.f _ _ * W.f _ _ = 1 by
        rw [w128585.f, w128585.f, div_mul_div_cancel₀ z0, div_self ((reg x t _).1 n').1]), map_one] at this
      exact one_ne_zero this
    obtain ⟨-, -, ρ, w873201, hρ⟩ := (C.ex 3 σ three_pos dvd_rfl (w001209 _ (.inr (.inr rfl)))).2 _ _ _ mk w915672
    have w507880 : C.θ 3 x' i ≠ 0 := by
      rw [hρ]
      exact mul_ne_zero w873201 ((map_ne_zero σ).2 w010263)
    obtain ⟨A, a⟩ := (w991203.1 h).2.2.2.2.1
    obtain ⟨B, b⟩ := (w991203.1 h').2.2.2.2.1
    obtain ⟨w, w383109, lw, -⟩ := (w097175 D C σ d α x x' v h mk).2.2 β A B (u₁ (3 * d ^ 2)) 3 h' a b ⟨three_pos, dvd_rfl⟩
      (w917721 (w125699 (w668018 m₁ p (dvd_mul_right _ _))) (C.wf _ _ _ _ m₁).2.2.1) (w014140.2 (by
        rw [map_mul, map_mul, w576435 m₀ m₁ l₁ a b _ p, w014140.1 (v105279 mk m₀ (mul_pos w234606.1 p) (dvd_mul_left _ _) c)]))
    refine ⟨_, w012244 w234606 q _ _ v _ mk (v105279 mk m₀ (mul_pos w234606.1 p) (dvd_mul_right _ _) c) (((val d α h i l).2 x t).2 w010263).1, ?_⟩
    rw [w344057.is.2.2, w962180 (fun i => mul_one T.k ▸ (w344057.is.2.1.1.2 1 _).2 ⟨.X i, MvPolynomial.isHomogeneous_X _ _, fun _ _ =>
      (MvPolynomial.eval_X _).symm⟩) σ x x' _ v w α β (w001209 _ (.inr (.inl rfl))) (v939934 h) (v939934 h') mk w383109 lw, ← w344057.is.2.2]
    exact (((val d β h' i l).2 x' t').2 w507880).1
end w581521.w167885
