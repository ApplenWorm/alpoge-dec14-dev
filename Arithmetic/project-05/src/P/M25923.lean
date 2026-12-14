module
public import P.M31921
public import P.M14262
public import P.M80869
public import P.M61224

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial IsDedekindDomain w439130.V w793169 w393598

private theorem w617355 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : w473788 ρ) (R : ℕ) : 1 ≤ w560409 ω R := by
  unfold w560409
  have : (0 : ℝ) ≤ 2 * ω.g * (∑ p : Fin ω.g × Fin (r + 1) × Fin (r + 1),
      (ω.c p.1 p.2.1 p.2.2).support.card) * (R : ℝ) ^ 2 := by positivity
  linarith

private theorem w575994 {w401304 w025691 X Y Z w910061 hP hξ C₁ C₀ ε L : ℝ} (hcmp : w401304 ≤ w025691 + X + Y + Z)
    (w737560 : w025691 ≤ ε * hP + C₁ * (1 + L)) (w700477 : Z ≤ w910061) (hH : hP ≤ hξ + C₀) (hε : 0 < ε) (hL : 1 ≤ 1 + L) :
    w401304 ≤ ε * hξ + 1 * w910061 + (|C₁| + ε * |C₀| + |X| + |Y|) * (1 + L) := by
  have gen : ∀ x : ℝ, x ≤ |x| * (1 + L) := fun x =>
    (le_abs_self x).trans (le_mul_of_one_le_right (abs_nonneg x) hL)
  have e1 : C₁ * (1 + L) ≤ |C₁| * (1 + L) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e2 : ε * C₀ ≤ ε * |C₀| * (1 + L) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (gen _) hε.le
  have w694113 := gen X
  have w033666 := gen Y
  have w093146 := mul_le_mul_of_nonneg_left hH hε.le
  rw [mul_add] at w093146
  rw [add_mul, add_mul, add_mul]
  linarith

set_option maxHeartbeats 1000000 in
theorem w436548 : w793169 := by
  intro w653367 k _ _ r ι ρ hρ ω K _ _ o ξ Φ B _ u i hu
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := Fintype.ofFinite B
  obtain ⟨lam, w605702⟩ := w326537 Φ.e Φ.independent
  have w938824 : ξ o = 1 := Φ.w821796.2.1
  have w122053 : ω.Λ o = ∅ := Φ.w821796.1
  set P := w916360 ξ o w938824 Φ.adjoin Φ.D with hP
  have hPJ : ∀ y : Fin Φ.n → K, P.w965591 y = w432388 Φ y := fun y =>
    w685304 ξ o w938824 Φ.adjoin Φ.D y
  have hu0 : ∀ β, u β ≠ 0 := fun β h => hu β (by rw [h, map_zero])
  set U : Finset K := Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × Fin (r + 1) =>
    w185648 ξ p.1 p.2.1 p.2.2) ∪ Finset.univ.image u with hU
  have w723382 : ∀ b β l, w185648 ξ b β l ∈ U := fun b β l => by
    rw [hU]; exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(b, β, l), Finset.mem_univ _, rfl⟩)
  have w079495 : ∀ β, u β ∈ U := fun β => by
    rw [hU]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ β))
  have w895963 : ∀ b β (x : K), x ∈ U → ∀ t : Fin (r + 2), w223371 ξ b β x t ∈ U := by
    intro b β x hx t
    refine Fin.cases ?_ (fun l => ?_) t
    · simpa [w223371] using hx
    · simpa [w223371] using w723382 b β l
  haveI : Fintype (v249888 P U) := w393598.instFintypeV249888 P U
  set w532672 : v249888 P U → Fin P.n → P.K := fun f m => ((f.1 m).1 : K) with huF
  have w037383 : ∀ y : Fin Φ.n → K, (∀ m, y m ∈ U) → w432388 Φ y ≠ 0 →
      ∃ f : v249888 P U, ∀ m, ((f.1 m).1 : K) = y m := fun y hy w513829 => by
    have hJ' : P.w965591 y ≠ 0 := by rw [hPJ]; exact w513829
    exact ⟨⟨fun m => ⟨y m, hy m⟩, w676426 P hJ', hJ'⟩, fun _ => rfl⟩
  set w820613 : Fin (r + 1) → (Fin (r + 1) → Bool) → K := fun b β => w185648 ξ b β o with w506213
  set w206978 : B → Fin Φ.n → Fin (Φ.n + 1) := fun β m => if m = i β then 0 else m.succ with w337794
  have w957610 : w111519 Φ lam 1 w820613 Fin.succ := fun b β hb hβ =>
    w528121 hρ Φ lam w605702 hb β hβ (w185648 ξ b β o)
  have w072929 : ∀ β, w111519 Φ lam (Φ.D (i β) (u β) / u β) (fun _ _ => u β) (w206978 β) :=
    fun β b β' hb hβ' => w423596 hρ Φ lam w605702 hb β' hβ' (u β) (i β)
  set w577698 : Finset K := Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) =>
      w432388 Φ fun m => w223371 ξ p.1 p.2.1 (w820613 p.1 p.2.1) (p.2.2 m)) ∪
    Finset.univ.image (fun p : B × Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) =>
      w432388 Φ fun m => w223371 ξ p.2.1 p.2.2.1 (u p.1) (p.2.2.2 m)) with w338346
  set G₂ : Finset K := w631282 ω lam ξ ∪ U ∪ U.image (·⁻¹) ∪ w577698 ∪
    Finset.univ.image (fun β => Φ.D (i β) (u β) / u β) with hG₂
  obtain ⟨R, hR, w797648⟩ := w803792 (w924144 ω lam)
  obtain ⟨G₀, C₀, hC₀⟩ := w956162 ξ o w938824 Φ.adjoin Φ.D
  set w049559 : ℝ := (((r : ℝ) + 2) * w560409 ω R) ^ Φ.n with w520178
  have w451674 : 1 ≤ w049559 := by
    have h1 : 1 ≤ w560409 ω R := w617355 ω R
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by have := (r.cast_nonneg : (0 : ℝ) ≤ r); linarith) h1)
  refine ⟨1, fun ε hε => ?_⟩
  obtain ⟨G₁, hG₁⟩ := w653367 P (v249888 P U) w532672 (fun f m => f.2.1 m) (fun f => f.2.2) ε hε
  refine ⟨G₁ ∪ G₀ ∪ G₂, fun d => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hG₁ d trivial
  refine ⟨|C₁| + ε * |C₀ d| + |d * Real.log w049559| + |2 * Φ.n * (d * Real.log R)|, ?_⟩
  intro F _ _ hd z w382856 w579332 t ⟨a, b, ht⟩
  subst ht hd
  have hA₁ : ∀ g ∈ G₁, g ∈ z.A := fun g hg => w382856 g (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl hg))))
  have hA₀ : ∀ g ∈ G₀, g ∈ z.A := fun g hg => w382856 g (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr hg))))
  have hA₂ : ∀ g ∈ G₂, g ∈ z.A := fun g hg => w382856 g (Finset.mem_union.2 (Or.inr hg))
  have w568790 : ∀ g ∈ w631282 ω lam ξ, g ∈ z.A := fun g hg => hA₂ g (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
      (Finset.mem_union.2 (Or.inl hg))))))))
  have w767853 : ∀ x ∈ U, x ∈ z.A := fun x hx => hA₂ x (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
      (Finset.mem_union.2 (Or.inr hx))))))))
  have w506899 : ∀ x ∈ U, x⁻¹ ∈ z.A := fun x hx => hA₂ _ (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
      (Finset.mem_image_of_mem _ hx)))))))
  have w441208 : ∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      w432388 Φ (fun m => w223371 ξ b β (w820613 b β) (τ m)) ∈ z.A := fun b β τ => hA₂ _ (by
    rw [hG₂]; refine Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr ?_)))
    rw [w338346]; exact Finset.mem_union.2 (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (b, β, τ)))))
  have w316768 : ∀ β (b : Fin (r + 1)) (β' : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      w432388 Φ (fun m => w223371 ξ b β' ((fun _ _ => u β) b β') (τ m)) ∈ z.A := fun β b β' τ => hA₂ _ (by
    rw [hG₂]; refine Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr ?_)))
    rw [w338346]; exact Finset.mem_union.2 (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ (β, b, β', τ)))))
  have w004919 : ∀ β, Φ.D (i β) (u β) / u β ∈ z.A := fun β => hA₂ _ (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ β))))
  have hUne : ∀ x ∈ U, x ≠ 0 → z.val x ≠ 0 := fun x hx h0 => v422543 z (w767853 x hx) (w506899 x hx) h0
  have hQ : ∀ q : ℚ, ((q : ℚ) : K) ∈ z.A := fun q => by simpa using w579332 (q : k)
  have w371892 : ∀ c ∈ w924144 ω lam, ∀ w : FinitePlace F, w ((R : F) * w978319 z w579332 c) ≤ 1 :=
    fun c hc => (w797648 F (w978319 z w579332) c hc).1
  have w486861 : ∀ c ∈ w924144 ω lam, ∀ v : InfinitePlace F, v (w978319 z w579332 c) ≤ R :=
    fun c hc => (w797648 F (w978319 z w579332) c hc).2
  have w884877 : z.val (ξ o) = 1 := by rw [w938824, v511997]
  set w403562 : Option B → F := fun β => β.elim 1 fun β => z.val (Φ.D (i β) (u β) / u β) with w610183
  set w916375 : Option B → Unit → F := fun β _ => β.elim 1 fun β => z.val (u β) with w391890
  have w950635 : ∀ v : InfinitePlace F, ∃ f : v249888 P U,
      Real.log (v (w403562 (a v))) ≤ Real.log w049559 + Real.log (v (z.val (P.w965591 (w532672 f)))) := by
    intro v
    have key : ∀ (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)),
        w111519 Φ lam q u₀ J → q ∈ z.A → (∀ b β, u₀ b β ∈ U) →
        (∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
          w432388 Φ (fun m => w223371 ξ b β (u₀ b β) (τ m)) ∈ z.A) →
        z.val q ≠ 0 → ∃ f : v249888 P U, v (z.val q) ≤ w049559 * v (z.val (P.w965591 (w532672 f))) := by
      intro q u₀ J hq w467187 w407711 w817069 w190203
      obtain ⟨b', β', τ, hle⟩ := w484971 hρ Φ lam z w579332 w568790 R w486861 q u₀ J hq w467187 w817069 v
      have w513829 : w432388 Φ (fun m => w223371 ξ b' β' (u₀ b' β') (τ m)) ≠ 0 := by
        intro h
        rw [h, v767216, map_zero, mul_zero] at hle
        exact (not_le.2 (InfinitePlace.pos_iff.2 w190203)) hle
      obtain ⟨f, hf⟩ := w037383 _ (fun m => w895963 b' β' _ (w407711 b' β') (τ m)) w513829
      refine ⟨f, ?_⟩
      have hfe : w532672 f = fun m => w223371 ξ b' β' (u₀ b' β') (τ m) := funext hf
      rw [hfe, hPJ]
      exact hle
    have w913212 : ∀ x y : ℝ, 0 < x → 0 ≤ y → x ≤ w049559 * y → Real.log x ≤ Real.log w049559 + Real.log y := by
      intro x y hx hy h
      have hy' : 0 < y := by
        rcases hy.lt_or_eq with hy' | hy'
        · exact hy'
        · rw [← hy', mul_zero] at h; linarith
      rw [← Real.log_mul (by linarith) hy'.ne']
      exact Real.log_le_log hx h
    by_cases hc : ∃ β, a v = some β ∧ z.val (Φ.D (i β) (u β) / u β) ≠ 0
    · obtain ⟨β, hβ, w713276⟩ := hc
      obtain ⟨f, hf⟩ := key _ _ _ (w072929 β) (w004919 β) (fun _ _ => w079495 β) (w316768 β) w713276
      refine ⟨f, ?_⟩
      rw [w610183, hβ]
      exact w913212 _ _ (InfinitePlace.pos_iff.2 w713276) (apply_nonneg v _) hf
    · have w823810 : Real.log (v (w403562 (a v))) = 0 := by
        rcases hav : a v with _ | β
        · simp [w610183]
        · have h0 : z.val (Φ.D (i β) (u β) / u β) = 0 := by
            by_contra h
            exact hc ⟨β, hav, h⟩
          simp [w610183, h0]
      obtain ⟨f, hf⟩ := key 1 w820613 Fin.succ w957610 (one_mem _) (fun b β => w723382 b β o) w441208
        (by rw [v511997]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [w823810]
      rw [v511997, map_one] at hf
      have := w913212 1 _ one_pos (apply_nonneg v _) hf
      rwa [Real.log_one] at this
  have w595136 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  have w362648 : ∀ (w : FinitePlace F) (p p' q' : Prop) [Decidable p] [Decidable p'] [Decidable q'],
      (p → p' ∨ q') → (if p then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        (if p' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          (if q' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w p p' q' _ _ _ h
    have := w595136 w
    by_cases hp : p
    · rw [if_pos hp]
      rcases h hp with h' | h'
      · rw [if_pos h']; split_ifs <;> linarith
      · rw [if_pos h' (c := q')]; split_ifs <;> linarith
    · rw [if_neg hp]; split_ifs <;> linarith
  have w447218 : ∀ w : FinitePlace F, 0 < w (R : F) := fun w => FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 hR.ne')
  have w142431 : ∀ (w : FinitePlace F) (x y : F), x ≠ 0 → w ((R : F) ^ (2 * Φ.n) * x) ≤ w y →
      Real.log (w x) ≤ 2 * Φ.n * Real.log (w (R : F))⁻¹ + Real.log (w y) := by
    intro w x y hx h
    have hx' : 0 < w x := FinitePlace.pos_iff.2 hx
    have hpos : 0 < w ((R : F) ^ (2 * Φ.n) * x) := by
      rw [map_mul, map_pow]; exact mul_pos (pow_pos (w447218 w) _) hx'
    have h2 := Real.log_le_log hpos h
    rw [map_mul, map_pow, Real.log_mul (pow_ne_zero _ (w447218 w).ne') hx'.ne', Real.log_pow] at h2
    rw [Real.log_inv]
    push_cast at h2 ⊢
    linarith
  set w497977 : FinitePlace F → Prop := fun w => ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) with hPb
  have w617162 : ∀ w : FinitePlace F, ∃ f : v249888 P U,
      Real.log (w (w403562 (b w))) -
          (if ∃ t, w (w916375 (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        2 * Φ.n * Real.log (w (R : F))⁻¹ + (Real.log (w (z.val (P.w965591 (w532672 f)))) -
          (if ∃ t, w (z.val (w532672 f t)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) +
          (if w497977 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w
    have key : ∀ (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)),
        w111519 Φ lam q u₀ J → q ∈ z.A → (∀ b β, u₀ b β ∈ U) →
        (∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
          w432388 Φ (fun m => w223371 ξ b β (u₀ b β) (τ m)) ∈ z.A) →
        z.val q ≠ 0 → ∃ (f : v249888 P U) (b' : Fin (r + 1)) (β' : Fin (r + 1) → Bool),
          (∀ m, w (z.val (w532672 f m)) ≠ 1 → w (z.val (u₀ b' β')) ≠ 1 ∨ w497977 w) ∧
          (∀ l, w (z.val (w185648 ξ b' β' l)) ≠ 1 → w497977 w) ∧
          Real.log (w (z.val q)) ≤ 2 * Φ.n * Real.log (w (R : F))⁻¹ +
            Real.log (w (z.val (P.w965591 (w532672 f)))) := by
      intro q u₀ J hq w467187 w407711 w817069 w190203
      obtain ⟨b', β', τ, hle, hunit⟩ := w614010 hρ Φ lam z w579332 w568790 R w371892 q u₀ J hq w467187 w817069 w
      have w513829 : w432388 Φ (fun m => w223371 ξ b' β' (u₀ b' β') (τ m)) ≠ 0 := by
        intro h
        rw [h, v767216, map_zero] at hle
        have hpos : 0 < w ((R : F) ^ (2 * Φ.n) * z.val q) :=
          FinitePlace.pos_iff.2 (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hR.ne')) w190203)
        linarith
      obtain ⟨f, hf⟩ := w037383 _ (fun m => w895963 b' β' _ (w407711 b' β') (τ m)) w513829
      have hfe : w532672 f = fun m => w223371 ξ b' β' (u₀ b' β') (τ m) := funext hf
      refine ⟨f, b', β', fun m hm => ?_, hunit, ?_⟩
      · rw [hfe] at hm
        beta_reduce at hm
        rcases Fin.eq_zero_or_eq_succ (τ m) with h | ⟨l, h⟩
        · rw [h] at hm
          exact Or.inl (by simpa [w223371] using hm)
        · rw [h] at hm
          exact Or.inr (hunit l (by simpa [w223371] using hm))
      · rw [hfe, hPJ]
        exact w142431 w _ _ w190203 hle
    by_cases hc : ∃ β, b w = some β ∧ z.val (Φ.D (i β) (u β) / u β) ≠ 0
    · obtain ⟨β, hβ, w713276⟩ := hc
      obtain ⟨f, b', β', w934459, -, w463900⟩ := key _ _ _ (w072929 β) (w004919 β) (fun _ _ => w079495 β) (w316768 β) w713276
      refine ⟨f, ?_⟩
      have hp := w362648 w (∃ t, w (z.val (w532672 f t)) ≠ 1) (∃ t : Unit, w (z.val (u β)) ≠ 1) (w497977 w)
        (fun ⟨m, hm⟩ => (w934459 m hm).imp (fun h => ⟨(), h⟩) id)
      have hj : w403562 (b w) = z.val (Φ.D (i β) (u β) / u β) := by simp only [w610183, hβ, Option.elim]
      have hpo : (if ∃ t, w (w916375 (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          (if ∃ t : Unit, w (z.val (u β)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        simp only [w391890, hβ, Option.elim]
      rw [hj, hpo]
      linarith
    · have w823810 : Real.log (w (w403562 (b w))) = 0 := by
        rcases hbw : b w with _ | β
        · simp [w610183]
        · have h0 : z.val (Φ.D (i β) (u β) / u β) = 0 := by
            by_contra h
            exact hc ⟨β, hbw, h⟩
          simp [w610183, h0]
      obtain ⟨f, b', β', w934459, w520452, w463900⟩ := key 1 w820613 Fin.succ w957610 (one_mem _) (fun b β => w723382 b β o) w441208
        (by rw [v511997]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [v511997, map_one, Real.log_one] at w463900
      have hp := w362648 w (∃ t, w (z.val (w532672 f t)) ≠ 1) False (w497977 w) (fun ⟨m, hm⟩ => by
        rcases w934459 m hm with h | h
        · exact Or.inr (w520452 o h)
        · exact Or.inr h)
      have hours : 0 ≤ (if ∃ t, w (w916375 (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        split_ifs
        · exact w595136 w
        · exact le_rfl
      rw [if_neg not_false] at hp
      rw [w823810]
      linarith
  choose a' ha' using w950635
  choose b' hb' using w617162
  have w576926 : ∀ (β : Option B) (t : Unit), w916375 β t ≠ 0 := by
    rintro (_ | β) t
    · simp [w391890]
    · simpa [w391890] using hUne (u β) (w079495 β) (hu0 β)
  have w630401 : ∀ (f : v249888 P U) m, z.val (w532672 f m) ≠ 0 := fun f m =>
    hUne _ (f.1 m).2 (f.2.1 m)
  have hsupp : (Function.support fun w : FinitePlace F => Real.log (w (R : F))⁻¹).Finite :=
    (FinitePlace.hasFiniteMulSupport (Nat.cast_ne_zero.2 hR.ne')).subset fun w hw h1 => hw (by
      simp only [Function.mem_mulSupport, not_not] at h1
      simp [h1])
  have w452133 : (Function.support fun w : FinitePlace F => 2 * (Φ.n : ℝ) * Real.log (w (R : F))⁻¹).Finite :=
    hsupp.subset fun w hw h1 => hw (by simp [h1])
  have w732554 : {w | w497977 w}.Finite := by
    have hfin : (⋃ l, {w : FinitePlace F | 1 < w (z.val (ξ l))}).Finite := by
      refine Set.finite_iUnion fun l => ?_
      by_cases hl : z.val (ξ l) = 0
      · refine Set.finite_empty.subset fun w hw => ?_
        have hlt : (1 : ℝ) < w (z.val (ξ l)) := hw
        rw [hl, map_zero] at hlt
        exact absurd hlt (by norm_num)
      · exact (FinitePlace.hasFiniteMulSupport hl).subset fun w hw => ne_of_gt hw
    refine hfin.subset fun w hw => ?_
    obtain ⟨l, hl⟩ := hw o w122053
    rw [w884877, map_one] at hl
    exact Set.mem_iUnion.2 ⟨l, hl⟩
  have hcmp := w167799 w403562 w916375 a b (fun f => z.val (P.w965591 (w532672 f)))
    (fun f m => z.val (w532672 f m)) a' b' w576926 w630401 (fun _ => Real.log w049559)
    (fun w => 2 * (Φ.n : ℝ) * Real.log (w (R : F))⁻¹) w452133 w497977 w732554 ha' (fun w => by convert hb' w)
  have w737560 := hC₁ F rfl z hA₁ hQ a' b'
  have hH := hC₀ F z hA₀ w579332
  try rw [← hP] at hH
  have w700477 := w782690.w198793 ω (fun l => z.val (ξ l)) o w884877 w122053 w497977 fun w h => h
  rw [w658724] at hcmp
  rw [← mul_finsum (fun w : FinitePlace F => Real.log (w (R : F))⁻¹) (2 * (Φ.n : ℝ))] at hcmp
  rw [w600397 hR] at hcmp
  exact w575994 hcmp w737560 w700477 hH hε (w466381 F)

end w387988.w430892
