module
public import P.M84017
public import P.M50812

@[expose] public section

noncomputable section

namespace w439130.V.w564828.v879065.w829855
open NumberField Module w351061 Filter Matrix Height

theorem w080727 {F : Type} [Field F] [NumberField F] (q : ℚ) : ht (q : F) = ht q := by
  have w619250 : (fun k => algebraMap ℚ F (![q, 1] k)) = ![(q : F), 1] := by
    funext k
    fin_cases k <;> simp
  have hmul : mulHeight₁ (q : F) = mulHeight₁ q ^ finrank ℚ F := by
    rw [mulHeight₁_eq_mulHeight, mulHeight₁_eq_mulHeight, ← w619250, w439130.v447140.v804606.w659254]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  simp only [ht, logHeight₁_eq_log_mulHeight₁, hmul, Real.log_pow, finrank_self, Nat.cast_one, div_one]
  field_simp

theorem w314103 {F Φ σ τ : Type} [Field F] [Fintype Φ] [Fintype σ] {ℓ : σ → F} {m : Φ → σ → F}
    {Q : Φ → F → Prop} (h : w937825 ℓ m Q) (E : τ → σ → F) {w336998 : τ → F} {m' : Φ → τ → F}
    (hℓ : ∀ a, w336998 a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) : w937825 w336998 m' Q := by
  obtain ⟨γ, hγ, hQ⟩ := h
  refine ⟨γ, fun a => ?_, hQ⟩
  simp only [hℓ, hγ, hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem w262170 {F Φ σ τ : Type} [Field F] [NumberField F] [Fintype Φ] [Fintype σ] {N : ℕ} {x : F}
    {ℓ : σ → F} {f : Φ → F} {m : Φ → σ → F} (h : w011663 N x ℓ f m) (E : τ → σ → F) {w336998 : τ → F}
    {m' : Φ → τ → F} (hℓ : ∀ a, w336998 a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) :
    w011663 N x w336998 f m' :=
  ⟨fun v => w314103 (h.1 v) E hℓ hm, fun w => w314103 (h.2 w) E hℓ hm⟩

theorem w687900 {Φ σ τ : Type} {E : Finset Nat.Primes} {Λ : ℝ} {f : Φ → ℚ} {m : Φ → σ → ℚ}
    (h : w545283 E Λ f m) (I : τ → σ) : w545283 E Λ f fun φ a => m φ (I a) := by
  refine ⟨fun φ a => h.1 φ (I a), fun q => ?_⟩
  obtain ⟨ρ, hρ, w192077, hm⟩ := h.2 q
  exact ⟨ρ ∘ I, fun hq => by rw [hρ hq]; rfl, fun a => w192077 (I a), fun φ a => hm φ (I a)⟩

theorem w101943 {L : Type} [Field L] {s n : ℕ} (M : Matrix (Fin s) (Fin n) L)
    (hM : ∀ g, M *ᵥ g = 0 → g = 0) : ∃ I : Fin n → Fin s, (M.submatrix I id).det ≠ 0 := by
  classical
  have hcols : LinearIndependent L M.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have w579418 : M *ᵥ g = 0 := by
      rw [← hg]
      ext b
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col, mul_comm]
    exact congrFun (hM g w579418)
  have hrank : M.rank = n := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcols, Fintype.card_fin]
  obtain ⟨κ, a, ha, w477261, hind⟩ := exists_linearIndependent' L M.row
  have : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n := by
    rw [← finrank_span_eq_card hind, w477261, ← Matrix.rank_eq_finrank_span_row, hrank]
  let σ : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ σ, ?_⟩
  have hli : LinearIndependent L (M.submatrix (a ∘ σ) id).row := hind.comp σ σ.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hli
  exact hli.ne_zero

theorem w612293 {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    {I : Fin n → Fin s} (hI : (M.submatrix I id).det ≠ 0) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero hI ?_
  ext a
  have := congrFun hg (I a)
  simpa [Matrix.mulVec, dotProduct] using this

theorem w939395 {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    (h : LinearIndependent L fun l b => M b l) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  funext l
  refine h g ?_ l
  rw [← hg]
  ext b
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem w495083 (values : v786994.w189488) {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] (𝔸 : w946322 U J F) {σ : Type} [Fintype σ] (x y : σ → 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i (∑ b, x b * y b) = ∑ b, 𝔸.val i (x b) * 𝔸.val i (y b) := by
  have hs := ((values U J F 𝔸).2.2.2.2.2.1 σ Finset.univ fun b => x b * y b)
  have hm : ∀ᶠ i in U, ∀ b, 𝔸.val i (x b * y b) = 𝔸.val i (x b) * 𝔸.val i (y b) :=
    eventually_all.2 fun b => 𝔸.val_mul (x b) (y b)
  filter_upwards [hs, hm] with i hi hmi
  rw [hi.1]
  exact Finset.sum_congr rfl fun b _ => hmi b

end w439130.V.w564828.v879065.w829855

namespace w439130.V.w564828.v879065
open NumberField Module w351061 Filter Matrix w829855

set_option maxHeartbeats 1000000 in
theorem w957232 : w829855 := by
  classical
  intro w210473 values points w363672 w719260 w211600 expansion free sum P 𝒰 d ε hε
  refine ⟨fun V => ?_⟩
  obtain ⟨w160621⟩ := w210473 V.U V.J (fun _ => ℚ) V.tendsto
  let 𝒮 : w192698 := ⟨V.U, V.J, V.tendsto, w160621, fun _ => ∅, 0, by simp⟩
  obtain ⟨j, hj, halg⟩ := w363672 V.U V.J V.F d w160621 V.𝔸 V.tendsto V.degree
  have hfg : (⊤ : IntermediateField ℚ P.K).FG :=
    ⟨Finset.univ.image P.x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact P.w501751⟩
  obtain ⟨X, K₁, _, _, _, 𝒯, ι₀, ι₁, hκ, hι, hj₁, hD⟩ := w719260 𝒮 V.𝔸.L j P.K V.ι hfg halg
  obtain ⟨n, B, _, t, u, A, S, G₁, N₁, hli, hA, hS, hbound⟩ := w211600 P 𝒰 X.K K₁ X.s 𝒯 ι₀
  obtain ⟨Φ, G₂, N₂, hN₂, hΦ, w354342⟩ :=
    expansion X.K K₁ X.s 𝒯 (Finset.univ.image fun p : B × Fin n => u p.1 p.2)
  obtain ⟨C, hC⟩ := sum n N₂ Φ.card hN₂
  set η : ℝ := ε / (8 * ((d : ℝ) + 1) * ((n : ℝ) + 1)) with w086375
  have hη : 0 < η := by positivity
  have w863501 : η * (8 * ((d : ℝ) + 1) * ((n : ℝ) + 1)) = ε := by rw [w086375]; field_simp
  set ε' : ℝ := ε / (4 * ((d : ℝ) + 1) * ((S.card : ℝ) + 1)) with w838778
  have hε' : 0 < ε' := by positivity
  have w505351 : ε' * (4 * ((d : ℝ) + 1) * ((S.card : ℝ) + 1)) = ε := by rw [w838778]; field_simp
  set M₀ : ℝ := 2 * ((d : ℝ) * |C| + d * N₁) / ε + 1 with w720105
  have w774707 : 0 ≤ M₀ := by positivity
  let E : Finset Nat.Primes := N₂.primeFactors.subtype Nat.Prime
  have hE : ∀ q : Nat.Primes, (q : ℕ) ∣ N₂ → q ∈ E := fun q hq =>
    Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨q.2, hq, hN₂.ne'⟩)
  have w749115 : ∀ᶠ i in 𝒮.U, ∑ q ∈ E, Real.log (q : ℕ) ≤ η * 𝒮.J i := by
    show ∀ᶠ i in (V.U : Filter ℕ), ∑ q ∈ E, Real.log (q : ℕ) ≤ η * V.J i
    filter_upwards [V.tendsto.eventually_ge_atTop ((∑ q ∈ E, Real.log (q : ℕ)) / η)] with i hi
    rw [div_le_iff₀ hη] at hi
    linarith
  obtain ⟨e, he, w937357⟩ := free 𝒮 X Φ (fun _ => E) η hΦ hη w749115
  let w525325 : Matrix (Fin X.s) (Fin n) K₁ := fun b l => 𝒯.D b (t l)
  obtain ⟨I₀, hI₀⟩ := w101943 w525325 (w939395 hli)
  let M : Matrix (Fin X.s) (Fin n) V.𝔸.L := e.map j * w525325.map ι₁
  have hM : ∀ g, M *ᵥ g = 0 → g = 0 := by
    intro g hg
    have w681963 : (e.map j).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero j).2 he
    have h1 : w525325.map ι₁ *ᵥ g = 0 :=
      Matrix.eq_zero_of_mulVec_eq_zero w681963 (by rw [Matrix.mulVec_mulVec]; exact hg)
    refine w612293 (I := I₀) ?_ g h1
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero ι₁).2 hI₀
  obtain ⟨I, hI⟩ := w101943 M hM
  set c : V.𝔸.L := (M.submatrix I id).det with w215133
  let w261411 : B → Matrix (Fin n) (Fin n) V.𝔸.L := fun β => M.submatrix I id * (A β).map ι₁
  have w453151 : ∀ β a k, w261411 β a k = ∑ b, j (e (I a) b) * ι₁ (𝒯.D b (u β k) / u β k) := by
    intro β a k
    simp only [w261411, M, w525325, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, id, ((hA β).2 k).2,
      map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have w557112 : ∀ β, (w261411 β).det = c * ι₁ (A β).det := fun β => by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    exact Matrix.det_mul _ _
  have w353327 : ∀ y : X.K, j (X.ι y) = ι₁ (algebraMap X.K K₁ y) := fun y => (RingHom.congr_fun hj₁ y).symm
  have w874352 : ∀ (φ : X.K) (b' : Fin X.s), j ((e *ᵥ X.w628129 X.D φ) b') =
      ∑ b, j (e b' b) * ι₁ (𝒯.D b (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ) := by
    intro φ b'
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, w156643.w628129, w353327, map_div₀, hD]
  let w991687 : Finset K₁ := G₁ ∪ G₂ ∪ (Finset.univ.image fun β => ι₀ (P.w965591 (𝒰.u β))) ∪
    (Finset.univ.image fun p : 𝒰.B × Fin P.n => ι₀ (𝒰.u p.1 p.2)) ∪ (Finset.univ.image fun β => (A β).det) ∪
    (Finset.univ.image fun p : B × Fin n => u p.1 p.2) ∪
    (Finset.univ.image fun p : B × Fin n × Fin X.s => 𝒯.D p.2.2 (u p.1 p.2.1) / u p.1 p.2.1) ∪
    (Φ.image (algebraMap X.K K₁)) ∪
    (Finset.univ.image fun p : Φ × Fin X.s => 𝒯.D p.2 (algebraMap X.K K₁ p.1) / algebraMap X.K K₁ p.1) ∪
    S.image (algebraMap X.K K₁)
  have w660186 : ∀ g, (g ∈ G₁ ∨ g ∈ G₂ ∨ g ∈ (Finset.univ.image fun β => ι₀ (P.w965591 (𝒰.u β))) ∨
      g ∈ (Finset.univ.image fun p : 𝒰.B × Fin P.n => ι₀ (𝒰.u p.1 p.2)) ∨
      g ∈ (Finset.univ.image fun β => (A β).det) ∨ g ∈ (Finset.univ.image fun p : B × Fin n => u p.1 p.2) ∨
      g ∈ (Finset.univ.image fun p : B × Fin n × Fin X.s => 𝒯.D p.2.2 (u p.1 p.2.1) / u p.1 p.2.1) ∨
      g ∈ (Φ.image (algebraMap X.K K₁)) ∨
      g ∈ (Finset.univ.image fun p : Φ × Fin X.s => 𝒯.D p.2 (algebraMap X.K K₁ p.1) / algebraMap X.K K₁ p.1) ∨
      g ∈ S.image (algebraMap X.K K₁)) → g ∈ w991687 := by
    intro g hg
    simp only [w991687, Finset.mem_union, or_assoc]
    exact hg
  have w161593 := values V.U V.J V.F V.𝔸
  have w675836 := values V.U V.J (fun _ => ℚ) w160621
  have e0 := points V.U V.J V.F V.𝔸 K₁ ι₁ w991687
  have e2 : ∀ᶠ i in V.U, V.𝔸.val i c ≠ 0 := w161593.2.2.2.1 c hI
  have w694113 : ∀ᶠ i in V.U, ∀ β, V.𝔸.val i (ι₁ (A β).det) ≠ 0 ∧ ∀ k, V.𝔸.val i (ι₁ (u β k)) ≠ 0 :=
    eventually_all.2 fun β => (w161593.2.2.2.1 _ ((map_ne_zero ι₁).2 (hA β).1)).and
      (eventually_all.2 fun k => w161593.2.2.2.1 _ ((map_ne_zero ι₁).2 ((hA β).2 k).1))
  have w033666 : ∀ᶠ i in V.U, ∀ β, V.𝔸.val i (w261411 β).det = ((w261411 β).map (V.𝔸.val i)).det ∧
      V.𝔸.val i (c * ι₁ (A β).det) = V.𝔸.val i c * V.𝔸.val i (ι₁ (A β).det) :=
    eventually_all.2 fun β => (w161593.2.2.2.2.2.2.2 (Fin n) (w261411 β)).and (V.𝔸.val_mul _ _)
  have w574061 : ∀ᶠ i in V.U, ∀ φ : Φ, w160621.val i (X.ι φ) ≠ 0 ∧
      ((w160621.val i (X.ι φ) : ℚ) : V.F i) = V.𝔸.val i (ι₁ (algebraMap X.K K₁ φ)) :=
    eventually_all.2 fun φ => (w675836.2.2.2.1 _ ((map_ne_zero X.ι).2 (hΦ φ φ.2))).and
      ((hj (X.ι φ)).mono fun i hi => by rw [← hi, w353327])
  have w586233 : ∀ᶠ i in V.U, ∀ β a k, V.𝔸.val i (w261411 β a k) =
      ∑ b, V.𝔸.val i (j (e (I a) b)) * V.𝔸.val i (ι₁ (𝒯.D b (u β k) / u β k)) :=
    eventually_all.2 fun β => eventually_all.2 fun a => eventually_all.2 fun k => by
      rw [w453151]
      exact w495083 values V.𝔸 (fun b => j (e (I a) b)) fun b => ι₁ (𝒯.D b (u β k) / u β k)
  have w734877 : ∀ᶠ i in V.U, ∀ (φ : Φ) a, ((w160621.val i ((e *ᵥ X.w628129 X.D (φ : X.K)) (I a)) : ℚ) : V.F i) =
      ∑ b, V.𝔸.val i (j (e (I a) b)) *
        V.𝔸.val i (ι₁ (𝒯.D b (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)) :=
    eventually_all.2 fun φ => eventually_all.2 fun a => by
      filter_upwards [hj ((e *ᵥ X.w628129 X.D (φ : X.K)) (I a)), w495083 values V.𝔸
        (fun b => j (e (I a) b)) fun b => ι₁ (𝒯.D b (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)] with i h1 h2
      rw [← h1, w874352, h2]
  have w089285 : ∀ᶠ i in V.U, ∀ c ∈ S, ht (w160621.val i (X.ι c)) ≤ ε' * V.J i ∧
      ((w160621.val i (X.ι c) : ℚ) : V.F i) = V.𝔸.val i (ι₁ (algebraMap X.K K₁ c)) :=
    (eventually_all_finset S).2 fun c hc =>
      (((X.mem_iff c).1 (by rw [← hκ]; exact hS c hc)) ε' hε').and
        ((hj (X.ι c)).mono fun i hi => by rw [← hi, w353327])
  have w931234 : ∀ᶠ i in V.U, M₀ ≤ V.J i := V.tendsto.eventually_ge_atTop M₀
  obtain ⟨i, ⟨z, hz⟩, ⟨a, b, w657095⟩, h2, h3, h4, h5, w911673, h7, w376869, w004267, w754179⟩ :=
    (e0.and (V.w865349.and (e2.and (w694113.and (w033666.and (w574061.and (w937357.and (w586233.and (w734877.and (w089285.and w931234)))))))))).exists
  have hG : ∀ g ∈ w991687, z.val g = V.𝔸.val i (ι₁ g) := fun g hg => (hz g hg).2
  have w118556 : w449595 (fun β => V.𝔸.val i (V.ι (P.w965591 (𝒰.u β))))
      (fun β k => V.𝔸.val i (V.ι (𝒰.u β k))) a b =
      w449595 (fun β => z.val (ι₀ (P.w965591 (𝒰.u β)))) (fun β k => z.val (ι₀ (𝒰.u β k))) a b := by
    congr 1
    · funext β
      rw [hG _ (w660186 _ (.inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun β => ι₀ (P.w965591 (𝒰.u β))) (Finset.mem_univ β))), ← hι,
        RingHom.comp_apply]
    · funext β k
      rw [hG _ (w660186 _ (.inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun p : 𝒰.B × Fin P.n => ι₀ (𝒰.u p.1 p.2)) (Finset.mem_univ (β, k)))), ← hι,
        RingHom.comp_apply]
  obtain ⟨a', b', w596599⟩ := hbound (V.F i) z
    (fun g hg => (hz g (w660186 g (.inl hg))).1) a b
  have hu : ∀ β k, u β k ∈ w991687 := fun β k => w660186 _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
    Finset.mem_image_of_mem (fun p : B × Fin n => u p.1 p.2) (Finset.mem_univ (β, k)))
  have hβ : ∀ β, z.val (A β).det ≠ 0 ∧ (∀ k, z.val (u β k) ≠ 0) ∧
      V.𝔸.val i c * z.val (A β).det = ((w261411 β).map (V.𝔸.val i)).det := fun β => by
    have w143579 : z.val (A β).det = V.𝔸.val i (ι₁ (A β).det) := hG _ (w660186 _ (.inr <| .inr <| .inr <| .inr <| .inl <|
      Finset.mem_image_of_mem (fun β => (A β).det) (Finset.mem_univ β)))
    refine ⟨by rw [w143579]; exact (h3 β).1, fun k => by rw [hG _ (hu β k)]; exact (h3 β).2 k, ?_⟩
    rw [w143579, ← (h4 β).2, ← w557112, (h4 β).1]
  have w100907 : ∀ β k, w011663 N₂ (z.val (u β k)) (fun a => (w261411 β).map (V.𝔸.val i) a k)
      (fun φ : Φ => ((w160621.val i (X.ι φ) : ℚ) : V.F i))
      (fun φ a => ((w160621.val i ((e *ᵥ X.w628129 X.D (φ : X.K)) (I a)) : ℚ) : V.F i)) := by
    intro β k
    have hx := w354342 (V.F i) z (fun g hg => (hz g (w660186 g (.inr <| .inl hg))).1) (u β k)
      (Finset.mem_image_of_mem (fun p : B × Fin n => u p.1 p.2) (Finset.mem_univ (β, k)))
    have hf : (fun φ : Φ => z.val (algebraMap X.K K₁ φ)) = fun φ : Φ => ((w160621.val i (X.ι φ) : ℚ) : V.F i) := by
      funext φ
      rw [(h5 φ).2, hG _ (w660186 _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (algebraMap X.K K₁) φ.2))]
    rw [hf] at hx
    refine w262170 hx (fun a b => V.𝔸.val i (j (e (I a) b))) (fun a => ?_) (fun φ a => ?_)
    · rw [Matrix.map_apply, h7 β a k]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hG _ (w660186 _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun p : B × Fin n × Fin X.s => 𝒯.D p.2.2 (u p.1 p.2.1) / u p.1 p.2.1)
          (Finset.mem_univ (β, k, b))))]
    · rw [w376869 φ a]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hG _ (w660186 _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun p : Φ × Fin X.s => 𝒯.D p.2 (algebraMap X.K K₁ p.1) / algebraMap X.K K₁ p.1)
          (Finset.mem_univ (φ, b))))]
  have hsum := hC (V.F i) B Φ (fun β => z.val (A β).det) (fun β k => z.val (u β k))
    (fun β => (w261411 β).map (V.𝔸.val i)) (V.𝔸.val i c) (fun φ => w160621.val i (X.ι φ))
    (fun φ a => w160621.val i ((e *ᵥ X.w628129 X.D (φ : X.K)) (I a))) E (2 * η * V.J i) (by simp) h2 hβ
    (fun φ => (h5 φ).1) hE (w687900 w911673 I) w100907 a' b'
  have w774704 : ∑ c ∈ S, ht (z.val (algebraMap X.K K₁ c)) ≤ S.card * (ε' * V.J i) := by
    calc ∑ c ∈ S, ht (z.val (algebraMap X.K K₁ c)) ≤ ∑ _c ∈ S, ε' * V.J i := by
          refine Finset.sum_le_sum fun c hc => ?_
          rw [hG _ (w660186 _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
            Finset.mem_image_of_mem (algebraMap X.K K₁) hc)), ← (w004267 c hc).2, w080727]
          exact (w004267 c hc).1
      _ = S.card * (ε' * V.J i) := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [w118556] at w657095
  rw [V.degree i] at w596599 hsum
  have w632629 : 0 ≤ V.J i := w774707.trans w754179
  have w456038 : (d : ℝ) * (n * (2 * η * V.J i)) ≤ ε / 4 * V.J i := by
    have h := mul_nonneg (mul_nonneg hη.le (by positivity : (0 : ℝ) ≤ d + n + 1)) w632629
    have h' : η * (8 * ((d : ℝ) + 1) * ((n : ℝ) + 1)) * V.J i = ε * V.J i := by rw [w863501]
    linarith
  have w475049 : (d : ℝ) * (S.card * (ε' * V.J i)) ≤ ε / 4 * V.J i := by
    have h := mul_nonneg (mul_nonneg hε'.le (by positivity : (0 : ℝ) ≤ d + S.card + 1)) w632629
    have h' : ε' * (4 * ((d : ℝ) + 1) * ((S.card : ℝ) + 1)) * V.J i = ε * V.J i := by rw [w505351]
    linarith
  have w140021 : ε / 2 * M₀ = d * |C| + d * N₁ + ε / 2 := by
    rw [w720105]
    field_simp
  have w303567 : ε / 2 * M₀ ≤ ε / 2 * V.J i := mul_le_mul_of_nonneg_left w754179 (by positivity)
  have w385885 : (d : ℝ) * C ≤ d * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) (Nat.cast_nonneg d)
  have w317364 := mul_le_mul_of_nonneg_left w774704 (Nat.cast_nonneg (α := ℝ) d)
  linarith [w657095, w596599, hsum, w456038, w475049, w140021, w303567, w385885, w317364]

end w439130.V.w564828.v879065
