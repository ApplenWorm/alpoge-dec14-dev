module
public import P.M66245

@[expose] public section

noncomputable section
namespace w439130.V.w618655.Field
open w351061 NumberField Height MvPolynomial Module
open Fintype (card)

section Values
variable {K F : Type} [Field K] [Field F]

private theorem w557432 (z : v294081 K F) {x : K} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := by
  unfold v294081.val; simp [h]

private theorem v767216 (z : v294081 K F) : z.val 0 = 0 := by
  rw [w557432 z (zero_mem _)]; exact map_zero z.φ

private theorem v511997 (z : v294081 K F) : z.val 1 = 1 := by
  rw [w557432 z (one_mem _)]; exact map_one z.φ

private theorem v422543 (z : v294081 K F) {x : K} (hx : x ≠ 0) (h : x ∈ z.A) (h' : x⁻¹ ∈ z.A) :
    z.val x ≠ 0 := by
  have key : z.φ ⟨x, h⟩ * z.φ ⟨x⁻¹, h'⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hx)
  rw [w557432 z h]; exact left_ne_zero_of_mul_eq_one key

end Values

section Bounds
variable {G G' : ℕ → ℕ}

private theorem w914967 (hG : w767388 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem w424165 (hG : w767388 G) (b : ℕ) : b ≤ G b := by
  nlinarith [w914967 hG b]

private theorem w496146 (hG : w767388 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') := Function.id_le_iterate_of_id_le (w424165 hG) k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

private theorem w616064 (hL : Lift G G') {k b b' : ℕ} (hk : k ≤ 99) (hb : b ≤ b') :
    G^[k] b ≤ G' b' :=
  (w496146 hL.1 hk hb).trans (hL.2 b')

private theorem w522362 (hG : w767388 G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ 6 * x ≤ G^[i + 1] b := by
  have h := w914967 hG (G^[i] b)
  have hxy := Nat.mul_le_mul hx hy
  rw [Function.iterate_succ_apply']
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

end Bounds

section w991617

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w586498 h hb, he⟩

private theorem w587752 {g g' : ℕ} {X : v386368} {τ γ ι : Type} [Fintype τ] [Fintype γ]
    [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (h : g ≤ g') (hS : v686540 g X y c w) :
    v686540 g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans h, fun j => w968506 h (hS.size.1 j),
    fun l => w968506 h (hS.size.2.1 l), fun i => w968506 h (hS.size.2.2 i)⟩

private theorem w011160 {g : ℕ} {τ K : Type} [Field K] {y : τ → K} {S S' : Finset K}
    (h : w133511 g y S) (hS : S' ⊆ S) : w133511 g y S' :=
  ⟨(Finset.card_le_card hS).trans h.1, fun x hx => h.2 x (hS hx)⟩

private abbrev w328027 (X : v386368) {τ : Type} [Fintype τ] (y : τ → X.K)
    (h : AlgebraicIndependent ℚ y) : w198150 where
  K := X.K
  τ := τ
  y := y
  indep := h

end w991617

private theorem w110889 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] {d : ι → Derivation ℚ K K} {u : ι → K} (h : w693344 d u ≠ 0) (i : ι) :
    u i ≠ 0 := by
  intro hi
  apply h
  unfold w693344
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [hi]

private theorem w652693 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ}
    {t : σ → F} (h : e ≤ e') (hr : w739731 e r t) : w739731 e' r t := by
  obtain ⟨H, h0, hd, hc, he⟩ := hr
  exact ⟨H, h0, hd.trans h, hc, he⟩

private theorem w564298 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F)))

private theorem w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht; positivity

private abbrev w956067 (X : v386368) {K₀ B : Type} [Field K₀] (ι : K₀ →+* X.K) {n : ℕ}
    (u : B → Fin n → K₀) : Type :=
  {p : B × (Fin X.s → Fin n) // w693344 X.D (ι ∘ u p.1 ∘ p.2) ≠ 0}

section Arithmetic

private theorem w421959 {Λ J K t s n g : ℝ} (w905757 : Λ ≤ J) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hn : n ≤ g)
    (w513829 : 0 ≤ J) (ht : t ≤ K * (1 + s)) (hs : Λ * s ≤ n * J) : Λ * t ≤ K * (1 + g) * J := by
  have h1 := mul_le_mul_of_nonneg_left ht hΛ
  have h2 := mul_le_mul_of_nonneg_left
    (add_le_add w905757 (hs.trans (mul_le_mul_of_nonneg_right hn w513829))) hK
  linarith

private theorem w927041 {Λ J N K s m : ℝ} (w905757 : Λ ≤ J) (hN : 0 ≤ N) (w439717 : 0 ≤ K * J)
    (hm : m ≤ N) (hs : Λ * s ≤ m * (K * J)) : Λ * (N + s) ≤ (N + N * K) * J := by
  have h1 := mul_le_mul_of_nonneg_right hm w439717
  have h2 := mul_le_mul_of_nonneg_right w905757 hN
  linarith

private theorem w123199 {Λ J M A k : ℝ} (hΛ : 0 < Λ) (hk : 0 ≤ k) (w513829 : 0 ≤ J)
    (hM : k * M ≤ Λ) (hA : Λ * A ≤ M * J) : k * A ≤ J := by
  refine le_of_mul_le_mul_left ?_ hΛ
  have h1 := mul_le_mul_of_nonneg_left hA hk
  have h2 := mul_le_mul_of_nonneg_right hM w513829
  linarith

private theorem w643045 {d J k S S' A : ℝ} (hd : 0 < d) (hk : 0 < k) (h : d * J ≤ k * S)
    (h' : S ≤ S' + d * A) (hA : 2 * k * A ≤ J) : 1 / (2 * k) * d * J ≤ S' := by
  rw [mul_assoc, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left h' hk.le
  have h2 := mul_le_mul_of_nonneg_left hA hd.le
  linarith

private theorem w463843 {t K s₁ s₂ a b g J : ℝ} (hK : 0 ≤ K) (w513829 : 1 ≤ J)
    (ht : t ≤ K * (1 + (s₁ + s₂))) (h₁ : s₁ ≤ a * J) (h₂ : s₂ ≤ b * J) (hab : a + b ≤ g) :
    t ≤ K * (g + 1) * J := by
  have h3 := mul_le_mul_of_nonneg_right hab (by linarith : (0 : ℝ) ≤ J)
  have h4 := mul_le_mul_of_nonneg_left (by linarith : 1 + (s₁ + s₂) ≤ (g + 1) * J) hK
  linarith

end Arithmetic

private theorem w562100 {G : ℕ → ℕ} (hG : w767388 G) (gate : w284779 G) (g : ℕ) (X : v386368)
    {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K)
    (hS : v686540 g X y c w) (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K) (hB : card B ≤ g)
    (hξ : ∀ β i, w854558 g y (ξ β i)) (hj : ∀ β, w693344 X.D (ξ β) ≠ 0) :
    ∃ 𝒢 : Finset X.K, w133511 (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : v294081 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
          G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g₂ * ht (z.val (c j)) ≤ J) →
          (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b, δ * finrank ℚ F * J ≤
            w449595 (fun β => z.val (w693344 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          w739731 (G g₁) (r * J) fun i => z.val (X.T i) := by
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
    intro g₁ δ C _ hδ _ F _ _ g₂ r _ _ z J _ w513829 _ _ a b hle
    have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    have h1 : (fun β => z.val (w693344 X.D (ξ β))) = fun _ => 1 := by
      funext β; rw [w693344, Matrix.det_isEmpty, v511997]
    rw [h1] at hle
    have h0 : w449595 (fun _ : B => (1 : F)) (fun β i => z.val (ξ β i)) a b = 0 := by
      simp [w449595]
    have w522544 : 0 < δ := by
      by_contra h; push Not at h; nlinarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
    have w417284 : (1 : ℝ) ≤ G g₂ := by exact_mod_cast (by nlinarith [w914967 hG g₂] : 1 ≤ G g₂)
    have hJ1 : 1 ≤ J := by nlinarith [w564298 F]
    rw [h0] at hle
    exact absurd hle (not_le.mpr (by positivity))
  · exact gate g X τ γ ι y c w hS hs B ξ hB hξ hj

theorem w694943 : w572251 := by
  intro compare G G' hL w727006 w129731 contraction gate g X τ γ μ _ _ _ y c w hS K₀ _ _ hfg ι n w107538
    T₀ hT B _ u hnB hu w083319
  classical
  have hG := hL.1
  have hcard := hS.card_le
  have hg0 : g ≤ G g := w424165 hG g
  obtain ⟨ψ, Sc, w765223, w914391, w643354, w859716, hcon⟩ :=
    contraction g X τ γ μ y c w hS K₀ hfg ι n w107538 T₀ hT B u hnB hu w083319
  have w509288 : card (w956067 X ι u) ≤ G g := by
    calc card (w956067 X ι u) ≤ card (B × (Fin X.s → Fin n)) := Fintype.card_subtype_le _
      _ = card B * n ^ X.s := by simp [Fintype.card_prod]
      _ ≤ (g + 2) * (g + 2) ^ (g + 1) :=
          Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans
            (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = (g + 2) ^ (g + 2) := by ring
      _ ≤ G g := hG.2 g
  obtain ⟨w811655, w459158, hgate⟩ := w562100 hG gate (G g) X y c w (w587752 hg0 hS) (w956067 X ι u)
    (fun β => ι ∘ u β.1.1 ∘ β.1.2) w509288 (fun β i => w968506 hg0 (hu _ _)) fun β => β.2
  obtain ⟨w619187, w479281, hR1⟩ := w129731 (w328027 X y hS.indep) (G g) γ c Sc
    ⟨show card τ ≤ _ by omega, by omega, fun j => w968506 hg0 (hS.size.1 j)⟩
    (w011160 w914391 w859716) fun f hf => by have h := w643354 f hf; rw [hS.base] at h; exact h
  have hgg : g ≤ G (G g) := hg0.trans (w424165 hG _)
  obtain ⟨w568107, w306604, w043364⟩ := w129731 (w328027 X y hS.indep) (G (G g)) (γ ⊕ μ) (Sum.elim c w) w811655
    ⟨show card τ ≤ _ by omega, by simp only [Fintype.card_sum]; omega,
      fun l => w968506 hgg (l.rec (hS.size.1 ·) (hS.size.2.1 ·))⟩
    w459158 fun f _ => by
      have h : f ∈ (⊤ : IntermediateField ℚ X.K) := IntermediateField.mem_top
      rw [← hS.top] at h; exact h
  obtain ⟨U, w079495, w141772, hU, hUcard⟩ : ∃ U : Finset X.K, (∀ a i, ι (u a i) ∈ U) ∧
      (∀ a, ι (w693344 w107538 (u a)) ∈ U) ∧ (∀ x ∈ U, x ≠ 0 ∧ w854558 g y x) ∧
      U.card ≤ g * g + g := by
    refine ⟨Finset.univ.image (fun q : B × Fin n => ι (u q.1 q.2)) ∪
      Finset.univ.image (fun a => ι (w693344 w107538 (u a))), fun a i => Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (a, i))), fun a => Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ a)), ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨q, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨(map_ne_zero ι).mpr (w110889 (w083319 q.1).1 q.2), hu q.1 q.2⟩
      · exact ⟨(map_ne_zero ι).mpr (w083319 a).1, (w083319 a).2⟩
    · calc _ ≤ _ + _ := Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset (B × Fin n)).card + (Finset.univ : Finset B).card :=
            add_le_add Finset.card_image_le Finset.card_image_le
        _ = card B * n + card B := by simp
        _ ≤ g * g + g := by gcongr <;> omega
  have hi : ∀ i, 1 ≤ i → G g ≤ G^[i] g := fun i h1 =>
    w496146 (i := 1) hG h1 le_rfl
  have w756327 : G g ≤ G (G g) := hi 2 (by norm_num)
  have w486045 : G g ≤ G (G (G g)) := hi 3 (by norm_num)
  have w398654 : G (G g) ≤ G (G (G g)) := w496146 (i := 2) (j := 3) hG (by norm_num) le_rfl
  have w859157 : g * g + g ≤ G (G (G g)) := le_trans (by nlinarith [w914967 hG g]) w486045
  have hg1 : 2 * (g + 1) ≤ G g := by nlinarith [w914967 hG g]
  refine ⟨w765223 ∪ w811655 ∪ w619187 ∪ w568107 ∪ U ∪ U.image (·⁻¹), ⟨?_, ?_⟩, ?_⟩
  · calc _ ≤ w765223.card + w811655.card + w619187.card + w568107.card + U.card + (U.image (·⁻¹)).card := by
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          exact Finset.card_union_le _ _
      _ ≤ 6 * G (G (G g)) := by
          have := Finset.card_image_le (s := U) (f := (·⁻¹))
          have := w914391.1
          have := w459158.1
          have := w479281.1
          have := w306604.1
          omega
      _ ≤ G^[4] g := (w522362 (i := 3) hG le_rfl le_rfl).2.2
      _ ≤ G' g := w616064 hL (by norm_num) le_rfl
  · intro x hx
    obtain hx | hx | hx | hx | hx | hx :
        x ∈ w765223 ∨ x ∈ w811655 ∨ x ∈ w619187 ∨ x ∈ w568107 ∨ x ∈ U ∨ x ∈ U.image (·⁻¹) := by
      simpa only [Finset.mem_union, or_assoc] using hx
    · exact w968506 (w616064 (k := 1) hL (by norm_num) le_rfl) (w914391.2 x hx)
    · exact w968506 (w616064 (k := 2) hL (by norm_num) le_rfl) (w459158.2 x hx)
    · exact w968506 (w616064 (k := 2) hL (by norm_num) le_rfl) (w479281.2 x hx)
    · exact w968506 (w616064 (k := 3) hL (by norm_num) le_rfl) (w306604.2 x hx)
    · exact w968506 (w616064 (k := 0) hL (by norm_num) le_rfl) (hU x hx).2
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
      exact w968506 (w616064 (k := 1) hL (by norm_num) le_rfl)
        (w727006.1 (w328027 X y hS.indep) g x' x' (hU x' hx').2 (hU x' hx').2).2.2.2.1
  intro F _ _ g' r hg' hr z J h𝒢 hdisc w277847 w976717 a b hab
  have w100591 : ∀ f ∈ w765223, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
      Finset.mem_union_left _ hf
  have w931373 : ∀ f ∈ w811655, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
      Finset.mem_union_right _ hf
  have w922698 : ∀ f ∈ w619187, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_right _ hf
  have hz2 : ∀ f ∈ w568107, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_right _ hf
  have w453528 : ∀ x ∈ U, z.val x ≠ 0 := fun x hx => v422543 z (hU x hx).1
    (h𝒢 x (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
    (h𝒢 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, (G' g' : ℝ) = Λ := ⟨_, rfl⟩
  rw [hΛ] at hdisc w277847
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have w453616 : (1 : ℝ) ≤ Λ := by
    rw [← hΛ]
    exact_mod_cast le_trans (by nlinarith [w914967 hG g'] : 1 ≤ G g')
      (w616064 (k := 1) hL (by norm_num) le_rfl)
  have w905757 : Λ ≤ J := by
    have := mul_le_mul_of_nonneg_left (by linarith [w564298 F] :
      (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|) (by linarith : (0 : ℝ) ≤ Λ)
    linarith
  have hJ1 : 1 ≤ J := w453616.trans w905757
  have w060380 : ∀ j, ht (z.val (c j)) ≤ J := fun j =>
    le_trans (le_mul_of_one_le_left (w552000 _) w453616) (w277847 j)
  obtain ⟨hψ, w533221⟩ := hcon F z w100591
  obtain ⟨a', b', hab'⟩ := compare F B (w956067 X ι u) (Fin n) (Fin X.s) Sc
    (fun β => z.val (ι (w693344 w107538 (u β)))) (fun β i => z.val (ι (u β i)))
    (fun β => z.val (w693344 X.D (ι ∘ u β.1.1 ∘ β.1.2))) (fun β i => z.val ((ι ∘ u β.1.1 ∘ β.1.2) i))
    (fun k => z.val k) (z.val ψ) (G g) hψ (fun β => w453528 _ (w141772 β)) (fun β i => w453528 _ (w079495 β i))
    (fun v m hm hk β => by
      obtain ⟨e, w713276, h1, h2⟩ := w533221 v m hm (fun x hx => hk ⟨x, hx⟩) β
      exact ⟨⟨(β, e), fun h0 => w713276 ((congrArg z.val h0).trans (v767216 z))⟩,
        fun i' => ⟨e i', rfl⟩, h1, h2⟩) a b
  have hγ : (card γ : ℝ) ≤ g := by exact_mod_cast (by omega : card γ ≤ g)
  have w890153 : Λ * ∑ j, ht (z.val (c j)) ≤ card γ * J := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => w277847 j
      _ = card γ * J := by simp
  have hSc : Λ * ∑ k : Sc, ht (z.val k) ≤ Sc.card * (G (G g) * (1 + g) * J) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _k : Sc, (G (G g) * (1 + g) * J : ℝ) := Finset.sum_le_sum fun k _ =>
          w421959 w905757 (by linarith) (Nat.cast_nonneg _) hγ (by linarith)
            (hR1 F z w922698 k k.2) w890153
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hA := w927041 w905757 (Nat.cast_nonneg (G g))
    (mul_nonneg (by positivity) (by linarith)) (by exact_mod_cast (w011160 w914391 w859716).1) hSc
  have hN1 : 2 * (g + 1) * (G g + G g * (G (G g) * (1 + g))) ≤ G' g' := by
    have w087246 : G (G g) * (1 + g) ≤ G^[3] g :=
      (w522362 (i := 2) hG le_rfl ((by omega : 1 + g ≤ G g).trans w756327)).2.1
    have w105579 : G g * (G (G g) * (1 + g)) ≤ G^[4] g :=
      (w522362 (i := 3) hG (hi 3 (by norm_num)) w087246).2.1
    have w358612 : G g + G g * (G (G g) * (1 + g)) ≤ G^[5] g :=
      (w522362 (i := 4) hG (hi 4 (by norm_num)) w105579).1
    have w862949 : 2 * (g + 1) * (G g + G g * (G (G g) * (1 + g))) ≤ G^[6] g :=
      (w522362 (i := 5) hG (hg1.trans (hi 5 (by norm_num))) w358612).2.1
    exact w862949.trans (w616064 hL (by norm_num) (by omega))
  have w061437 : 2 * ((g : ℝ) + 1) * (G g + G g * (G (G g) * (1 + g))) ≤ Λ := by
    rw [← hΛ]; exact_mod_cast hN1
  have hA2 := w123199 (by linarith) (by positivity) (by linarith) w061437 hA
  have w657095 := w643045 hd (by positivity) hab hab' hA2
  have hC : ∀ f ∈ w811655, ht (z.val f) ≤ ((G (G (G g)) * (g + 1) : ℕ) : ℝ) * J := by
    intro f hf
    have h1 := w043364 F z hz2 f hf
    rw [Fintype.sum_sum_type] at h1
    have h2 : ∑ j, ht (z.val (c j)) ≤ card γ * J := by
      calc _ ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => w060380 j
        _ = card γ * J := by simp
    have h3 : ∑ l, ht (z.val (w l)) ≤ card μ * J := by
      calc _ ≤ ∑ _l : μ, J := Finset.sum_le_sum fun l _ => w976717 l
        _ = card μ * J := by simp
    have w500086 : (card γ : ℝ) + card μ ≤ g := by exact_mod_cast (by omega : card γ + card μ ≤ g)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact w463843 (Nat.cast_nonneg _) hJ1 h1 h2 h3 w500086
  have w360284 : G (G^[4] g + g') ≤ G' g' := by
    have h5 : G^[4] g + g' ≤ G^[5] g' := (w522362 (i := 4) hG
      (w496146 hG le_rfl (by omega))
      (w496146 (i := 0) hG (by norm_num) le_rfl)).1
    calc G (G^[4] g + g') ≤ G (G^[5] g') := hG.1 h5
      _ = G^[6] g' := (Function.iterate_succ_apply' G 5 g').symm
      _ ≤ G' g' := w616064 hL (by norm_num) le_rfl
  have w873949 : (G (G^[4] g + g') : ℝ) ≤ Λ := by rw [← hΛ]; exact_mod_cast w360284
  have hr0 : 0 ≤ r := by
    by_contra h
    push Not at h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') h.le]
  have hδ1 : (1 : ℝ) ≤ (G^[4] g : ℕ) * (1 / (2 * (g + 1 : ℝ))) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hg1.trans (hi 4 (by norm_num))
  have w821773 : ((G (G (G g)) * (g + 1) : ℕ) : ℝ) ≤ (G^[4] g : ℕ) := by
    have h : G (G (G g)) * (g + 1) ≤ G^[4] g := (w522362 (i := 3) hG le_rfl
      ((by omega : g + 1 ≤ G g).trans (hi 3 (by norm_num)))).2.1
    exact_mod_cast h
  have hr1 : (1 : ℝ) ≤ ((G^[4] g + g' : ℕ) : ℝ) * r := by
    rw [Nat.cast_add, add_mul]
    linarith [mul_nonneg (Nat.cast_nonneg (G^[4] g) : (0 : ℝ) ≤ _) hr0]
  have w417391 : (G (G^[4] g + g') : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J :=
    (mul_le_mul_of_nonneg_right w873949 (by linarith [w564298 F])).trans hdisc
  have hc1 : ∀ j, (G (G^[4] g + g') : ℝ) * ht (z.val (c j)) ≤ J := fun j =>
    (mul_le_mul_of_nonneg_right w873949 (w552000 _)).trans (w277847 j)
  have hd' : G^[4] g + finrank ℚ F ≤ G^[4] g + g' := by omega
  have hrel := hgate (G^[4] g) (1 / (2 * (g + 1 : ℝ))) ((G (G (G g)) * (g + 1) : ℕ) : ℝ)
    (hi 4 (by norm_num)) hδ1 w821773 F (G^[4] g + g') r hd' hr1 z J w931373 w417391 hc1 hC
    a' b' w657095
  rw [← Function.iterate_succ_apply' G 4 g] at hrel
  exact w652693 (w616064 hL (by norm_num) le_rfl) hrel

end w439130.V.w618655.Field
