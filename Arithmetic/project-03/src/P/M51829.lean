module
public import P.M09629
public import P.M68273

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111
  w683752

section w075803
variable {F : Type} [Field F] [NumberField F]

private theorem w324144 (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w079567 (P : F[X][X]) : 0 ≤ v319926 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => w324144 _

end w075803

private theorem w135283 {α : Type} {T A : Set α} {c d e : ℕ} (hA : A.encard ≤ c)
    (hT : (e : ℕ∞) < T.encard) (hcd : c + d ≤ e) : (d : ℕ∞) < (T \ A).encard := by
  by_contra h'
  have h := not_lt.mp h'
  have h1 : T.encard ≤ (T \ A).encard + A.encard := by
    calc T.encard ≤ (T \ A ∪ A).encard := Set.encard_le_encard fun x hx => by
          by_cases hxA : x ∈ A
          · exact Or.inr hxA
          · exact Or.inl ⟨hx, hxA⟩
      _ ≤ _ := Set.encard_union_le _ _
  have h2 : (d : ℕ∞) + c ≤ e := by rw [add_comm]; exact_mod_cast hcd
  exact absurd hT (not_lt.mpr (h1.trans ((add_le_add h hA).trans h2)))

section Growth
variable {G : ℕ → ℕ}

private theorem w833966 (hG : w767388 G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private theorem w668787 (hG : w767388 G) (i b : ℕ) : b ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (w833966 hG _).le

private theorem w456153 (hG : w767388 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := (hG.1.iterate i) hb
    _ ≤ G^[d] (G^[i] b') := w668787 hG d _
    _ = G^[i + d] b' := by rw [add_comm, Function.iterate_add_apply]

private theorem w802681 (hG : w767388 G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (w833966 hG _))

private theorem w725504 (hG : w767388 G) {x i j b b' : ℕ} (h : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  h.trans (w456153 hG hij hb)

private theorem w143973 (hG : w767388 G) (i b : ℕ) :
    (G^[i] b + 2) ^ (G^[i] b + 2) ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact hG.2 _

private theorem w606342 (hG : w767388 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b := by
  have hx' := w725504 hG hx (le_max_left i j) le_rfl
  have hy' := w725504 hG hy (le_max_right i j) le_rfl
  have h := w143973 hG (max i j) b
  set m := G^[max i j] b
  have : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private theorem w159407 (hG : w767388 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b := by
  have hx' := w725504 hG hx (le_max_left i j) le_rfl
  have hy' := w725504 hG hy (le_max_right i j) le_rfl
  have h := w143973 hG (max i j) b
  set m := G^[max i j] b
  have : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have : x * y ≤ m * m := Nat.mul_le_mul hx' hy'
  nlinarith

private theorem w482516 (hG : w767388 G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact hG.1 hx

end Growth

section Arith

private theorem w645148 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {g g' : ℕ} {H H' : ℝ} (h : v208099 F t y g H f) (hg : g ≤ g') (hH : H ≤ H') :
    v208099 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, w259668, w318764, w081617, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, w259668.trans hg,
    fun i j => (w318764 i j).trans hH, fun j => (w081617 j).trans hH, he⟩

private theorem w587752 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : v354052 F K} {P : F[X][X]} {y : K} {g g' : ℕ} {H : ℝ} (h : v686540 𝓑 P y g H) (hg : g ≤ g') :
    v686540 𝓑 P y g' H where
  w482450 := h.w482450
  model := h.model
  degree := ⟨h.degree.1.trans hg, fun i => (h.degree.2 i).trans hg⟩
  height_le := h.height_le
  smooth := h.smooth
  integral := h.integral
  integral_inv := h.integral_inv
  card_le := h.card_le.trans hg
  w119525 := fun l => (h.w119525 l).trans hg
  basis := fun l => ⟨w645148 (h.basis l).1 hg le_rfl, w645148 (h.basis l).2 hg le_rfl⟩
  table := h.table

private theorem w811623 {τ L : Type} [CommRing L] {w : τ → L} {x : L} {g g' : ℕ}
    (h : w913216 g w x) (hg : g ≤ g') : w913216 g' w x := by
  obtain ⟨a, b, ha, hb, w055743, he⟩ := h
  have hp : 2 ^ g ≤ 2 ^ g' := Nat.pow_le_pow_right (by norm_num) hg
  exact ⟨a, b, ⟨ha.1.trans hg, ha.2.trans hp⟩, ⟨hb.1.trans hg, hb.2.trans hp⟩, w055743, he⟩

private theorem w013651 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : v354052 F K} {y t₀ y₀ : K} {a b H H₁ : ℝ} {O : v566686 F K}
    (hT : w733139 𝓑 y t₀ y₀ a H₁ O) (w774704 : ht (v080867 O t₀) ≤ H) (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hH : 0 ≤ H) (hH₁ : H₁ ≤ b * (1 + H)) (w439348 : 0 ≤ H₁) :
    w712604 𝓑 y (a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) * (1 + H)) O := by
  obtain ⟨hD, w557112, -, hmem, hy, w931269, hτ, -, -⟩ := hT
  refine ⟨hD, w557112, fun f hf => ⟨hmem f hf, ?_⟩⟩
  set u := 1 + H
  have hu : 1 ≤ u := by linarith
  have w106396 := w324144 (v080867 O 𝓑.t)
  have w285138 := w324144 (v080867 O y)
  have w778853 : ht (v080867 O 𝓑.t) ≤ a * (b + 2) * u := by
    have : 1 + H₁ + ht (v080867 O t₀) ≤ (b + 2) * u := by nlinarith
    nlinarith
  have w468464 : ht (v080867 O y) ≤ a * (1 + b + a * (b + 2)) * u := by
    have : 1 + H₁ + ht (v080867 O 𝓑.t) ≤ (1 + b + a * (b + 2)) * u := by nlinarith
    nlinarith
  have w441309 : 1 + H₁ + ht (v080867 O 𝓑.t) + ht (v080867 O y) ≤
      (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) * u := by nlinarith
  have hc1 : 0 ≤ a * (b + 2) := by positivity
  have w009678 : 0 ≤ a * (1 + b + a * (b + 2)) := by positivity
  rcases hf with rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · nlinarith
  · nlinarith
  · nlinarith [(w931269 l).1]
  · nlinarith [(w931269 l).2]

end Arith

private theorem w420244 {G G' N : ℕ → ℕ} {g k g' b g₂ a γ C₂ w114470 c₆ k₂ K₂ gb w319233 β : ℕ}
    (hG : w767388 G)
    (hL' : ∀ b, G^[99] b ≤ G' b) (hg' : G' (g + k) ≤ g') (hb : b = G g)
    (hg₂ : g₂ = 2 * b + 2 * w110500 b ^ 2 + 3) (ha : a = G g₂) (hγ : γ = G b)
    (hC₂ : C₂ = a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2)))) (w037858 : w114470 = 2 * a * (1 + a))
    (w857313 : c₆ = γ * a + w114470 * a) (hk₂ : k₂ = 2 * (k + 1) * c₆ * C₂) (hK₂ : K₂ = G (g₂ + k₂))
    (hgb : gb = g₂ + K₂) (w462591 : w319233 = G gb * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂))
    (hβ : β = (8 * g₂ ^ 3 + 8) * a) :
    c₆ ≤ G' g ∧ w114470 * (1 + a) * b ≤ G' g ∧ 2 * (k + 1) * c₆ * w319233 ≤ g' ∧
      1 + γ * (1 + K₂) ≤ G' (g + k) ∧
      1 + w114470 * (1 + a + K₂) + w114470 * (1 + a) * b ≤ G' (g + k) ∧ G gb ≤ g' ∧
      β + a + 2 * g₂ * G ((g₂ + 2) ^ 2) + G (gb + N g') ≤ G' (g + k + N g') := by
  subst hb hg₂ ha hγ hC₂ w037858 w857313 hk₂ hK₂ hgb w462591 hβ
  set b := G g with hb
  set g₂ := 2 * b + 2 * w110500 b ^ 2 + 3 with hg₂
  set a := G g₂ with ha
  set γ := G b with hγ
  set C₂ := a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) with hC₂
  set w114470 := 2 * a * (1 + a) with w037858
  set c₆ := γ * a + w114470 * a with w857313
  set k₂ := 2 * (k + 1) * c₆ * C₂ with hk₂
  set K₂ := G (g₂ + k₂) with hK₂
  set gb := g₂ + K₂ with hgb
  set w319233 := G gb * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂) with w462591
  set β := (8 * g₂ ^ 3 + 8) * a with hβ
  have w084172 : b ≤ G^[1] g := le_rfl
  have w662887 : w110500 b ≤ G^[13] g := by
    have h2 := w159407 hG (w802681 hG 12 g) (w159407 hG (w159407 hG w084172 w084172) w084172)
    calc w110500 b = 12 * (b * b * b) := by simp only [w110500]; ring
      _ ≤ _ := w725504 hG h2 (by norm_num) le_rfl
  have w739482 : g₂ ≤ G^[17] g := by
    have h2 := w606342 hG (w606342 hG (w159407 hG (w802681 hG 2 g) w084172)
      (w159407 hG (w802681 hG 2 g) (w159407 hG w662887 w662887))) (w802681 hG 3 g)
    calc g₂ = 2 * b + 2 * (w110500 b * w110500 b) + 3 := by rw [hg₂]; ring
      _ ≤ _ := w725504 hG h2 (by norm_num) le_rfl
  have w829584 : a ≤ G^[18] g := w482516 hG w739482
  have w126892 : γ ≤ G^[18] g := w725504 hG (w482516 hG w084172) (by norm_num) le_rfl
  have w882343 : C₂ ≤ G^[24] g := by
    have h12 := w606342 hG (w802681 hG 1 g) w084172
    have hb2 := w606342 hG w084172 (w802681 hG 2 g)
    have h3 := w606342 hG h12 (w159407 hG w829584 hb2)
    exact w725504 hG (w159407 hG w829584 (w606342 hG h3 (w159407 hG w829584 h3))) (by norm_num) le_rfl
  have w758614 : w114470 ≤ G^[20] g :=
    w725504 hG (w159407 hG (w159407 hG (w802681 hG 2 g) w829584) (w606342 hG (w802681 hG 1 g) w829584))
      (by norm_num) le_rfl
  have w932601 : c₆ ≤ G^[22] g :=
    w725504 hG (w606342 hG (w159407 hG w126892 w829584) (w159407 hG w758614 w829584)) (by norm_num) le_rfl
  have w438664 : w114470 * (1 + a) * b ≤ G^[22] g :=
    w725504 hG (w159407 hG (w159407 hG w758614 (w606342 hG (w802681 hG 1 g) w829584)) w084172) (by norm_num) le_rfl
  have w578897 : k + 1 ≤ G^[2] (g + k) :=
    w725504 hG (w606342 hG ((w668787 hG 0 (g + k)).trans' (by omega : k ≤ g + k))
      (w802681 hG 1 (g + k))) (by norm_num) le_rfl
  have w614355 : k₂ ≤ G^[30] (g + k) := by
    have h := w159407 hG (w159407 hG (w159407 hG (w802681 hG 2 (g + k)) w578897)
      (w725504 hG w932601 le_rfl (by omega))) (w725504 hG w882343 le_rfl (by omega))
    exact w725504 hG h (by norm_num) le_rfl
  have w228767 : K₂ ≤ G^[32] (g + k) :=
    w725504 hG (w482516 hG (w606342 hG (w725504 hG w739482 le_rfl (by omega)) w614355)) (by norm_num) le_rfl
  have w175581 : gb ≤ G^[33] (g + k) := w725504 hG (w606342 hG (w725504 hG w739482 le_rfl (by omega)) w228767)
    (by norm_num) le_rfl
  have w205463 : w319233 ≤ G^[40] (g + k) := by
    have w560215 := w725504 hG w882343 le_rfl (by omega : g ≤ g + k)
    have w910414 := w725504 hG w739482 le_rfl (by omega : g ≤ g + k)
    have h := w159407 hG (w482516 hG w175581) (w606342 hG (w606342 hG
      (w606342 hG (w802681 hG 1 (g + k)) w228767)
      (w159407 hG w228767 w560215)) (w159407 hG (w159407 hG (w802681 hG 2 (g + k)) w910414) w560215))
    exact w725504 hG h (by norm_num) le_rfl
  have A1 : c₆ ≤ G' g := (w725504 hG w932601 (by norm_num) le_rfl).trans (hL' g)
  have w093389 : w114470 * (1 + a) * b ≤ G' g := (w725504 hG w438664 (by norm_num) le_rfl).trans (hL' g)
  have A2 : 2 * (k + 1) * c₆ * w319233 ≤ g' := by
    have h := w159407 hG (w159407 hG (w159407 hG (w802681 hG 2 (g + k)) w578897)
      (w725504 hG w932601 le_rfl (by omega))) w205463
    exact ((w725504 hG h (by norm_num) le_rfl).trans (hL' _)).trans hg'
  have w800264 : 1 + γ * (1 + K₂) ≤ G' (g + k) := by
    have h := w606342 hG (w802681 hG 1 (g + k)) (w159407 hG (w725504 hG w126892 le_rfl (by omega))
      (w606342 hG (w802681 hG 1 (g + k)) w228767))
    exact (w725504 hG h (by norm_num) le_rfl).trans (hL' _)
  have w056257 : 1 + w114470 * (1 + a + K₂) + w114470 * (1 + a) * b ≤ G' (g + k) := by
    have hc := w725504 hG w758614 le_rfl (by omega : g ≤ g + k)
    have ha' := w725504 hG w829584 le_rfl (by omega : g ≤ g + k)
    have h := w606342 hG (w606342 hG (w802681 hG 1 (g + k)) (w159407 hG hc
      (w606342 hG (w606342 hG (w802681 hG 1 (g + k)) ha') w228767))) (w725504 hG w438664 le_rfl (by omega))
    exact (w725504 hG h (by norm_num) le_rfl).trans (hL' _)
  have w029086 : G gb ≤ g' := ((w725504 hG (w482516 hG w175581) (by norm_num) le_rfl).trans (hL' _)).trans hg'
  have w771673 : β + a + 2 * g₂ * G ((g₂ + 2) ^ 2) + G (gb + N g') ≤ G' (g + k + N g') := by
    have hx : g ≤ g + k + N g' := by omega
    have w910414 := w725504 hG w739482 le_rfl hx
    have ha' := w725504 hG w829584 le_rfl hx
    have hβ' : β ≤ G^[22] (g + k + N g') := by
      have h := w159407 hG (w606342 hG
        (w159407 hG (w802681 hG 8 _) (w159407 hG (w159407 hG w910414 w910414) w910414))
        (w802681 hG 8 _)) ha'
      calc β = (8 * (g₂ * g₂ * g₂) + 8) * a := by rw [hβ]; ring
        _ ≤ _ := w725504 hG h (by norm_num) le_rfl
    have hsq : (g₂ + 2) ^ 2 ≤ G^[20] (g + k + N g') := by
      have h := w159407 hG (w606342 hG w910414 (w802681 hG 2 _)) (w606342 hG w910414 (w802681 hG 2 _))
      calc (g₂ + 2) ^ 2 = (g₂ + 2) * (g₂ + 2) := sq _
        _ ≤ _ := w725504 hG h (by norm_num) le_rfl
    have hN : N g' ≤ G^[0] (g + k + N g') := by simp
    have h := w606342 hG (w606342 hG (w606342 hG hβ' ha') (w159407 hG (w159407 hG (w802681 hG 2 _) w910414)
      (w482516 hG hsq))) (w482516 hG (w606342 hG (w725504 hG w175581 le_rfl (by omega)) hN))
    exact (w725504 hG h (by norm_num) le_rfl).trans (hL' _)
  exact ⟨A1, w093389, A2, w800264, w056257, w029086, w771673⟩

private theorem w334025
    {a γ Gg w319233 c₆ w114470 K₂ k₂ C₂ b g₂ w896096 k g' H hgt H₁ H₂ S w056248 w121315 E w017247 w463885 hP' τ w
    tt w580876 : ℝ} (ha : 1 ≤ a) (hγ : 0 ≤ γ) (hK₂ : 0 ≤ K₂) (hC₂ : 0 ≤ C₂) (hb : 0 ≤ b)
    (w181335 : 0 ≤ w896096) (hk : 0 ≤ k) (hg' : 0 ≤ g') (hp0 : 0 ≤ hgt) (hH : hgt ≤ H)
    (w629527 : 0 ≤ w121315) (hS0 : 0 ≤ S)
    (w444301 : k₂ = 2 * (k + 1) * c₆ * C₂) (w272897 : w319233 = w896096 * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂))
    (w826458 : w114470 = 2 * a * (1 + a)) (w392302 : γ * a ≤ c₆) (w610075 : w114470 * a ≤ c₆)
    (A1 : c₆ ≤ w017247) (w093389 : w114470 * (1 + a) * b ≤ w017247) (A2 : 2 * (k + 1) * c₆ * w319233 ≤ g')
    (w800264 : 1 + γ * (1 + K₂) ≤ w463885) (w056257 : 1 + w114470 * (1 + a + K₂) + w114470 * (1 + a) * b ≤ w463885)
    (hE : H / (k + 1) + w017247 * w121315 + w463885 ≤ E) (w845961 : H₁ = b * (1 + hgt)) (w349155 : H₂ = C₂ * (1 + H))
    (hS : S ≤ g₂ * (2 * H₂)) (w984536 : w056248 = w896096 * (1 + K₂ * (1 + H₂) + S) / (g' + 1) + w121315)
    (w374207 : hP' ≤ Gg * (1 + (a * (w056248 + H₂ / (k₂ + 1)) + K₂))) (w048110 : Gg ≤ γ)
    (hτ : τ ≤ a * (1 + H₁ + w056248 + H₂ / (k₂ + 1)) + K₂) (hw : w ≤ a * (1 + H₁ + τ))
    (w654578 : tt ≤ a * (1 + H₁ + τ + w)) (w315725 : w580876 ≤ a * (1 + H₁ + τ + w)) :
    hP' ≤ E ∧ tt + w580876 ≤ w017247 * hgt + E := by
  have w152520 : 0 ≤ H := hp0.trans hH
  set u := 1 + H with hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 ≤ u := by linarith
  have w580359 : 0 ≤ H₂ := by rw [w349155]; positivity
  have w439348 : 0 ≤ H₁ := by rw [w845961]; positivity
  have w565078 : 0 ≤ c₆ := (mul_nonneg hγ (by linarith)).trans w392302
  have w749389 : 0 < k + 1 := by linarith
  have hX : w896096 * (1 + K₂ * (1 + H₂) + S) ≤ w319233 * u := by
    have e1 : K₂ * (1 + H₂) ≤ K₂ * u + K₂ * C₂ * u := by
      have := mul_le_mul_of_nonneg_left hu1 hK₂
      rw [w349155]; linarith
    have w694113 : 1 + K₂ * (1 + H₂) + S ≤ (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂) * u := by
      rw [w349155] at hS; linarith
    rw [w272897, mul_assoc]
    exact mul_le_mul_of_nonneg_left w694113 w181335
  have w082695 : w056248 ≤ w319233 * u / (g' + 1) + w121315 := by
    have := div_le_div_of_nonneg_right hX (show (0 : ℝ) ≤ g' + 1 by linarith)
    rw [w984536]; linarith
  have w044475 : 0 ≤ w056248 := by rw [w984536]; positivity
  have w058584 : c₆ * (H₂ / (k₂ + 1)) ≤ u / (2 * (k + 1)) := by
    have w380736 : 0 ≤ k₂ := by rw [w444301]; positivity
    have e : c₆ * (H₂ / (k₂ + 1)) = c₆ * C₂ * u / (k₂ + 1) := by rw [w349155]; ring
    rw [e, div_le_div_iff₀ (by linarith) (by positivity), w444301]
    linarith
  have hgg : c₆ * (w319233 * u / (g' + 1)) ≤ u / (2 * (k + 1)) := by
    have e : c₆ * (w319233 * u / (g' + 1)) = c₆ * w319233 * u / (g' + 1) := by ring
    have h := mul_le_mul_of_nonneg_left A2 hu0
    rw [e, div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have w483340 : u / (k + 1) ≤ H / (k + 1) + 1 := by
    rw [hu, add_div]
    have : 1 / (k + 1) ≤ 1 := by rw [div_le_one w749389]; linarith
    linarith
  have w117673 : u / (2 * (k + 1)) + u / (2 * (k + 1)) = u / (k + 1) := by field_simp; ring
  have w547309 : 0 ≤ w056248 + H₂ / (k₂ + 1) := by
    have w380736 : 0 ≤ k₂ := by rw [w444301]; positivity
    positivity
  have w496651 : c₆ * (w056248 + H₂ / (k₂ + 1)) ≤ H / (k + 1) + 1 + w017247 * w121315 := by
    have e1 : c₆ * w056248 ≤ c₆ * (w319233 * u / (g' + 1)) + c₆ * w121315 := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left w082695 w565078
    have e2 : c₆ * w121315 ≤ w017247 * w121315 := mul_le_mul_of_nonneg_right A1 w629527
    rw [mul_add]; linarith
  constructor
  · have hB0 : 0 ≤ 1 + (a * (w056248 + H₂ / (k₂ + 1)) + K₂) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ a) w547309
      linarith
    have e1 : hP' ≤ γ * (1 + (a * (w056248 + H₂ / (k₂ + 1)) + K₂)) :=
      w374207.trans (mul_le_mul_of_nonneg_right w048110 hB0)
    have w694113 : γ * a * (w056248 + H₂ / (k₂ + 1)) ≤ c₆ * (w056248 + H₂ / (k₂ + 1)) :=
      mul_le_mul_of_nonneg_right w392302 w547309
    have w033666 : γ * (1 + (a * (w056248 + H₂ / (k₂ + 1)) + K₂)) =
        γ * (1 + K₂) + γ * a * (w056248 + H₂ / (k₂ + 1)) := by ring
    linarith
  · have w896992 : 0 ≤ w114470 := by rw [w826458]; positivity
    have e1 : tt + w580876 ≤ w114470 * (1 + H₁ + τ) := by
      have w694113 : 2 * a * (1 + H₁  + τ + w) ≤ 2 * a * (1 + H₁ + τ + a * (1 + H₁ + τ)) := by gcongr
      have w574061 : 2 * a * (1 + H₁  + τ + a * (1 + H₁ + τ)) = w114470 * (1 + H₁ + τ) := by rw [w826458]; ring
      linarith
    have w033666 : w114470 * (1 + H₁ + τ) ≤ w114470 * (1 + H₁ + (a * (1 + H₁ + w056248 + H₂ / (k₂ + 1)) + K₂)) :=
      mul_le_mul_of_nonneg_left       (by linarith) w896992
    have w727708 : w114470 * a * (w056248 + H₂ / (k₂ + 1)) ≤ c₆ * (w056248 + H₂ / (k₂ + 1)) :=
      mul_le_mul_of_nonneg_right      w610075 w547309
    have w089285 : w114470 * (1 + a) * b * hgt ≤ w017247 * hgt := mul_le_mul_of_nonneg_right w093389 hp0
    have w931234 : w114470 * (1 + H₁ + (a * (1 + H₁ + w056248 + H₂ / (k₂ + 1)) + K₂)) =
        w114470 * (1 + a + K₂) + w114470 * (1 + a) * b + w114470 * (1 + a) * b * hgt +
          w114470 * a * (w056248 + H₂ / (k₂ + 1)) := by rw [w845961]; ring
    linarith

theorem w580193 : w686045 := by
  intro w403742 w875129 w647901 G G' hL w188411 w196031 w824851 w939350 hNM N Q err w768197 F K _ _ _ _ P t y g k g' H E T
    hC hgen hM w795580 w550723 w569163 hg' hQ hcard hE
  classical
  have hG : w767388 G := hL.1
  have hL' : ∀ b, G^[99] b ≤ G' b := hL.2
  obtain ⟨𝓑, P₁, y₁, hS₁, ht₀, hy₀⟩ := w196031 F K P t y g (v319926 P) hC hM w795580 le_rfl
  have hP0 : 0 ≤ v319926 P := w079567 P
  have w152520 : 0 ≤ H := hP0.trans w550723
  obtain ⟨-, -, w315091, -, -⟩ := w875129 F K 𝓑
  set b := G g with hb
  set r := b + 2 * w110500 b ^ 2 + 2 with hr
  set g₂ := 2 * b + 2 * w110500 b ^ 2 + 3 with hg₂
  set a := G g₂ with ha
  set γ := G b with hγ
  set C₂ := a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) with hC₂
  set w114470 := 2 * a * (1 + a) with w037858
  set c₆ := γ * a + w114470 * a with w857313
  set k₂ := 2 * (k + 1) * c₆ * C₂ with hk₂
  set K₂ := G (g₂ + k₂) with hK₂
  set gb := g₂ + K₂ with hgb
  set w319233 := G gb * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂) with w462591
  set β := (8 * g₂ ^ 3 + 8) * a with hβ
  have w111328 : w236986 F K ≤ b := w315091.trans hS₁.card_le
  have hb1 : 1 ≤ b := (Nat.zero_le g).trans_lt (w833966 hG g)
  have w350689 : 1 ≤ a := (Nat.zero_le g₂).trans_lt (w833966 hG g₂)
  have w327851 : b ≤ g₂ := by omega
  obtain ⟨A1, w093389, A2, w800264, w056257, w029086, w771673⟩ := w420244 (N := N) (g' := g') hG hL' hg' hb hg₂ ha hγ
    hC₂ w037858
    w857313 hk₂ hK₂ hgb w462591 hβ
  have hS₂ : v686540 𝓑 P₁ y₁ g₂ ((b : ℝ) * (1 + v319926 P)) := w587752 hS₁ w327851
  obtain ⟨w839332, w967068, w123776⟩ := w032775 w403742 w188411 hC hS₂ (w645148 ht₀ w327851 le_rfl)
    (w645148 hy₀ w327851 le_rfl) hM.transcendental w350689
  have w641540 : w839332.encard ≤ ((β : ℕ) : ℕ∞) := w967068
  set H₁ : ℝ := (b : ℝ) * (1 + v319926 P) with hH₁
  set u : ℝ := 1 + H with hu
  set H₂ : ℝ := (C₂ : ℝ) * u with hH₂
  have hu1 : 1 ≤ u := by linarith
  have w439348 : 0 ≤ H₁ := by positivity
  have w268701 : H₁ ≤ b * u := by rw [hH₁, hu]; gcongr
  have w972054 : b ≤ C₂ := by
    calc b ≤ 1 + b + a * (b + 2) + a * (1 + b + a * (b + 2)) := by omega
      _ ≤ C₂ := Nat.le_mul_of_pos_left _ w350689
  have w580359 : 0 ≤ H₂ := by positivity
  have w215879 : H₁ ≤ H₂ := w268701.trans (by rw [hH₂]; gcongr)
  have w406717 : ∀ O ∈ T \ w839332, w712604 𝓑 y₁ H₂ O := fun O hO => by
    have h := w013651 (w123776 O hO.2) (w569163 O hO.1) (by exact_mod_cast w350689) (by positivity) w152520
      w268701 w439348
    convert h using 1
    rw [hH₂, hC₂]
    push_cast
    ring
  have w207674 : β + 2 * g₂ * G ((g₂ + 2) ^ 2) ≤ G' (g + k + N g') := by
    linarith [w771673, Nat.zero_le (G (gb + N g'))]
  have w461398 : β + (a + G (gb + N g')) ≤ G' (g + k + N g') := by
    linarith [w771673, Nat.zero_le (2 * g₂ * G ((g₂ + 2) ^ 2))]
  have w857782 : ((2 * g₂ * G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) < (T \ w839332).encard :=
    w135283 w641540 hcard w207674
  obtain ⟨q, w679150, w605118⟩ := w343905 w403742 w875129 w188411 hS₂ (T \ w839332)
    (fun O hO => (w123776 O hO.2).2.2.2.1) (fun O hO => (w123776 O hO.2).2.2.1) w857782
  obtain ⟨a₀, a₁, ha01⟩ := Fintype.exists_pair_of_one_lt_card
    (show 1 < Fintype.card 𝓑.v185394 by omega)
  obtain ⟨w353565⟩ := w647901 F K hC 𝓑.D (𝓑.v185394 ⊕ Option (𝓑.v185394 ⊕ Fin r))
  let j : 𝓑.v185394 ↪ Option (𝓑.v185394 ⊕ Fin r) :=
    ⟨fun c => some (Sum.inl c), fun c c' h => by simpa using h⟩
  have ho : (none : Option (𝓑.v185394 ⊕ Fin r)) ∉ Set.range j := by
    rintro ⟨c, hc⟩
    simp [j] at hc
  have w654637 : Fintype.card (Option (𝓑.v185394 ⊕ Fin r)) = Fintype.card 𝓑.v185394 + r + 1 := by
    simp [Fintype.card_option, Fintype.card_sum]
  have w793654 : Fintype.card (Option (𝓑.v185394 ⊕ Fin r)) ≤ g₂ := by
    rw [w654637]; have := hS₁.card_le; omega
  obtain ⟨n, Φ, 𝒰, S, Ξ, w264715, B, w446949, hΦ, h𝒰, hSc, w943557, w234234, w068162, hB, hfin⟩ :=
    w939350 F K 𝓑 P₁ y₁ g₂ k₂ H₁ H₂ q (Option (𝓑.v185394 ⊕ Fin r)) w353565 j none a₀ a₁ hS₂ w215879
      (fun c => w406717 _ (w679150 c)) w605118 w793654 ho ha01
  have w870312 : (((a + G (gb + N g')) : ℕ) : ℕ∞) < (T \ w839332).encard :=
    w135283 w641540 hcard w461398
  have w944431 : ((G (gb + N g') : ℕ) : ℕ∞) < ((T \ w839332) \ B).encard :=
    w135283 (show B.encard ≤ ((a : ℕ) : ℕ∞) from hB) w870312 le_rfl
  have w103241 : 1 ≤ K₂ := (Nat.zero_le _).trans_lt (w833966 hG _)
  have w610569 : H₂ ≤ (K₂ : ℝ) * (1 + H₂) := by
    have : (1 : ℝ) ≤ K₂ := by exact_mod_cast w103241
    nlinarith
  obtain ⟨x, z, hx, w960514, w453528, w740289⟩ :=
    w824851 N Q err w768197 F K P₁ 𝓑.t y₁ 𝓑.D gb g' ((K₂ : ℝ) * (1 + H₂))
    𝓑.v185394 (Option (𝓑.v185394 ⊕ Fin r)) (Fin n) w353565 q Φ 𝒰 S ((T \ w839332) \ B) hS₂.model 𝓑.w308399
    ⟨hS₂.degree.1.trans (by omega), fun i => (hS₂.degree.2 i).trans (by omega)⟩
    (hS₂.height_le.trans (w215879.trans w610569)) (fun c => (w406717 _ (w679150 c)).1)
    (by rw [Fintype.card_fin]; omega) (fun f => w645148 (hΦ f) (by omega) le_rfl)
    (fun w hw => ⟨(h𝒰 w hw).1, w811623 (h𝒰 w hw).2 (by omega)⟩) (fun c hc => hSc c hc) w029086 hQ w944431
  set w121315 := max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) with w629527
  have w463095 : 0 ≤ w121315 := le_max_left _ _
  have w104336 : 0 ≤ ∑ i, (ht (v080867 (x i) 𝓑.t) + ht (v080867 (x i) y₁)) :=
    Finset.sum_nonneg fun i _ => add_nonneg (w324144 _) (w324144 _)
  set w056248 : ℝ := (G gb : ℝ) *
    (1 + K₂ * (1 + H₂) + ∑ i, (ht (v080867 (x i) 𝓑.t) + ht (v080867 (x i) y₁))) /
    (g' + 1) + w121315 with w845739
  have w044475 : 0 ≤ w056248 := by positivity
  obtain ⟨w163441, w557112, w227239, w220781⟩ := hfin x z w056248 w044475
    (fun i => ⟨(hx i).1.2, w406717 _ (hx i).1.1, (hx i).2.1⟩) w960514 w453528
    (w740289 Ξ w943557 fun i w hw => w068162 i w (Or.inl hw))
    (w740289 w264715 w234234 fun i w hw => w068162 i w (Or.inr hw))
  have w998494 : w236986 F K + 2 * w110500 (w236986 F K) ^ 2 + 2 ≤
      Fintype.card (Option (𝓑.v185394 ⊕ Fin r)) := by
    have h1 : w110500 (w236986 F K) ≤ w110500 b := by
      simp only [w110500]; gcongr
    have h2 : w110500 (w236986 F K) ^ 2 ≤ w110500 b ^ 2 := Nat.pow_le_pow_left h1 2
    rw [w654637]; omega
  obtain ⟨P', t', y', w768060, w237745, w230492⟩ :=
    hNM F K 𝓑 y₁ H₂ _ q (Option (𝓑.v185394 ⊕ Fin r)) w353565 j none a₀ a₁
    x z hC hS₂.smooth ho w998494 (fun i => w406717 _ (hx i).1.1) w960514 w557112 w227239 w220781
  have hsx : ∑ i, (ht (v080867 (x i) 𝓑.t) + ht (v080867 (x i) y₁)) ≤ g₂ * (2 * H₂) := by
    calc ∑ i, (ht (v080867 (x i) 𝓑.t) + ht (v080867 (x i) y₁))
        ≤ ∑ _i : Option (𝓑.v185394 ⊕ Fin r), 2 * H₂ := Finset.sum_le_sum fun i _ => by
          have hp := w406717 _ (hx i).1.1
          linarith [(hp.2.2 𝓑.t (Or.inl rfl)).2, (hp.2.2 y₁ (Or.inr (Or.inl rfl))).2]
      _ = Fintype.card (Option (𝓑.v185394 ⊕ Fin r)) * (2 * H₂) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g₂ * (2 * H₂) := mul_le_mul_of_nonneg_right (by exact_mod_cast w793654) (by positivity)
  obtain ⟨-, -, -, -, hy1, -, -, w522798, w970697⟩ := w123776 (x none) (hx none).1.1.2
  obtain ⟨e1, e2⟩ := w334025 (a := a) (γ := γ) (Gg := G (w236986 F K)) (w319233 := w319233) (c₆ := c₆)
    (w114470 := w114470)
    (K₂ := K₂) (k₂ := k₂) (C₂ := C₂) (b := b) (g₂ := g₂) (w896096 := G gb) (k := k) (g' := g')
    (w017247 := G' g) (w463885 := G' (g + k)) (by exact_mod_cast w350689) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hP0 w550723 w463095 w104336
    (by rw [hk₂]; push_cast; ring) (by rw [w462591]; push_cast; ring) (by rw [w037858]; push_cast; ring)
    (by exact_mod_cast (show γ * a ≤ c₆ by omega)) (by exact_mod_cast (show w114470 * a ≤ c₆ by omega))
    (by exact_mod_cast A1) (by exact_mod_cast w093389) (by exact_mod_cast A2) (by exact_mod_cast w800264)
    (by exact_mod_cast w056257) hE rfl rfl hsx rfl w230492 (by exact_mod_cast hG.1 w111328) (w163441 none) hy1
    w522798 w970697
  exact ⟨⟨P', t', y', w768060, w237745, e1⟩, x none, (hx none).1.1.1, e2⟩

end w387988.w897473
