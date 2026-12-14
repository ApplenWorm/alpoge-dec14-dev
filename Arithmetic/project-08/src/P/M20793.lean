module
public import P.M09629
public import P.M94224

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w351061 w439130.V.w618655 w387988.w233111

namespace w244104

private theorem w368402 {α β : Type} (f : α → β) {A : Set α} {B : ℕ}
    (h : ∀ P ⊆ A, P.Finite → (f '' P).encard ≤ B) : (f '' A).encard ≤ B := by
  by_contra hlt
  have hk : ((B + 1 : ℕ) : ℕ∞) ≤ (f '' A).encard := by
    push_cast
    exact Order.add_one_le_of_lt (not_le.mp hlt)
  obtain ⟨X, hX, w327966⟩ := Set.exists_subset_encard_eq hk
  have w636690 : X.Finite := Set.finite_of_encard_eq_coe w327966
  obtain ⟨P, w572634, hPf, w769764⟩ := Set.exists_subset_image_finite_and.1 ⟨X, hX, w636690, rfl⟩
  have := h P w572634 hPf
  rw [← w769764, w327966] at this
  norm_cast at this
  omega

private theorem w914967 {G : ℕ → ℕ} (hG : w767388 G) (x : ℕ) : (x + 2) ^ 2 ≤ G x :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 x)

private theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) (x : ℕ) : x ≤ G x := by
  have := w914967 hG x
  nlinarith

private theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤
    b') :
    G^[i] b ≤ G^[j] b' := by
  refine ((hG.1.iterate i) hb).trans ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun x => w424165 hG x) m _

private theorem v119957 {G : ℕ → ℕ} (hG : w767388 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij :
    i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (w496146 hG hij le_rfl)

private theorem w877084 {G : ℕ → ℕ} (hG : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤
    G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := w914967 hG (G^[i] b)
  nlinarith

private theorem w475500 {G : ℕ → ℕ} (hG : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤
    G^[i] b) :
    x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := w914967 hG (G^[i] b)
  have := Nat.mul_le_mul hx hy
  nlinarith

private theorem w114545 {G : ℕ → ℕ} (hG : w767388 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem w526377 {G : ℕ → ℕ} (hG : w767388 G) {x : ℕ} (b : ℕ) (hx : x ≤ 4) : x ≤ G^[1]
    b := by
  have := w914967 hG b
  have h4 : 2 ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  simp only [Function.iterate_one]
  omega

private theorem w807332 {a e c κ h σ m w u E₁ p : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (hh : 0 ≤ h) (hσ : 0 ≤ σ) (hm0 : 0 ≤ m) (hw : 4 * (a + 2) * a * w ≤ 1 + h + σ)
    (hm : m ≤ w + e) (hκ : 4 * (a + 2) ^ 2 ≤ κ) (hu : u * κ = a * (1 + h + m) + h) (hE : E₁ = u + a
        * m + c)
    (w167635 : σ ≤ a * h + E₁) (w245098 : h ≤ p + 1) (hp : p ≤ E₁) :
    h + σ ≤ 1 + 2 * (a * e + (a + 2) * (a * e + c) + a + 1) := by
  have w336326 : 0 < κ := by nlinarith
  have haw : a * w ≤ 1 + h + σ := by nlinarith
  have hH : a * (1 + h + m) + h ≤ (a + 2) * (1 + h + σ) + a * e := by
    nlinarith [mul_le_mul_of_nonneg_left hm ha]
  have hu0 : 0 ≤ u := by
    by_contra hneg
    have : u * κ < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) w336326
    nlinarith [mul_nonneg ha hm0]
  have h1 : (a + 2) * u * (4 * (a + 2) ^ 2) ≤ (a + 2) * u * κ :=
    mul_le_mul_of_nonneg_left hκ (by positivity)
  have h2 : (a + 2) * u * κ = (a + 2) * (a * (1 + h + m) + h) := by rw [mul_assoc, hu]
  have h3 : (a + 2) * (a * (1 + h + m) + h) ≤ (a + 2) * ((a + 2) * (1 + h + σ) + a * e) :=
    mul_le_mul_of_nonneg_left hH (by linarith)
  have h4 : (a + 2) * (a * e) ≤ 4 * (a + 2) ^ 2 * (a * e) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg ha he)
  have hu' : (a + 2) * u ≤ (1 + h + σ) / 4 + a * e := by
    by_contra hlt
    have h5 := mul_lt_mul_of_pos_right (not_le.mp hlt) (by positivity : (0 : ℝ) < 4 * (a + 2) ^ 2)
    nlinarith
  have w419323 : (a + 2) * (a * w) ≤ (1 + h + σ) / 4 := by nlinarith
  have w745764 : (a + 2) * E₁ ≤ (a + 2) * u + (a + 2) * (a * w) + (a + 2) * (a * e + c) := by
    rw [hE]
    nlinarith [mul_le_mul_of_nonneg_left hm ha]
  have w911673 : (a + 1) * h ≤ (a + 1) * (E₁ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by
      linarith)
  nlinarith


private def w621397 (G : ℕ → ℕ) (g : ℕ) : ℕ := G (w110500 g)

private def w047499 (G : ℕ → ℕ) (g : ℕ) : ℕ := 4 * (w621397 G g + 2) ^ 2

private def w324695 (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  G (w110500 g + w047499 G g + k) + 4 * (w621397 G g + 2) * w621397 G g * G k

private def w247143 (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  1 + 2 * (w621397 G g * G (w324695 G g k) +
    (w621397 G g + 2) * (w621397 G g * G (w324695 G g k) + G (w110500 g + w047499 G
        g)) +
      w621397 G g + 1)

private def w345416 (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  w621397 G g * (1 + G k) * (1 + w247143 G g k) + w621397 G g * G (w324695 G g k)

private def w184559 (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  G (w110500 g) + (G (w110500 g + G (w324695 G g k)) +
    (G (w110500 g + w047499 G g + G (w324695 G g k)) + G (k + w345416 G g k)))

private theorem w007659 {a c γ X : ℝ} (hγ : 0 < γ) (hX : 0 ≤ X) (h : 4 * (a + 2) * a * c ≤
    γ) :
    4 * (a + 2) * a * (c * X / γ) ≤ X := by
  rw [mul_div_assoc', div_le_iff₀ hγ]
  nlinarith [mul_le_mul_of_nonneg_right h hX]

private theorem w539735 {L c X γ e : ℝ} (hγ : 0 < γ) (w562137 : 0 ≤ c * X) (he : 0 ≤ e)
    (hL : L ≤ c * X) : max 0 (L / γ + e) ≤ c * X / γ + e :=
  max_le (by positivity) (by linarith [div_le_div_of_nonneg_right hL hγ.le])

private theorem w835408 {a c e h σ m M : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hσ : 0 ≤ σ)
    (hm : m ≤ c * (1 + h + σ) + e) (hM : h + σ ≤ M) : a * (1 + h + m) ≤ a * (1 + c) * (1 + M) + a *
        e := by
  have e0 : c * (1 + h + σ) ≤ c * (1 + M) := mul_le_mul_of_nonneg_left (by linarith) hc
  have e1 : 1 + h + m ≤ (1 + c) * (1 + M) + e := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left e1 ha]

private theorem w788641 {G : ℕ → ℕ} (hG : w767388 G) (hW : w171614 G) (hK : w011086 G)
    (hB : w607234 G) {g : ℕ} (hg : 2 ≤ g) {E K₀ : Type} [Field E] [NumberField E] [Field K₀]
    [Algebra E K₀] (G₁ : E[X][X]) (t₀ y₀ : K₀) (hK₀ : w030724 E K₀) (hg₀ : w236986 E K₀ = g)
    (hm₀ : w887255 G₁ t₀ y₀) (w795580 : w027929 G₁ (w110500 g)) {σ : ℝ} (hσ : 0 ≤ σ)
    (w642148 : Real.log |(discr E : ℝ)| ≤ G (finrank ℚ E) * (1 + v319926 G₁ + σ))
    (w159613 : ∀ (P : E[X][X]) (t' y' : K₀), w887255 P t' y' → w027929 P (w110500 g) →
      v319926 G₁ ≤ v319926 P + 1) :
    ((fun O => v080867 O t₀) '' {O : v566686 E K₀ | σ ≤ ht (v080867 O t₀) + ht (v080867 O y₀) ∧
      ht (v080867 O t₀) + ht (v080867 O y₀) ≤ G (w110500 g) * (1 + v319926 G₁ +
        max 0 (Real.log |(discr E : ℝ)| / ((w324695 G g (finrank ℚ E) : ℝ) + 1) +
          G (w324695 G g (finrank ℚ E))))}).encard ≤
      ((G (w110500 g + w047499 G g + G (w324695 G g (finrank ℚ E))) +
        G (finrank ℚ E + w345416 G g (finrank ℚ E)) : ℕ) : ℕ∞) := by
  set n := w110500 g with hn
  set k := finrank ℚ E with hk
  set a := G n with ha
  set c := G k with hc
  set k' := w047499 G g with hk'
  set g' := w324695 G g k with hg'
  set e := G g' with he
  set w176945 := G (n + k') with w471722
  set h := v319926 G₁ with w730680
  have h0 : 0 ≤ h := w823247.w488754 G₁
  have w619423 : n + k' + k ≤ g' := (w424165 hG _).trans (Nat.le_add_right _ _)
  have w105152 : k ≤ g' := by omega
  have w379962 : w176945 ≤ g' := (hG.1 (by omega : n + k' ≤ n + k' + k)).trans (Nat.le_add_right _ _)
  have hgg : 4 * (a + 2) * a * c ≤ g' := Nat.le_add_left _ _
  set L := Real.log |(discr E : ℝ)| with w842274
  set m := max 0 (L / ((g' : ℝ) + 1) + (e : ℝ)) with w358442
  have hm0 : 0 ≤ m := le_max_left _ _
  set Λ₀ := (a : ℝ) * (1 + h + m) with w833291
  set Small := {O : v566686 E K₀ | σ ≤ ht (v080867 O t₀) + ht (v080867 O y₀) ∧
    ht (v080867 O t₀) + ht (v080867 O y₀) ≤ Λ₀} with w201916
  by_cases hN : ((G (n + k' + e)) : ℕ∞) < Small.encard
  · have w437587 : 0 ≤ Λ₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    set H := Λ₀ + h with hH
    set E₁ := H / ((k' : ℝ) + 1) + (a : ℝ) * m + (w176945 : ℝ) with w371426
    obtain ⟨⟨P', t', y', w855790, w949116, w917158⟩, O, w903384, hO⟩ := hK G (fun g d => d ≤ g)
      (fun g _ L => L / (g + 1) + G g) hB E K₀ G₁ t₀ y₀ n k' g' H E₁ Small hK₀ (by rw [hg₀]; exact
          hg) hm₀ w795580
      (by linarith) (fun O hO => by linarith [hO.2, w823247.w552000 (v080867 O y₀)]) w379962
          w105152 hN le_rfl
    rw [hg₀] at w949116
    have w855199 := w159613 P' t' y' w855790 w949116
    have hX : 0 ≤ 1 + h + σ := by linarith
    have hγ : (0 : ℝ) < (g' : ℝ) + 1 := by positivity
    have hgg' : 4 * ((a : ℝ) + 2) * a * c ≤ (g' : ℝ) + 1 := by
      have : ((4 * (a + 2) * a * c : ℕ) : ℝ) ≤ g' := by exact_mod_cast hgg
      push_cast at this
      linarith
    have w562137 : (0 : ℝ) ≤ c * (1 + h + σ) := mul_nonneg (Nat.cast_nonneg _) hX
    have hw := w007659 hγ hX hgg'
    have hmw : m ≤ c * (1 + h + σ) / ((g' : ℝ) + 1) + e :=
      w539735 hγ w562137 (Nat.cast_nonneg _) w642148
    have hκ : 4 * ((a : ℝ) + 2) ^ 2 ≤ (k' : ℝ) + 1 := by
      have : (k' : ℝ) = 4 * ((a : ℝ) + 2) ^ 2 := by simp [hk', w047499, w621397, ha, hn]
      linarith
    have hu : H / ((k' : ℝ) + 1) * ((k' : ℝ) + 1) = a * (1 + h + m) + h :=
      div_mul_cancel₀ _ (by positivity)
    have hsum := w807332 (e := (e : ℝ)) (c := (w176945 : ℝ)) (Nat.cast_nonneg a) (Nat.cast_nonneg
        e)
      h0 hσ hm0 hw hmw hκ hu rfl (by linarith [w903384.1]) w855199 w917158
    have hM : h + σ ≤ w247143 G g k := by
      have : (w247143 G g k : ℝ) = 1 + 2 * (a * e + (a + 2) * (a * e + w176945) + a + 1) := by
        simp [w247143, w621397, ha, he, w471722, hk', hg', hn]
      linarith
    have hm' : m ≤ c * (1 + h + σ) + e := by
      have : c * (1 + h + σ) / ((g' : ℝ) + 1) ≤ c * (1 + h + σ) :=
        div_le_self w562137 (by linarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')])
      linarith
    have hΛ : Λ₀ ≤ w345416 G g k := by
      have w573381 : (w345416 G g k : ℝ) = a * (1 + c) * (1 + w247143 G g k) + a * e := by
        simp [w345416, w621397, ha, hc, he, hg', hn]
      rw [w573381]
      exact w835408 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hσ hm' hM
    have hsub : (fun O => v080867 O t₀) '' Small ⊆ {x : E | ht x ≤ (w345416 G g k : ℕ)} := by
      rintro _ ⟨O, hO, rfl⟩
      change ht (v080867 O t₀) ≤ _
      linarith [hO.2, w823247.w552000 (v080867 O y₀)]
    refine (Set.encard_le_encard hsub).trans (((hW E).2 _).trans ?_)
    exact_mod_cast Nat.le_add_left _ _
  · refine (Set.encard_image_le _ _).trans ((not_lt.mp hN).trans ?_)
    exact_mod_cast Nat.le_add_right _ _

private theorem w540039 {G : ℕ → ℕ} (hG : w767388 G) (hF : w643253) (hW :
    w171614 G)
    (hSub : w807783 G) (hL : w483801 G) (hK : w011086 G) (hB : w607234 G) {g : ℕ}
        (hg : 2 ≤ g)
    {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (G₀ : F[X][X]) (t y : K) (T :
        Set F) (σ : ℝ)
    (Q : Set (v566686 F K)) (hKc : w030724 F K) (w287891 : w236986 F K = g) (hm : w887255 G₀ t y)
    (hd : w027929 G₀ (w110500 g))
    (w159613 : ∀ (P : F[X][X]) (t' y' : K), w887255 P t' y' → w027929 P (w110500 g) →
      v319926 G₀ ≤ v319926 P + 1)
    (hσ : 0 ≤ σ) (hT : ∀ x ∈ T, ht x ≤ v319926 G₀ + σ) (w639332 : ∀ i j, (G₀.coeff i).coeff j ∈ adjoin
        ℚ T)
    (hQ : ∀ O ∈ Q, v080867 O t ∈ adjoin ℚ T ∧ v080867 O y ∈ adjoin ℚ T ∧ σ ≤ ht (v080867 O t) + ht (v080867
        O y)) :
    ((fun O => v080867 O t) '' Q).encard ≤ w184559 G g (finrank ℚ (adjoin ℚ T)) := by
  set E := adjoin ℚ T
  set f : E →+* F := algebraMap E F with hf
  have h3 : ∀ x : E, ht (f x) = ht x := hF.2.2 E F f
  obtain ⟨G₁, hG₁⟩ := w823247.w303945 E G₀ w639332
  have w245098 : w887255 (G₁.map (mapRingHom (algebraMap E F))) t y := by rw [hG₁]; exact hm
  have w795580 : w027929 G₁ (w110500 g) := 
    (w823247.w156061 f G₁ _).1 (by rw [hG₁]; exact hd)
  have hh₁ : v319926 G₁ = v319926 G₀ := by rw [← hG₁, w823247.v881352 f h3]
  obtain ⟨K₀, _, _, t₀, y₀, B, hK₀, hm₀, hgen, hBc, w385467, w557215⟩ :=
    hSub E F K G₁ t y (w110500 g) hKc w795580 w245098
  have hg₀ : w236986 E K₀ = g := hgen.trans w287891
  have h2 : 2 ≤ w236986 E K₀ := by rw [hg₀]; exact hg
  have w642148 : Real.log |(discr E : ℝ)| ≤ G (finrank ℚ E) * (1 + v319926 G₁ + σ) := by
    have := (hW E).1 (((↑) : E → F) ⁻¹' T) (v319926 G₀ + σ) (w823247.w142883
        T)
      (by linarith [w823247.w488754 G₀]) fun x hx => by rw [← h3 x]; exact hT _ hx
    rw [hh₁]
    linarith
  have w700141 : ∀ (P : E[X][X]) (t' y' : K₀), w887255 P t' y' → w027929 P (w110500 g) →
      v319926 G₁ ≤ v319926 P + 1 := by
    intro P t' y' hP w513159
    obtain ⟨t'', y'', w272399⟩ := w385467 P t' y' hP
    have := w159613 _ t'' y'' w272399 ((w823247.w156061 f P _).2 w513159)
    rwa [w823247.v881352 f h3, ← hh₁] at this
  have w619423 : w110500 g + w047499 G g + finrank ℚ E ≤ w324695 G g (finrank ℚ E) :=
    (w424165 hG _).trans (Nat.le_add_right _ _)
  have w875819 : G (w110500 g) ≤ w324695 G g (finrank ℚ E) :=
    (hG.1 (by omega)).trans (Nat.le_add_right _ _)
  have w740289 := w788641 hG hW hK hB hg G₁ t₀ y₀ hK₀ hg₀ hm₀ w795580 hσ w642148 w700141
  have w657095 := hL G (fun g d => d ≤ g) (fun g _ L => L / (g + 1) + G g) hB E K₀ G₁ t₀ y₀
      (w110500 g)
    (w324695 G g (finrank ℚ E)) hK₀ h2 hm₀ w795580 w875819 (show finrank ℚ E ≤ _ by omega)
  set Λ₀ : ℝ := G (w110500 g) * (1 + v319926 G₁ +
    max 0 (Real.log |(discr E : ℝ)| / ((w324695 G g (finrank ℚ E) : ℝ) + 1) +
      G (w324695 G g (finrank ℚ E)))) with w833291
  set s : v566686 E K₀ → ℝ := fun O => ht (v080867 O t₀) + ht (v080867 O y₀) with hs
  have hsub : (fun O => v080867 O t) '' Q ⊆ (fun O => v080867 O t) '' B ∪
      f '' ((fun O => v080867 O t₀) '' {O | Λ₀ < s O} ∪
        (fun O => v080867 O t₀) '' {O | σ ≤ s O ∧ s O ≤ Λ₀}) := by
    rintro _ ⟨O, w522367, rfl⟩
    by_cases w699123 : O ∈ B
    · exact Or.inl ⟨O, w699123, rfl⟩
    · right
      obtain ⟨ht', hy', w201214⟩ := hQ O w522367
      obtain ⟨w848696, e1, e2⟩ := w557215 O w699123 ⟨v080867 O t, ht'⟩ ⟨v080867 O y, hy'⟩ rfl rfl
      refine ⟨v080867 w848696 t₀, ?_, by rw [e1]; rfl⟩
      have w290170 : σ ≤ s w848696 := by
        have w694113 : ht (v080867 w848696 t₀) = ht (v080867 O t) := by rw [e1, ← h3]; rfl
        have w033666 : ht (v080867 w848696 y₀) = ht (v080867 O y) := by rw [e2, ← h3]; rfl
        change σ ≤ ht (v080867 w848696 t₀) + ht (v080867 w848696 y₀)
        rw [w694113, w033666]
        exact w201214
      by_cases hΛ : s w848696 ≤ Λ₀
      · exact Or.inr ⟨w848696, ⟨w290170, hΛ⟩, rfl⟩
      · exact Or.inl ⟨w848696, not_le.mp hΛ, rfl⟩
  refine (Set.encard_le_encard hsub).trans ((Set.encard_union_le _ _).trans ?_)
  refine (add_le_add ((Set.encard_image_le _ _).trans hBc)
    ((Set.encard_image_le _ _).trans ((Set.encard_union_le _ _).trans
      (add_le_add ((Set.encard_image_le _ _).trans w657095) w740289)))).trans ?_
  simp only [w184559]
  push_cast
  exact le_rfl

private theorem w578967 {G : ℕ → ℕ} (hG : w767388 G) (hF : w643253) (hW : w171614 G)
    (hSub : w807783 G) (hL : w483801 G) (hK : w011086 G) (hB : w607234 G) {g : ℕ}
        (hg : 2 ≤ g)
    (d : ℕ) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (G₀ : F[X][X]) (t y : K)
    (w995398 : finrank ℚ F = d) (hKc : w030724 F K) (w287891 : w236986 F K = g) (hm : w887255 G₀ t y)
    (hd : w027929 G₀ (w110500 g))
    (w159613 : ∀ (P : F[X][X]) (t' y' : K), w887255 P t' y' → w027929 P (w110500 g) →
      v319926 G₀ ≤ v319926 P + 1)
    (S : Set (v566686 F K)) (hS : S.Finite) :
    ((fun O => v080867 O t) '' S).encard ≤ ∑ k ∈ Finset.range (d + 1), w184559 G g k := by
  set s : v566686 F K → ℝ := fun O => ht (v080867 O t) + ht (v080867 O y) with w039754
  have hs0 : ∀ O, 0 ≤ s O := fun O => add_nonneg (w823247.w552000 _)
      (w823247.w552000 _)
  set Z : Set F := {x | ∃ i j, (G₀.coeff i).coeff j = x ∧ x ≠ 0}
  set T : v566686 F K → Set F :=
    fun O => Z ∪ {x | ∃ O' ∈ S, s O' ≤ s O ∧ (x = v080867 O' t ∨ x = v080867 O' y)}
  set Φ : v566686 F K → IntermediateField ℚ F := fun O => adjoin ℚ (T O)
  have hmono : ∀ O O', s O ≤ s O' → Φ O ≤ Φ O' := fun O O' w018397 =>
    adjoin.mono _ _ _ (Set.union_subset_union_right _ fun _ ⟨r, hr, hrs, hx⟩ => ⟨r, hr, hrs.trans
        w018397, hx⟩)
  have hle : ∀ O, finrank ℚ (Φ O) ≤ d := fun O =>
    (finrank_le_of_le_right le_top).trans_eq (finrank_top'.trans w995398)
  have hcov : (fun O => v080867 O t) '' S ⊆
      ⋃ k ∈ Finset.range (d + 1), (fun O => v080867 O t) '' {O ∈ S | finrank ℚ (Φ O) = k} := by
    rintro _ ⟨O, hO, rfl⟩
    exact Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le (hle O))) ⟨O, ⟨hO, rfl⟩, rfl⟩
  refine (Set.encard_le_encard hcov).trans ((w823247.v237381 _ _).trans ?_)
  push_cast
  refine Finset.sum_le_sum fun k _ => ?_
  set R := {O ∈ S | finrank ℚ (Φ O) = k}
  rcases R.eq_empty_or_nonempty with hR | hR
  · rw [hR, Set.image_empty, Set.encard_empty]
    exact zero_le
  obtain ⟨w848696, w474133, w068668⟩ := Set.exists_min_image R s (hS.subset (Set.sep_subset _ _)) hR
  have hΦ : ∀ O ∈ R, Φ O = Φ w848696 := fun O hO => by
    rcases le_total (s O) (s w848696) with h' | h'
    · exact IntermediateField.eq_of_le_of_finrank_eq (hmono _ _ h') (hO.2.trans w474133.2.symm)
    · exact (IntermediateField.eq_of_le_of_finrank_eq (hmono _ _ h') (w474133.2.trans hO.2.symm)).symm
  have hT : ∀ x ∈ T w848696, ht x ≤ v319926 G₀ + s w848696 := by
    rintro x (⟨i, j, rfl, hx⟩ | ⟨O, hO, w558242, rfl | rfl⟩)
    · linarith [w823247.w020156 G₀ hx, hs0 w848696]
    · linarith [w823247.w552000 (v080867 O y), w823247.w488754 G₀]
    · linarith [w823247.w552000 (v080867 O t), w823247.w488754 G₀]
  have w639332 : ∀ i j, (G₀.coeff i).coeff j ∈ Φ w848696 := fun i j => by
    by_cases hx : (G₀.coeff i).coeff j = 0
    · rw [hx]
      exact zero_mem _
    · exact subset_adjoin ℚ _ (Or.inl ⟨i, j, rfl, hx⟩)
  have hmem : ∀ O ∈ R, v080867 O t ∈ Φ w848696 ∧ v080867 O y ∈ Φ w848696 := fun O hO => by
    rw [← hΦ O hO]
    exact ⟨subset_adjoin ℚ _ (Or.inr ⟨O, hO.1, le_rfl, Or.inl rfl⟩),
      subset_adjoin ℚ _ (Or.inr ⟨O, hO.1, le_rfl, Or.inr rfl⟩)⟩
  have := w540039 hG hF hW hSub hL hK hB hg G₀ t y (T w848696) (s w848696) R hKc w287891 hm hd
      w159613
    (hs0 w848696) hT w639332 fun O hO => ⟨(hmem O hO).1, (hmem O hO).2, w068668 O hO⟩
  rwa [show finrank ℚ (adjoin ℚ (T w848696)) = k from w474133.2] at this

private theorem w873109 {G : ℕ → ℕ} (hG : w767388 G) {g k b : ℕ} (hgb : g ≤ b) (w777486 : k ≤ b) :
    w184559 G g k ≤ G^[28] b := by
  have up : ∀ {i j x : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => v119957 hG
      hx hij
  have hg0 : g ≤ G^[0] b := hgb
  have w532320 : k ≤ G^[0] b := w777486
  have h4 : 4 ≤ G^[1] b := w526377 hG b le_rfl
  have h1 : 1 ≤ G^[1] b := w526377 hG b (by norm_num)
  have h2 : 2 ≤ G^[1] b := w526377 hG b (by norm_num)
  have hgg : g * g ≤ G^[1] b := w475500 hG hg0 hg0
  have w608430 : g * g * g ≤ G^[2] b := w475500 hG hgg (up hg0 (by norm_num))
  have w306891 : 4 * 4 ≤ G^[2] b := w475500 hG h4 h4
  have hn : w110500 g ≤ G^[3] b := by
    have := w475500 hG w306891 w608430
    calc w110500 g = 12 * (g * g * g) := by simp only [w110500]; ring
      _ ≤ 4 * 4 * (g * g * g) := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ _ := this
  have ha : G (w110500 g) ≤ G^[4] b := w114545 hG hn
  have hc : G k ≤ G^[1] b := w114545 hG w532320
  have w158765 : G (w110500 g) + 2 ≤ G^[5] b := w877084 hG ha (up h2 (by norm_num))
  have hsq : (G (w110500 g) + 2) ^ 2 ≤ G^[6] b := by
    rw [pow_two]
    exact w475500 hG w158765 w158765
  have hk' : w047499 G g ≤ G^[7] b := w475500 hG (up h4 (by norm_num)) hsq
  have w190087 : w110500 g + w047499 G g ≤ G^[8] b := w877084 hG (up hn (by norm_num)) hk'
  have w497564 : w110500 g + w047499 G g + k ≤ G^[9] b := w877084 hG w190087 (up w532320 (by
      norm_num))
  have w431311 : 4 * (G (w110500 g) + 2) ≤ G^[6] b := w475500 hG (up h4 (by norm_num)) w158765
  have w065977 : 4 * (G (w110500 g) + 2) * G (w110500 g) ≤ G^[7] b :=
    w475500 hG w431311 (up ha (by norm_num))
  have w460905 : 4 * (G (w110500 g) + 2) * G (w110500 g) * G k ≤ G^[8] b :=
    w475500 hG w065977 (up hc (by norm_num))
  have hg' : w324695 G g k ≤ G^[11] b :=
    w877084 hG (up (w114545 hG w497564) (by norm_num)) (up w460905 (by norm_num))
  have he : G (w324695 G g k) ≤ G^[12] b := w114545 hG hg'
  have w657095 : G (w110500 g + G (w324695 G g k)) ≤ G^[14] b :=
    w114545 hG (w877084 hG (up hn (by norm_num)) he)
  have w036682 : G (w110500 g + w047499 G g + G (w324695 G g k)) ≤ G^[14] b :=
    w114545 hG (w877084 hG (up w190087 (by norm_num)) he)
  have hKc : G (w110500 g + w047499 G g) ≤ G^[9] b := w114545 hG w190087
  have hae : G (w110500 g) * G (w324695 G g k) ≤ G^[13] b := w475500 hG (up ha (by
      norm_num)) he
  have hs1 : G (w110500 g) * G (w324695 G g k) + G (w110500 g + w047499 G g) ≤ G^[14]
      b :=
    w877084 hG hae (up hKc (by norm_num))
  have w344415 : (G (w110500 g) + 2) *
      (G (w110500 g) * G (w324695 G g k) + G (w110500 g + w047499 G g)) ≤ G^[15] b :=
    w475500 hG (up w158765 (by norm_num)) hs1
  have w874173 := w877084 hG (up hae (by norm_num)) w344415
  have w122819 := w877084 hG w874173 (up ha (by norm_num))
  have w696009 := w877084 hG w122819 (up h1 (by norm_num))
  have w940935 := w475500 hG (up h2 (by norm_num)) w696009
  have hM : w247143 G g k ≤ G^[20] b := w877084 hG (up h1 (by norm_num)) w940935
  have hc1 : 1 + G k ≤ G^[5] b := w877084 hG (up h1 (by norm_num)) (up hc (by norm_num))
  have hac : G (w110500 g) * (1 + G k) ≤ G^[6] b := w475500 hG (up ha (by norm_num)) hc1
  have hM1 : 1 + w247143 G g k ≤ G^[21] b := w877084 hG (up h1 (by norm_num)) hM
  have w445283 := w475500 hG (up hac (by norm_num)) hM1
  have hΛ : w345416 G g k ≤ G^[23] b := w877084 hG w445283 (up hae (by norm_num))
  have w449924 : G (k + w345416 G g k) ≤ G^[25] b :=
    w114545 hG (w877084 hG (up w532320 (by norm_num)) hΛ)
  have w674330 := w877084 hG (up w036682 (by norm_num)) w449924
  have w399631 := w877084 hG (up w657095 (by norm_num)) w674330
  exact w877084 hG (up ha (by norm_num)) w399631

private theorem w754256 {G : ℕ → ℕ} (hG : w767388 G) (g d : ℕ) :
    (∑ k ∈ Finset.range (d + 1), w184559 G g k) * (2 * w110500 g) ≤ G^[99] (g + d) := by
  set b := g + d
  have up : ∀ {i j x : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => v119957 hG
      hx hij
  have hsum : ∑ k ∈ Finset.range (d + 1), w184559 G g k ≤ (d + 1) * G^[28] b := by
    calc ∑ k ∈ Finset.range (d + 1), w184559 G g k ≤ ∑ _k ∈ Finset.range (d + 1), G^[28] b :=
          Finset.sum_le_sum fun k hk => w873109 hG (by omega)
            (by have := Finset.mem_range.1 hk; omega)
      _ = (d + 1) * G^[28] b := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have w110546 : d + 1 ≤ G^[2] b := w877084 hG (up (show d ≤ G^[0] b by simp [b]) (by norm_num))
    (w526377 hG b (by norm_num))
  have hs := w475500 hG (up w110546 (by norm_num)) (le_refl (G^[28] b))
  have hg0 : g ≤ G^[0] b := by simp [b]
  have hgg : g * g ≤ G^[1] b := w475500 hG hg0 hg0
  have w608430 : g * g * g ≤ G^[2] b := w475500 hG hgg (up hg0 (by norm_num))
  have h4 : 4 ≤ G^[1] b := w526377 hG b le_rfl
  have w306891 : 4 * 4 ≤ G^[2] b := w475500 hG h4 h4
  have h2 : 2 ≤ G^[1] b := w526377 hG b (by norm_num)
  have h2n : 2 * w110500 g ≤ G^[4] b := by
    have w503667 := w475500 hG w306891 w608430
    have := w475500 hG (up h2 (by norm_num)) w503667
    calc 2 * w110500 g = 2 * (12 * (g * g * g)) := by simp only [w110500]; ring
      _ ≤ 2 * (4 * 4 * (g * g * g)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by norm_num))
      _ ≤ _ := this
  have w728137 := w475500 hG (hsum.trans hs) (up h2n (by norm_num))
  exact up w728137 (by norm_num)

end w244104

theorem w107846 : w244104 := by
  intro hV hM hF G G' hGG' hW hSub hL hK hB F _ _ K _ _ hKc hg2
  obtain ⟨hG, hG'⟩ := hGG'
  obtain ⟨G₀, t, y, hm, w795580, w159613⟩ := w823247.w404403 hM hKc rfl hg2
  set n := w110500 (w236986 F K) with hn
  set w488775 := ∑ k ∈ Finset.range (finrank ℚ F + 1), w244104.w184559 G (w236986 F K) k
      with w259668
  have w483853 : ((fun O : v566686 F K => v080867 O t) '' Set.univ).encard ≤ w488775 :=
    w244104.w368402 _ fun S _ hS =>
      w244104.w578967 hG hF hW hSub hL hK hB hg2 _ G₀ t y rfl hKc rfl hm w795580
          w159613 S hS
  have hfin : ((fun O : v566686 F K => v080867 O t) '' Set.univ).Finite := Set.finite_of_encard_le_coe
      w483853
  have hpos : 0 < finrank F⟮t⟯ K := by
    rw [← hm.natDegree_eq]
    exact hm.natDegree_pos
  have hfd : FiniteDimensional F⟮t⟯ K := Module.finite_of_finrank_pos hpos
  have w423081 : ∀ c : F, {O : v566686 F K | v080867 O t = c}.encard ≤ ((2 * n : ℕ) : ℕ∞) := by
    intro c
    refine ((hV F K).2 t hm.transcendental hfd c).trans ?_
    have : finrank F⟮t⟯ K ≤ n := by
      rw [← hm.natDegree_eq]
      exact w795580.1
    exact_mod_cast (by omega : 2 * finrank F⟮t⟯ K ≤ 2 * n)
  have hcover : (Set.univ : Set (v566686 F K)) ⊆ ⋃ c ∈ hfin.toFinset, {O | v080867 O t = c} := by
    intro O _
    exact Set.mem_biUnion (hfin.mem_toFinset.2 ⟨O, trivial, rfl⟩) rfl
  have w725415 : (v566686 F K).encard ≤ ((w488775 * (2 * n) : ℕ) : ℕ∞) := by
    have e1 : (v566686 F K).encard = (Set.univ : Set (v566686 F K)).encard := by
      rw [Set.encard_univ]
      rfl
    rw [e1]
    refine (Set.encard_le_encard hcover).trans ((w823247.v237381 _ _).trans ?_)
    refine (Finset.sum_le_sum fun c _ => w423081 c).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (hfin.toFinset.card : ℕ∞) ≤ w488775 := by
      rw [← Set.Finite.encard_eq_coe_toFinset_card]
      exact w483853
    push_cast
    gcongr
  refine w725415.trans ?_
  exact_mod_cast (w244104.w754256 hG (w236986 F K) (finrank ℚ F)).trans (hG' _)

end w387988.w897473
