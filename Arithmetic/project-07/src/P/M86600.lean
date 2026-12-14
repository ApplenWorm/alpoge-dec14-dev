module
public import P.M16056
public import P.M01572
import P.M60196
import P.M07837
import P.M41812

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111 Finset
  w387988.w897473.w785108

private theorem w187033 {T₀ T a w229605 C Hc ℓ κ H₀ H E w435135 w528174 w219224 : ℝ}
    (hT₀ : 1 ≤ T₀) (w414016 : T₀ ≤ T) (ha : a ≤ T₀) (w066802 : 0 ≤ w229605) (w406952 : w229605 ≤ T₀) (w819175 : 0 ≤ C)
    (hC : C ≤ 2 * T₀ ^ 2) (w534096 : 0 ≤ Hc) (w069535 : Hc ≤ 4 * T₀ ^ 2 * (1 + H)) (w122429 : 0 ≤ ℓ) (hℓ : ℓ ≤ T)
    (hκ : κ ≤ 8 * T₀ ^ 4) (w004413 : 0 ≤ H₀) (hH : 0 ≤ H) (hE : 0 ≤ E) (hk : 1 ≤ w219224)
    (w859586 : 1000 * T₀ ^ 10 ≤ w435135) (w862522 : 1000 * T ^ 10 ≤ w528174) :
    a * (1 + H₀ + (E + w229605 * (C * Hc / w219224 + 2 * ℓ))) ≤ w435135 * (1 + H₀ + E + H / w219224) + w528174 ∧
      κ * (E + (C * Hc / w219224 + 2 * ℓ)) ≤ w435135 * (E + H / w219224) + w528174 := by
  have w532320 : 0 < w219224 := by linarith
  have hh' : 0 ≤ H / w219224 := div_nonneg hH w532320.le
  have w510383 : 1 / w219224 ≤ 1 := by rw [div_le_one w532320]; exact hk
  have w488307 : 0 ≤ 1 / w219224 := by positivity
  have w404670 : 0 ≤ T₀ := by linarith
  have w618489 : C * Hc ≤ 8 * T₀ ^ 4 * (1 + H) := by
    calc C * Hc ≤ (2 * T₀ ^ 2) * (4 * T₀ ^ 2 * (1 + H)) := mul_le_mul hC w069535 w534096 (by positivity)
      _ = 8 * T₀ ^ 4 * (1 + H) := by ring
  have w966046 : 0 ≤ C * Hc / w219224 := by positivity
  have hX : C * Hc / w219224 ≤ 8 * T₀ ^ 4 * (1 + H / w219224) := by
    calc C * Hc / w219224 ≤ 8 * T₀ ^ 4 * (1 + H) / w219224 := div_le_div_of_nonneg_right w618489 w532320.le
      _ = 8 * T₀ ^ 4 * (1 / w219224 + H / w219224) := by ring
      _ ≤ 8 * T₀ ^ 4 * (1 + H / w219224) := by gcongr
  have w216720 : T₀ ^ 4 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have w240912 : T₀ ^ 6 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have w795835 : T₀ ^ 8 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have w857782 : T₀ ≤ T₀ ^ 10 := by simpa using pow_le_pow_right₀ hT₀ (show 1 ≤ 10 by norm_num)
  have w479972 : 1 ≤ T := hT₀.trans w414016
  have w337249 : T ^ 5 ≤ T ^ 10 := pow_le_pow_right₀ w479972 (by norm_num)
  have w633399 : T₀ ^ 4 * T ≤ T ^ 5 := by
    calc T₀ ^ 4 * T ≤ T ^ 4 * T := by gcongr
      _ = T ^ 5 := by ring
  have w842242 : T₀ ^ 2 * T ≤ T ^ 5 := by
    calc T₀ ^ 2 * T ≤ T ^ 2 * T := by gcongr
      _ = T ^ 3 := by ring
      _ ≤ T ^ 5 := pow_le_pow_right₀ w479972 (by norm_num)
  have w957931 : 0 ≤ T ^ 10 := by positivity
  constructor
  · have hQ : 0 ≤ 1 + H₀ + E + H / w219224 := by positivity
    have hinner : 1 + H₀ + (E + w229605 * (C * Hc / w219224 + 2 * ℓ)) ≤
        (1 + H₀ + E) + T₀ * (8 * T₀ ^ 4 * (1      + H / w219224)) + 2 * T₀ * T := by
      have : w229605 * (C * Hc / w219224 + 2 * ℓ) ≤ T₀ * (8 * T₀ ^ 4 * (1 + H / w219224) + 2 * T) :=
        mul_le_mul w406952 (by linarith) (by positivity) w404670
      linarith
    have w096747 : 0 ≤ 1 + H₀ + (E + w229605 * (C * Hc / w219224 + 2 * ℓ)) := by positivity
    calc a * (1 + H₀ + (E + w229605 * (C * Hc / w219224 + 2 * ℓ)))
        ≤ T₀ * ((1 + H₀ + E) + T₀ * (8 * T₀ ^     4 * (1 + H / w219224)) + 2 * T₀ * T) :=
          mul_le_mul ha hinner w096747 w404670
      _ = T₀ * (1 + H₀ + E) + 8 * T₀ ^ 6 * (1     + H / w219224) + 2 * (T₀ ^ 2 * T) := by ring
      _ ≤ 9 * T₀ ^ 10 * (1 + H₀ + E + H / w219224) + 2 * T ^ 5 := by
          have e1 : T₀ * (1 + H₀ + E) ≤ T₀ ^      10 * (1 + H₀ + E + H / w219224) :=
            mul_le_mul w857782 (by linarith) (by  positivity) (by positivity)
          have e2 : 8 * T₀ ^ 6 * (1 + H / w219224) ≤ 8 * T₀ ^ 10 * (1 + H₀ + E + H / w219224) := by
            have : 1 + H / w219224 ≤ 1 + H₀ + E + H / w219224 := by linarith
            have := mul_le_mul w240912 this (by positivity) (by positivity)
            linarith
          linarith
      _ ≤ w435135 * (1 + H₀ + E + H / w219224) + w528174 := by
          have : 9 * T₀ ^ 10 ≤ w435135 := by linarith [pow_nonneg w404670 10]
          have := mul_le_mul_of_nonneg_right      this hQ
          linarith
  · have hinner : E + (C * Hc / w219224 + 2 * ℓ) ≤ E + 8 * T₀ ^ 4 * (1 + H / w219224) + 2 * T := by linarith
    have w096747 : 0 ≤ E + (C * Hc / w219224 + 2 * ℓ) := by positivity
    calc κ * (E + (C * Hc / w219224 + 2 * ℓ)) ≤ 8 * T₀ ^ 4 * (E + 8 * T₀ ^ 4 * (1 + H / w219224) + 2 * T) :=
          mul_le_mul hκ hinner w096747 (by positivity)
      _ = 8 * T₀ ^ 4 * E + 64 * T₀ ^ 8 * (H / w219224) + (64 * T₀ ^ 8 + 16 * (T₀ ^ 4 * T)) := by     ring
      _ ≤ w435135 * (E + H / w219224) + w528174 := by
          have e1 : 8 * T₀ ^ 4 * E ≤ w435135 * E := by
            apply mul_le_mul_of_nonneg_right _ hE; linarith [pow_nonneg w404670 10]
          have e2 : 64 * T₀ ^ 8 * (H / w219224) ≤ w435135 * (H / w219224) := by
            apply mul_le_mul_of_nonneg_right _ hh'; linarith [pow_nonneg w404670 10]
          have w694113 : 64 * T₀ ^ 8 + 16 * (T₀ ^ 4 * T) ≤ w528174 := by
            have : T₀ ^ 8 ≤ T ^ 10 := w795835.trans (pow_le_pow_left₀ w404670 w414016 10)
            linarith
          linarith

private theorem w717380 (w229605 I : ℕ) : w124661 w229605 I ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (w229605 + 1) ^ 2 := by
  unfold w124661
  have h1 : (0 : ℝ) ≤ 1 + I * 2 ^ I := by positivity
  have h2 : (1 : ℝ) ≤ w229605 + 1 := by linarith [(Nat.cast_nonneg w229605 : (0 : ℝ) ≤ w229605)]
  have h3 : (w229605 + 1 : ℝ) ≤ (w229605 + 1) ^ 2 := by nlinarith
  calc (100 : ℝ) * (1 + I * 2 ^ I) * (w229605 + 1) ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (w229605 + 1) := by gcongr; norm_num
    _ ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (w229605 + 1) ^ 2 := by gcongr

private theorem w739315 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem w568684 {F : Type} [Field F] [NumberField F] (G : F[X][X]) : 0 ≤ v319926 G :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => w739315 _

set_option maxHeartbeats 4000000 in
theorem w419296 : w207822 := by
  intro hpf w618006 w502249 w784412 w143016 w689785 w814931 w697183 hgauge w633918 w462103 w513773
    hbl w013595 hpe hee w326185 w596599 hgd w247319 hgs w783857 w501619 G G' w513829 hrep hcov w581550 hfh w270960 w298783
  classical
  have w922230 : Lift G G^[99] := ⟨w513829.1, fun _ => le_rfl⟩
  have w270241 := w633918 hbl w501619 w013595 hgd w247319 G G^[99] w922230 hrep
  have w400503 := w462103 hgauge w618006 hbl hpe hee w326185 w596599 hgd hgs w783857 G G^[99] w922230 hrep hcov w581550 hfh w270960 w298783
  have w800715 := w513773 hbl w013595 w596599 G G^[99] w922230 hrep hcov
  intro F K _ _ _ _ 𝓑 P₀ y g k H₀ H q M _ _ P j o a₀ a₁ w240261 w803135 hq w605118 hM ho ha
  have hI2 : 2 ≤ Fintype.card 𝓑.v185394 := Fintype.one_lt_card_iff.2 ⟨a₀, a₁, ha⟩
  have hgen : 2 ≤ w236986 F K := by rw [(w596599 F K 𝓑).2.2.2.1 w240261.smooth]; exact hI2
  have hg2 : 2 ≤ g := hI2.trans w240261.card_le
  have w004413 : 0 ≤ H₀ := (w568684 P₀).trans w240261.height_le
  have hH : 0 ≤ H := w004413.trans w803135
  have w839725 : g ≤ G^[99] g := ((hbl G w513829.1).2.2.2.1 0 99 g g (by norm_num) le_rfl)
  obtain ⟨n₁, Φ₁, w044363, B₁, hn₁, hΦ₁, w925172, hB₁, w124573⟩ :=
    w270241 F K 𝓑 P₀ y g H₀ H q M P j o a₀ a₁ w240261 w803135 hq w605118 hM ho ha
  obtain ⟨n₂, Φ₂, Λ, w029693, Sc, w106531, h, r, N, B₂, hn₂, hΦ₂, w646187, hΛ, w706464, w443799, w399010, w471352, hh,
    hr, w595136, hN, hB₂, hch⟩ := w400503 F K 𝓑 P₀ y g k H₀ H q M P j w240261 w803135 hq w605118 ⟨a₀⟩ hM
  obtain ⟨w457383, S₀, B₃, w922565, w929725, w209012, w028606, hlo⟩ := w800715 F K 𝓑 P₀ y g H₀ w240261 hgen
  obtain ⟨w357815, w734571, w064255, w002300, w970961, w144612⟩ := hcov F K 𝓑 P₀ y g H₀ w240261
  have w246799 : ∀ f ∈ Λ, ∃ w439279 : Set (v566686 F K), w439279.encard ≤ G (G^[99] g) ∧ ∀ O ∉ w439279,
      ht (v080867 O f) ≤ G (G^[99] g) * (1 + G^[99] g * (1 + H) + ht (v080867 O 𝓑.t) + ht (v080867 O y)) :=
    fun f hf => (w465574 hrep w240261 w839725 (by
      have h1 : (1 : ℝ) ≤ (G^[99] g : ℝ) := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
      nlinarith) (hΛ f hf).2).2
  choose! w257663 w527030 w545789 using w246799
  set w962642 : Finset K := insert 𝓑.t w357815 with w144456
  set w306442 : Finset K := (w457383 ∪ w962642) ∪ (w457383 ∪ w962642).image 𝓑.D with w795795
  set Ψ : Finset K := (Finset.univ.image 𝓑.s ∪ Finset.univ.image fun a => 𝓑.D (𝓑.s a)) ∪ w306442 with hΨ
  set Φ : Fin (n₁ + n₂ + Ψ.card) → K :=
    Fin.append (Fin.append Φ₁ Φ₂) fun i => (Ψ.equivFin.symm i : K) with hΦ
  have w133111 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.castAdd n₂ f)) = Φ₁ f := fun f => by simp [hΦ]
  have w533180 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.natAdd n₁ f)) = Φ₂ f := fun f => by simp [hΦ]
  have w700945 : ∀ f (hf : f ∈ Ψ), Φ (Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩)) = f := fun f hf => by simp [hΦ]
  have w578492 : ∀ i, ∀ u ∈ w106531 i, u ∈ P.v121055 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0 :=
    fun i u hu => ⟨IntermediateField.adjoin.mono _ _ _ (Set.biUnion_subset_biUnion_left (by simp))
      (w471352 i u hu).2.2, (w706464 _ (w471352 i u hu).2.1).1⟩
  have w213236 : ∀ u ∈ w962642, 𝓑.D u ≠ 0 := fun u hu => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [𝓑.w308399]; exact one_ne_zero
    · exact (w002300 u hu).1
  obtain ⟨Ξ, w264715, hT, hT', hsub, hdiff, w775088, w675161⟩ := w697183 w247319 F K w240261.w482450 𝓑 w240261.smooth M P j o a₀ a₁ ho
    ha w106531 w457383 w962642 w578492 (fun u hu => (w929725 u hu).1) w213236
  set dt : P.L := (Matrix.of fun b c => v821038 P (.inr (j c)) b).det with hdt
  set U : Finset P.L :=
    ((Finset.univ ×ˢ w306442).image fun p : M × K => P.x (.inr p.1) p.2) ∪
    ((Finset.univ.filter fun p : M × M => p.1 ≠ p.2).image fun p =>
      P.x (.inr p.1) 𝓑.t - P.x (.inr p.2) 𝓑.t) ∪ {1, dt} ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => v455516 P j o a₀ a₁ i) ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i =>
      P.pd (.inr i) (v455516 P j o a₀ a₁ i)) ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => v739766 P j o a₀ a₁ i) ∪
    ((Finset.univ ×ˢ Finset.univ.filter fun i => i ∉ Set.range j).image fun p : 𝓑.v185394 × M =>
      w495069 P j p.1 p.2) with hU
  set 𝒰 : Finset P.L := w044363 ∪ w029693 ∪ U with h𝒰
  set S : Finset F := Sc ∪ w734571 ∪ S₀ ∪ {(N : F)} with hS
  set B : Set (v566686 F K) := B₁ ∪ B₂ ∪ B₃ ∪ ⋃ f ∈ Λ, w257663 f with hB
  have w767853 : ∀ i, ∀ f ∈ w306442, P.x (.inr i) f ∈ U := fun i f hf => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2
      ⟨(i, f), Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩, rfl⟩))))))
  have w109544 : ∀ i l, i ≠ l → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ U := fun i l w425870 => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨(i, l), Finset.mem_filter.2 ⟨Finset.mem_univ _, w425870⟩, rfl⟩))))))
  have w721042 : (1 : P.L) ∈ U := by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp)))))
  have w417225 : ∀ i ∉ insert o (Set.range j), v455516 P j o a₀ a₁ i ∈ U ∧ P.pd (.inr i) (v455516 P j o a₀ a₁ i) ∈ U :=
    fun i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact ⟨Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩)))), Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩)))⟩
  have w509185 : ∀ u ∈ U, u ∈ 𝒰 := fun u hu => by rw [h𝒰]; exact Finset.mem_union_right _ hu
  have w346791 : ∀ u ∈ w029693, u ∈ 𝒰 := fun u hu => by
    rw [h𝒰]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hu)
  have w746718 : ∀ i, ∀ u, u ∈ Ξ i ∨ u ∈ w264715 i → u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰 := by
    intro i u hu
    rcases w675161 i u (Finset.mem_union.2 hu) with hc | ⟨f, hf, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨hi, rfl⟩
    · exact ⟨w346791 _ (w471352 i u hc).1, w346791 _ (w471352 i u hc).2.1⟩
    · refine ⟨w509185 _ (w767853 i f (Finset.mem_union_left _ hf)), ?_⟩
      have hpd : P.pd (.inr i) (P.x (.inr i) f) = P.x (.inr i) (𝓑.D f) := by simp [P.w981607]
      rw [hpd]
      exact w509185 _ (w767853 i _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf)))
    · refine ⟨w509185 _ (w109544 i l (Ne.symm hl)), ?_⟩
      have hpd : P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) = 1 := by
        simp [P.w981607, Ne.symm hl, 𝓑.w308399]
      rw [hpd]
      exact w509185 _ w721042
    · exact ⟨w509185 _ (w417225 i hi).1, w509185 _ (w417225 i hi).2⟩
  have w455764 := w785108.w768633 hbl w501619 w247319 w513829 hrep P j o a₀ a₁ w240261 w803135 hM ho ha hg2 w004413 hH w839725
    hn₁ hΦ₁ w925172 hB₁ hn₂ hΦ₂ w646187 w706464 w443799 w399010 w595136 hN hB₂ w922565 w929725 w209012 w028606 w064255 w002300 w970961 w527030 hT hT' hdiff w306442 Ψ w795795 hΨ
    Φ w133111 w533180 w700945 (fun f => by simp [hΦ]) U 𝒰 S B hU h𝒰 hS hB
  refine ⟨n₁ + n₂ + Ψ.card, Φ, 𝒰, S, Ξ, w264715, B, w455764.1, w455764.2.1, w455764.2.2.1, w455764.2.2.2.1, hT, hT',
    w746718, w455764.2.2.2.2, ?_⟩
  intro x z E hE hx w000881 hz hsF hsB
  have hxB : ∀ i, x i ∉ B₁ ∧ x i ∉ B₂ ∧ x i ∉ B₃ ∧ ∀ f ∈ Λ, x i ∉ w257663 f := fun i => by
    have h1 := (hx i).1
    rw [hB] at h1
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at h1
    exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, fun f hf => h1.2 f hf⟩
  have w609280 : ∀ i f, Φ f ∈ (x i).1 := fun i f => (hx i).2.2 f
  have w539238 : ∀ i, ∀ f ∈ Ψ, f ∈ (x i).1 := fun i f hf => by rw [← w700945 f hf]; exact w609280 i _
  have hmem : ∀ i, ∀ f ∈ (x i).1, P.x (.inr i) f ∈ z.A ∧ z.val (P.x (.inr i) f) = v080867 (x i) f :=
    fun i f hf => w000881.mem (.inr i) f hf
  have w338755 : ∀ u, z.val u ≠ 0 → u ∈ z.A := fun u hu => by
    by_contra hn; exact hu (w439130.w843312.w448691.w261640.w008794 z hn)
  have w416294 : ∀ u ∈ U, z.val u ≠ 0 := fun u hu => hz u (w509185 u hu)
  have w533352 : ∀ f ∈ w306442, f ∈ Ψ := fun f hf => Finset.mem_union_right _ hf
  have w693839 : ∀ a, 𝓑.s a ∈ Ψ := fun a =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have w961868 : ∀ a, 𝓑.D (𝓑.s a) ∈ Ψ := fun a =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩))
  have w294057 : ∀ u ∈ w962642, u ∈ w306442 ∧ 𝓑.D u ∈ w306442 := fun u hu =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hu),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hu))⟩
  have w508794 : ∀ u ∈ w457383, u ∈ w306442 ∧ 𝓑.D u ∈ w306442 := fun u hu =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hu),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hu))⟩
  have ev : ∀ i, ∀ f ∈ Ψ, v080867 (x i) f = z.val (P.x (.inr i) f) := fun i f hf =>
    (hmem i f (w539238 i f hf)).2.symm
  obtain ⟨w557112, w885543, w852143⟩ := w124573 x z
    (fun i => ⟨(hxB i).1, (hx i).2.1, fun f => by rw [← w133111]; exact w609280 i _⟩) w000881
    (fun u hu => hz u (by rw [h𝒰]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hu)))
  obtain ⟨c, m, e, w123168, w981456⟩ := hch x z
    (fun i => ⟨(hxB i).2.1, (hx i).2.1, fun f => by rw [← w533180]; exact w609280 i _⟩) w000881
    (fun u hu => hz u (w346791 u hu))
  set w701712 : Finset F := (Finset.univ ×ˢ Λ).image (fun p : M × K => v080867 (x p.1) p.2) with w099352
  set Hc : ℝ := G^[99] g * (1 + H) + G (G^[99] g) * (1 + G^[99] g * (1 + H) + 2 * H) with w069535
  have w417284 : (1 : ℝ) ≤ G^[99] g := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
  have w676111 : (0 : ℝ) ≤ G (G^[99] g) := Nat.cast_nonneg _
  have w534096 : 0 ≤ Hc := by rw [w069535]; positivity
  have w063818 : ∀ s ∈ Sc ∪ w701712, ht s ≤ Hc := by
    intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · have h1 := (w399010 s hs).2
      have h2 : 0 ≤ (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + 2 * H) := by positivity
      rw [w069535]; linarith
    · obtain ⟨⟨i, f⟩, hp, rfl⟩ := Finset.mem_image.1 hs
      have hf : f ∈ Λ := (Finset.mem_product.1 hp).2
      have h1 := w545789 f hf (x i) ((hxB i).2.2.2 f hf)
      have w038255 := ((hx i).2.1.2.2 𝓑.t (Or.inl rfl)).2
      have w342257 := ((hx i).2.1.2.2 y (Or.inr (Or.inl rfl))).2
      have h3 : (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + ht (v080867 (x i) 𝓑.t) + ht (v080867 (x i) y)) ≤
          G (G^[99] g) * (1 + G^[99] g * (1 + H) + 2 * H) := by
        apply mul_le_mul_of_nonneg_left _ w676111; linarith
      have h4 : 0 ≤ (G^[99] g : ℝ) * (1 + H) := by positivity
      rw [w069535]; linarith
  have hcov' : ∀ i (w : FinitePlace F), (∀ s ∈ S, w s = 1) → ∃ u ∈ w962642, w (z.val (P.x (.inr i) u)) = 1 ∧
      ∀ a b, w (z.val (v821038 P (.inr i) a)) ≤ w (z.val (P.x (.inr i) (𝓑.D u))) ∧
        w (z.val (v821038 P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
          z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (v821038 P (.inr i) b)) ≤
            w (z.val (P.x (.inr i) (𝓑.D u))) ^ 3 := by
    intro i w hw
    have w107972 : ∀ u ∈ w357815, v080867 (x i) u ≠ 0 := fun u hu => by
      have hu1 := (w294057 u (Finset.mem_insert_of_mem hu)).1
      rw [ev i u (w533352 u hu1)]; exact w416294 _ (w767853 i u hu1)
    have w631487 : IsNonarchimedean (w.1 : AbsoluteValue F ℝ) := fun a b => FinitePlace.add_le w a b
    obtain ⟨u, hu, hu1, hab⟩ := ((w144612 (x i) H (hx i).2.1 w107972) w.1).2 w631487
      (fun c hc => (hw c (by rw [hS]; simp [hc])).le)
    have hu' := w294057 u (Finset.mem_insert_of_mem hu)
    refine ⟨u, Finset.mem_insert_of_mem hu, ?_, fun a b => ⟨?_, ?_⟩⟩
    · rw [← ev i u (w533352 u hu'.1)]; exact hu1
    · have h1 := (hab a b).1
      rw [ev i _ (w693839 a), ev i _ (w533352 _ hu'.2)] at h1
      exact h1
    · have h1 := (hab a b).2
      have m1 := (hmem i _ (w539238 i _ (w693839 a))).1
      have w066881 := (hmem i _ (w539238 i _ (w961868 b))).1
      have w894543 := (hmem i _ (w539238 i _ (w693839 b))).1
      have w258653 := (hmem i _ (w539238 i _ (w961868 a))).1
      have w939007 : 𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a) ∈ (x i).1 :=
        sub_mem (mul_mem (w539238 i _ (w693839 a)) (w539238 i _ (w961868 b)))
          (mul_mem (w539238 i _ (w693839 b)) (w539238 i _ (w961868 a)))
      have hW : v080867 (x i) (𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a)) =
          z.val (v821038 P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
            z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (v821038 P (.inr i) b) := by
        rw [← (hmem i _ w939007).2, map_sub, map_mul, map_mul,
          w439130.w843312.w448691.w261640.v701206 z (z.A.mul_mem m1 w066881) (z.A.mul_mem w894543 w258653),
          w439130.w843312.w448691.w261640.v939105 z m1 w066881,
          w439130.w843312.w448691.w261640.v939105 z w894543 w258653]
        unfold v821038; ring
      rw [hW, ev i _ (w533352 _ hu'.2)] at h1
      exact h1
  have w055333 : ∀ i a, v821038 P (.inr i) a ∈ z.A ∧ P.x (.inr i) (𝓑.D (𝓑.s a)) ∈ z.A := fun i a =>
    ⟨(hmem i _ (w539238 i _ (w693839 a))).1, (hmem i _ (w539238 i _ (w961868 a))).1⟩
  have w697922 : dt ∈ U := by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp)))))
  have w927463 : dt ∈ z.A := w338755 _ (w416294 _ w697922)
  have w694404 : dt⁻¹ ∈ z.A := w000881.inv _ w927463 (w416294 _ w697922)
  have hadj : ∀ a b, (Matrix.of fun b c => v821038 P (.inr (j c)) b).adjugate a b ∈ z.A := by
    intro a b
    let A' : Matrix 𝓑.v185394 𝓑.v185394 z.A := fun b c => ⟨v821038 P (.inr (j c)) b, (w055333 (j c) b).1⟩
    have hA' : z.A.subtype.mapMatrix A' = Matrix.of fun b c => v821038 P (.inr (j c)) b := by ext; rfl
    rw [← hA', ← RingHom.map_adjugate]
    exact (A'.adjugate a b).2
  have hdc : ∀ a b, w006719 P j a b ∈ z.A := fun a b => by
    unfold w006719
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact z.A.mul_mem w694404 (hadj a b)
  have w953646 : ∀ a, ∀ i ∉ Set.range j, w495069 P j a i ∈ U := fun a i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inr (Finset.mem_image.2 ⟨(a, i), Finset.mem_product.2 ⟨Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, rfl⟩)
  have hUS : ∀ i ∉ insert o (Set.range j), v739766 P j o a₀ a₁ i ∈ U := fun i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩))
  have hS0 : ∀ s ∈ S, s ≠ 0 := by
    intro s hs; rw [hS] at hs
    simp only [Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with ((hs | hs) | hs) | rfl
    · exact (w399010 s hs).1
    · exact (w970961 s hs).1
    · exact (w209012 s hs).1
    · exact Nat.cast_ne_zero.2 (by omega)
  obtain ⟨w523213, w220781⟩ := w831500 hpf w618006 w502249 w784412 w143016 w689785 w814931 P j o a₀ a₁ k ho z S Sc w701712
    Ξ w264715 w106531 w962642 w457383 c h m e r N E Hc w000881.const
    (fun i u hu => Finset.mem_inter.1 (hsub i (Finset.mem_union_left _ hu)))
    (fun i f hf => Finset.mem_inter.1 (hsub i (Finset.mem_union_right _
      (Finset.mem_map_of_mem _ (Finset.mem_union_right _ hf)))))
    (fun i f hf => (Finset.mem_inter.1 (hsub i (Finset.mem_union_right _
      (Finset.mem_map_of_mem _ (Finset.mem_union_left _ hf))))).1)
    hdiff w775088
    (fun i u hu => ⟨hz _ (w746718 i u (Finset.mem_union.1 hu)).1, hz _ (w746718 i u (Finset.mem_union.1 hu)).2⟩)
    w055333 hdc (fun a i hi => w416294 _ (w953646 a i hi)) (fun i => hz _ (w346791 _ (hh i)))
    (fun i hi => w416294 _ (hUS i hi)) w123168 hr w595136 w000881.inv (by rw [hS]; simp)
    ⟨𝓑.t, Finset.mem_insert_self _ _⟩ (fun s hs => by rw [hS]; simp [hs]) w063818 w534096 hcov'
    (fun w μ hw hμ => ⟨fun ν hν hS' w827815 w234234 => (w981456 w μ hw hμ).1 ν hν hS'
      (fun i f hf => w827815 _ (Finset.mem_image.2 ⟨(i, f), Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩, rfl⟩)) w234234,
      (w981456 w μ hw hμ).2⟩) hE hsF hsB
  obtain ⟨w577920, w131845, w229610, -, w243289, h2g, w862522, w859586⟩ := w916908 hbl w513829 g k
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast w595136
  have w122429 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hℓ : Real.log N ≤ G^[110] (g + k) := by
    have h1 : Real.log N ≤ Real.log ((2 : ℝ) ^ G^[99] (g + k)) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hN)
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h3 : (G^[99] (g + k) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast w577920 99 (by norm_num) _ le_rfl
    have h4 : (0 : ℝ) ≤ G^[99] (g + k) := Nat.cast_nonneg _
    have h5 : (G^[99] (g + k) : ℝ) * Real.log 2 ≤ G^[99] (g + k) := mul_le_of_le_one_right h4 h2.le
    linarith
  have w474332 : g ≤ G^[110] g := by simpa using w131845 0 (by norm_num) g le_rfl
  have w995822 : (1 : ℝ) ≤ G^[110] g := by exact_mod_cast (show 1 ≤ G^[110] g by omega)
  have w060250 : (g : ℝ) ≤ G^[110] g := by exact_mod_cast w474332
  have w561615 : (G^[110] g : ℝ) ≤ (G^[110] g : ℝ) ^ 2 := by nlinarith
  have w345608 : (G^[110] g : ℝ) * G^[110] g = (G^[110] g : ℝ) ^ 2 := by ring
  have w404379 : (G^[99] g : ℝ) ≤ G^[110] g := by exact_mod_cast w131845 99 (by norm_num) g le_rfl
  have w962373 : (G (G^[99] g) : ℝ) ≤ G^[110] g := by
    have : G (G^[99] g) = G^[100] g := (Function.iterate_succ_apply' G 99 g).symm
    rw [this]; exact_mod_cast w131845 100 (by norm_num) g le_rfl
  have hMg : (Fintype.card M : ℝ) ≤ g := by exact_mod_cast hM
  have w859584 : (Fintype.card 𝓑.v185394 : ℝ) ≤ g := by exact_mod_cast w240261.card_le
  have hC : ((Sc.card : ℝ) + w701712.card) ≤ 2 * (G^[110] g : ℝ) ^ 2 := by
    have h1 : w701712.card ≤ Fintype.card M * Λ.card := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ]
    have w860464 : (w701712.card : ℝ) ≤ Fintype.card M * Λ.card := by exact_mod_cast h1
    have h2 : (Λ.card : ℝ) ≤ G^[99] g := by exact_mod_cast w646187
    have h3 : (Sc.card : ℝ) ≤ G^[99] g := by exact_mod_cast w443799
    have h4 : (Fintype.card M : ℝ) * Λ.card ≤ G^[110] g * G^[110] g :=
      mul_le_mul (hMg.trans w060250) (h2.trans w404379) (Nat.cast_nonneg _) (by linarith)
    linarith
  have w529800 : Hc ≤ 4 * (G^[110] g : ℝ) ^ 2 * (1 + H) := by
    rw [w069535]
    have h1 : (G^[99] g : ℝ) * (1 + H) ≤ G^[110] g * (1 + H) := mul_le_mul_of_nonneg_right w404379 (by linarith)
    have h2 : (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + 2 * H) ≤
        G^[110] g * (1 + G^[110] g * (1 + H) + 2 * H) :=
      mul_le_mul w962373 (by linarith) (by positivity) (by linarith)
    have e1 : (G^[110] g : ℝ) * (1 + H) ≤ (G^[110] g : ℝ) ^ 2 * (1 + H) :=
      mul_le_mul_of_nonneg_right w561615 (by linarith)
    have e2 : (G^[110] g : ℝ) * (1 + G^[110] g * (1 + H) + 2 * H) =
        (G^[110] g : ℝ) ^ 2 * (1 + H) + G^[110] g * (1 + 2 * H) := by ring
    have w694113 : (G^[110] g : ℝ) * (1 + 2 * H) ≤ 2 * ((G^[110] g : ℝ) ^ 2 * (1 + H)) := by
      have : (G^[110] g : ℝ) * (1 + 2 * H) ≤ 2 * ((G^[110] g : ℝ) * (1 + H)) := by nlinarith
      linarith
    linarith
  have hκ : w124661 (Fintype.card M) (Fintype.card 𝓑.v185394) ≤ 8 * (G^[110] g : ℝ) ^ 4 := by
    refine (w717380 _ _).trans ?_
    have w801017 : (10 : ℝ) ^ 6 * 2 ^ g ≤ G^[110] g := by exact_mod_cast h2g
    have hI2 : (2 : ℝ) ^ Fintype.card 𝓑.v185394 ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) w240261.card_le
    have hA : (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.v185394 * 2 ^ Fintype.card 𝓑.v185394) ≤ 2 * (G^[110] g) ^ 2 := by
      have h1 : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
      have h3 : (Fintype.card 𝓑.v185394 : ℝ) * 2 ^ Fintype.card 𝓑.v185394 ≤ g * 2 ^ g :=
        mul_le_mul w859584 hI2 (by positivity) (Nat.cast_nonneg _)
      have h4 : (10 : ℝ) ^ 6 * (g * 2 ^ g) ≤ G^[110] g * G^[110] g := by
        have : (10 : ℝ) ^ 6 * (g * 2 ^ g) = g * (10 ^ 6 * 2 ^ g) := by ring
        rw [this]; exact mul_le_mul w060250 w801017 (by positivity) (by linarith)
      have h5 : (10 : ℝ) ^ 6 ≤ 10 ^ 6 * 2 ^ g := le_mul_of_one_le_right (by norm_num) h1
      have w911673 : (10 : ℝ) ^ 6 * (Fintype.card 𝓑.v185394 * 2 ^ Fintype.card 𝓑.v185394) ≤ 10 ^ 6 * (g * 2 ^ g) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
      have h7 : (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.v185394 * 2 ^ Fintype.card 𝓑.v185394) =
        10 ^ 6 + 10 ^ 6 * (Fintype.card 𝓑.v185394 * 2 ^ Fintype.card 𝓑.v185394) := by ring
      linarith
    have hB : ((Fintype.card M : ℝ) + 1) ^ 2 ≤ 4 * (G^[110] g) ^ 2 := by
      have h1 : (Fintype.card M : ℝ) + 1 ≤ 2 * G^[110] g := by linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (2 * (G^[110] g : ℝ)) ^ 2 = 4 * (G^[110] g) ^ 2 := by ring
      linarith
    calc (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.v185394 * 2 ^ Fintype.card 𝓑.v185394) * (Fintype.card M + 1) ^ 2
        ≤ (2 * (G^[110] g) ^ 2) * (4 * (G^[110] g) ^ 2) := mul_le_mul hA hB (by positivity) (by positivity)
      _ = 8 * (G^[110] g : ℝ) ^ 4 := by ring
  have w578897 : (1 : ℝ) ≤ k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have w877568 : 1000 * (G^[110] g : ℝ) ^ 10 ≤ G' g := by exact_mod_cast w859586
  have w821414 : 1000 * (G^[110] (g + k) : ℝ) ^ 10 ≤ G' (g + k) := by exact_mod_cast w862522
  have w604423 : (G^[110] g : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast w229610
  have w447083 := fun κ (hκ' : κ ≤ 8 * (G^[110] g : ℝ) ^ 4) => w187033 (T₀ := G^[110] g)
    (T := G^[110] (g + k)) (a := G^[99] g) (w229605 := Fintype.card M) (C := Sc.card + w701712.card) (Hc := Hc)
    (ℓ := Real.log N) (κ := κ) (H₀ := H₀) (H := H) (E := E) (w435135 := G' g) (w528174 := G' (g + k)) (w219224 := k + 1)
    w995822 w604423 w404379 (Nat.cast_nonneg _) (hMg.trans w060250)
    (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC w534096 w529800 w122429
    (by exact_mod_cast hℓ) hκ' w004413 hH hE w578897 w877568 w821414
  refine ⟨fun i => ?_, w557112, w885543, fun i hi => ⟨(w852143 i hi).1, (w852143 i hi).2.1, fun a => ?_,
    fun i' hi' => ⟨(w852143 i hi).2.2 i' hi', ?_⟩⟩⟩
  · have w951600 := hlo P.L (P.pd (.inr i)) (P.x (.inr i)) z (x i)
      (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) _ (hxB i).2.2.1 (hmem i) w000881.const
      (fun f => w439130.w843312.w448691.w948255.w559644 P i f) w000881.inv
      (fun u hu => ⟨w539238 i u (w533352 u (w508794 u hu).1), w539238 i _ (w533352 _ (w508794 u hu).2), by
        rw [ev i u (w533352 u (w508794 u hu).1)]; exact w416294 _ (w767853 i u (w508794 u hu).1)⟩)
      (fun s hs => Finset.mem_map_of_mem _ (by rw [hS]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hs)))
      (add_nonneg hE (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (div_nonneg (mul_nonneg
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) w534096) (by linarith)) (by linarith)))) (w523213 i)
    have hy0 := w739315 (v080867 (x i) y)
    have := (w447083 _ hκ).1
    linarith
  · have h1 := (w220781 i hi i hi).1 a
    have := (w447083 _ hκ).2
    linarith
  · have h1 := (w220781 i hi i' hi').2
    have := (w447083 _ hκ).2
    linarith

end w387988.w897473
