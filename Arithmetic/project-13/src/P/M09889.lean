import P.M97681

noncomputable section
namespace w439130.w906888
open NumberField Module

private lemma w517705 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    w733528 s ∅ J = ∏ i ∈ J, s i := by
  simp [w733528]

private def w403033 {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) : ℤ :=
  if (J.preimage f f.injective.injOn).map f = J then c (J.preimage f f.injective.injOn) else 0

private lemma w148857 {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin a)) : w403033 f c (J.map f) = c J := by
  simp [w403033, Finset.preimage_map]

private lemma w481308 {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) (w513829 : ¬ ∃ J₀ : Finset (Fin a), J₀.map f = J) : w403033 f c J = 0 := by
  unfold w403033
  split_ifs with h
  · exact absurd ⟨_, h⟩ w513829
  · rfl

private lemma w772934 {R : Type} [CommRing R] {a b : ℕ} (f : Fin a ↪ Fin b)
    (s : Fin b → R) (c : Finset (Fin a) → ℤ) : v080867 s (w403033 f c) = v080867 (s ∘ f) c := by
  unfold v080867
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.map (Finset.mapEmbedding f).toEmbedding))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, w148857,
      w517705, Finset.prod_map, Function.comp_apply]
  · intro J _ w513829
    rw [w481308 f c J, Int.cast_zero, zero_mul]
    rintro ⟨J₀, rfl⟩
    exact w513829 (Finset.mem_map_of_mem _ (Finset.mem_univ J₀))

private lemma w139622 {a b : ℕ} (f : Fin a ↪ Fin b) {c : Finset (Fin a) → ℤ}
    {ℓ B : ℝ} (hB : 0 ≤ B) (h : w548576 ℓ c B) : w548576 ℓ (w403033 f c) B := by
  intro J
  by_cases w513829 : ∃ J₀ : Finset (Fin a), J₀.map f = J
  · obtain ⟨J₀, rfl⟩ := w513829
    rw [w148857, Finset.card_map]
    exact h J₀
  · rw [w481308 f c J w513829]
    simpa using hB

private lemma w726963 {F : Type} [Field F] [NumberField F] {r : ℕ}
    {s : Fin r → 𝓞 F} {Λ Λ' : ℝ} (h : w899539 s Λ) (hΛ : Λ ≤ Λ') :
    w899539 s Λ' := by
  have he : Real.exp Λ ≤ Real.exp Λ' := Real.exp_le_exp.mpr hΛ
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨c, hc, hle⟩ := h.lift x
    refine ⟨c, hc, fun J => (hle J).trans ?_⟩
    have : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
    gcongr
  · obtain ⟨c, hc, hle⟩ := h.w305471 x hx
    exact ⟨c, hc, fun J => (hle J).trans he⟩

private lemma w671927 {F : Type} [Field F] (u : ℤ) :
    ((u : 𝓞 F) : F) = (u : F) := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_intCast]

private lemma w824215 {F : Type} [Field F] (x : 𝓞 F) (u : ℤ) :
    ((x + u : 𝓞 F) : F) = (x : F) + u := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_intCast]

private def w254931 {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) : ℤ :=
  K + 1 + ⌈house (x : F)⌉

private lemma w562019 {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) (u : ℤ)
    (hu : |u| ≤ K) : x + (w254931 K x : 𝓞 F) ≠ u := by
  intro h
  have hF : (x : F) = ((u - w254931 K x : ℤ) : F) := by
    have := congrArg (fun y : 𝓞 F => (y : F)) h
    rw [w824215, w671927] at this
    push_cast
    linear_combination this
  have hh := congrArg house hF
  rw [house_intCast] at hh
  have hc : house (x : F) ≤ (⌈house (x : F)⌉ : ℝ) := Int.le_ceil _
  have hu' : (u : ℝ) ≤ K := by
    have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
    linarith [le_abs_self (u : ℝ)]
  have habs : ((w254931 K x : ℤ) : ℝ) - u ≤ |(u : ℝ) - w254931 K x| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  push_cast at hh
  simp only [w254931] at habs hh
  push_cast at habs hh
  linarith

private lemma w627266 {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    |(w254931 K x : ℝ)| ≤ house (x : F) + K + 2 := by
  have h0 : 0 ≤ house (x : F) := house_nonneg _
  have hc0 : (0 : ℝ) ≤ ⌈house (x : F)⌉ := by exact_mod_cast Int.ceil_nonneg h0
  have hc1 : (⌈house (x : F)⌉ : ℝ) < house (x : F) + 1 := Int.ceil_lt_add_one _
  unfold w254931
  push_cast
  rw [abs_of_nonneg (by positivity)]
  linarith

private lemma w192857 {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    house (((x + (w254931 K x : 𝓞 F) : 𝓞 F)) : F) ≤ 2 * house (x : F) + K + 2 := by
  have h := house_add_le (x : F) ((w254931 K x : ℤ) : F)
  rw [house_intCast] at h
  have := w627266 K x
  rw [w824215]
  push_cast at h
  linarith

private lemma w957732 {H X Y g : ℝ} (hH : H ≤ X) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hg : Real.exp 1 * X * Y ≤ g) : 2 * H + Y + 1 ≤ 2 * g := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY),
    mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ X * Y)]

private lemma w904142 (F : Type) [Field F] [NumberField F] : 0 ≤ w836812 F := by
  unfold w836812
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma w605011 (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)

private lemma w116965 (F : Type) [Field F] [NumberField F] :
    1 ≤ w740804 F := by
  have hl := w904142 F
  have hn := w605011 F
  have w911673 : (6 : ℝ) ≤ 3 * w640820 F := by
    unfold w640820
    nlinarith [Real.one_le_exp hl, mul_le_mul hn hn zero_le_one (by linarith)]
  have h1 : (1 : ℝ) < Real.log 6 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  unfold w740804
  linarith [Real.log_le_log (by norm_num) w911673]

private lemma w486814 (F : Type) [Field F] [NumberField F] :
    (finrank ℚ F : ℝ) ≤ Real.exp (w740804 F) ∧
      w640820 F ≤ Real.exp (w740804 F) := by
  have hl := w904142 F
  have hn := w605011 F
  have hc : 0 < w640820 F := by unfold w640820; positivity
  have he : Real.exp (w740804 F) = 3 * w640820 F * Real.exp (w836812 F) := by
    unfold w740804
    rw [Real.exp_add, Real.exp_log (by positivity)]
  have h1 := Real.one_le_exp hl
  have w621878 : (finrank ℚ F : ℝ) ≤ w640820 F := by
    unfold w640820
    nlinarith [mul_le_mul hn hn zero_le_one (by linarith)]
  constructor <;> nlinarith

private lemma w094062 (F : Type) [Field F] [NumberField F] :
    1 + Real.log (finrank ℚ F) ≤ v436608 F := by
  have hn := w605011 F
  have hp : (finrank ℚ F : ℝ) ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) (finrank ℚ F)
  have hl : Real.log (finrank ℚ F) ≤ Nat.clog 2 (finrank ℚ F) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hp
  have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h0 : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F) := Nat.cast_nonneg _
  unfold v436608
  push_cast
  nlinarith

private lemma w468668 (F : Type) [Field F] [NumberField F] :
    8 * v436608 F * finrank ℚ F * w640820 F ≤
      Real.exp (10 * v436608 F * w740804 F) := by
  obtain ⟨hn, hc⟩ := w486814 F
  have hD := w116965 F
  have hd : (2 : ℝ) ≤ v436608 F := by
    have : 2 ≤ v436608 F := Nat.le_add_left 2 _
    exact_mod_cast this
  have w376869 : (8 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
  have w223204 : (v436608 F : ℝ) ≤ Real.exp (v436608 F * w740804 F) := by
    have := Real.add_one_le_exp ((v436608 F : ℝ) * w740804 F)
    nlinarith
  calc 8 * (v436608 F : ℝ) * finrank ℚ F * w640820 F
      ≤ Real.exp 7 * Real.exp (v436608 F * w740804 F) * Real.exp (w740804 F) *
          Real.exp (w740804 F) := by
        gcongr
        unfold w640820
        have := w904142 F
        positivity
    _ = Real.exp (7 + v436608 F * w740804 F + w740804 F + w740804 F) := by
        simp only [Real.exp_add]
    _ ≤ Real.exp (10 * v436608 F * w740804 F) := by
        apply Real.exp_le_exp.mpr
        nlinarith

private lemma w378803 {d D L : ℝ} (hd : 2 ≤ d) (hD : 1 ≤ D) (hDL : D ≤ L) :
    1 + 200 * d * D + (L - D) ≤ 300 * d * L ∧ 10 * d * D ≤ 300 * d * L ∧
      3 * D ≤ 200 * d * D ∧ 1 ≤ 300 * d * L ∧
      (300 * d * L + 2) * (9 * d) ≤ 10 ^ 5 * d ^ 2 * L ∧ 10 ^ 5 * d ^ 2 * D ≤ 10 ^ 5 * d ^ 2 * L ∧
      10 * (10 ^ 5 * d ^ 2 * L) + 5 ≤ 2 * 10 ^ 6 * d ^ 2 * L ∧
      D + 4 * d ^ 2 + 9 * d ≤ 2 * 10 ^ 6 * d ^ 2 * L := by
  have h1 : 2 ≤ d * D := by nlinarith
  have h3 : d * D ≤ d * L := mul_le_mul_of_nonneg_left hDL (by linarith)
  have h4 : 4 ≤ d ^ 2 := by nlinarith
  have h5 : d ≤ d ^ 2 := by nlinarith
  have w911673 : d ^ 2 ≤ d ^ 2 * L := le_mul_of_one_le_right (by positivity) (by linarith)
  have h7 : d ^ 2 * D ≤ d ^ 2 * L := mul_le_mul_of_nonneg_left hDL (by positivity)
  have w376869 : d ≤ d * L := le_mul_of_one_le_right (by linarith) (by linarith)
  have w004267 : d ^ 2 * L = d * (d * L) := by ring
  have w754179 : d * L ≤ d * (d * L) := le_mul_of_one_le_left (by linarith) (by linarith)
  have w206190 : L ≤ d * L := le_mul_of_one_le_left (by linarith) (by linarith)
  have h12 : D ≤ d * D := le_mul_of_one_le_left (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, by linarith, by linarith,
    by linarith⟩
  nlinarith

theorem w243543 : w272917 := by
  intro w790653 hCF hSE F _ _ K θ hθ
  obtain ⟨r₀, s₀, hr₀, hs₀, w580439⟩ := w790653 F
  have w469865 : 2 ≤ v436608 F := Nat.le_add_left 2 _
  have hd : (2 : ℝ) ≤ v436608 F := by exact_mod_cast w469865
  have hD := w116965 F
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hK : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg hK1
  set L : ℝ := w740804 F + Real.log ((K : ℝ) + 1) with hL
  have w831488 : 1 ≤ L := by linarith
  obtain ⟨w668707, w414222, w776493, w482809, w572908, w678164, w721503, w444927⟩ :=
    w378803 (d := (v436608 F : ℝ)) (D := w740804 F) (L := L) hd hD (by linarith)
  set A : ℝ := 300 * v436608 F * L with hA
  set g : ℕ := ⌈Real.exp A⌉₊ with hg
  have hgA : Real.exp A ≤ g := Nat.le_ceil _
  have w970037 : (g : ℝ) < Real.exp A + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have w619423 : Real.exp 1 * Real.exp (200 * v436608 F * w740804 F) * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ hgA
    rw [← Real.exp_log (by linarith : (0 : ℝ) < (K : ℝ) + 1), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hX1 : 1 ≤ Real.exp (200 * v436608 F * w740804 F) := Real.one_le_exp (by positivity)
  have w441559 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hXY : 1 ≤ Real.exp (200 * v436608 F * w740804 F) * ((K : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le hX1 hK1
  have he1 : Real.exp 1 ≤ g := by
    refine le_trans ?_ w619423
    rw [mul_assoc]
    exact le_mul_of_one_le_right (Real.exp_pos 1).le hXY
  have h2K : 2 * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ w619423
    have w057751 : 2 ≤ Real.exp 1 * Real.exp (200 * v436608 F * w740804 F) := by
      have := mul_le_mul w441559 hX1 zero_le_one (Real.exp_pos 1).le
      linarith
    exact mul_le_mul_of_nonneg_right w057751 (by linarith)
  have w333139 : 2 * (K : ℝ) < g := by linarith
  have hg1 : (1 : ℝ) ≤ g := by linarith
  have w285666 : 8 * v436608 F * finrank ℚ F * w640820 F ≤ (g : ℝ) := by
    refine (w468668 F).trans (le_trans ?_ hgA)
    apply Real.exp_le_exp.mpr
    linarith
  obtain ⟨t, c, ht, hframe, w696798⟩ := hCF F g w285666
  set ℓ : ℝ := Real.log (2 * (g : ℝ)) with hℓ
  have w780808 : Real.exp ℓ = 2 * g := Real.exp_log (by positivity)
  have w848464 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by positivity)]
    linarith
  have w482188 : ℓ ≤ A + 2 := by
    rw [hℓ, Real.log_le_iff_le_exp (by positivity), Real.exp_add]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hA2 : (2 : ℝ) ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
    have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos A).le
    linarith
  let v₀ : Fin r₀ → ℤ := fun i => w254931 K (s₀ i)
  let s' : Fin (r₀ + (v436608 F + 1) + 1) → 𝓞 F :=
    Fin.append (Fin.append (fun i => s₀ i + (v₀ i : 𝓞 F)) t)
      (fun _ : Fin 1 => θ + (w254931 K θ : 𝓞 F))
  let e₀ : Fin r₀ ↪ Fin (r₀ + (v436608 F + 1) + 1) :=
    ⟨fun i => Fin.castAdd 1 (Fin.castAdd (v436608 F + 1) i), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  let e₁ : Fin (v436608 F + 1) ↪ Fin (r₀ + (v436608 F + 1) + 1) :=
    ⟨fun j => Fin.castAdd 1 (Fin.natAdd r₀ j), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  have hs'₀ : ∀ i, s' (Fin.castAdd 1 (Fin.castAdd (v436608 F + 1) i)) = s₀ i + (v₀ i : 𝓞 F) :=
    fun i => by simp only [s', Fin.append_left]
  have w034153 : ∀ j, s' (Fin.castAdd 1 (Fin.natAdd r₀ j)) = t j := fun j => by
    simp only [s', Fin.append_left, Fin.append_right]
  have w632917 : s' (Fin.natAdd (r₀ + (v436608 F + 1)) 0) = θ + (w254931 K θ : 𝓞 F) := by
    simp [s', Fin.append_right]
  have w425588 : house ((θ : 𝓞 F) : F) ≤ Real.exp (200 * v436608 F * w740804 F) :=
    hθ.trans (Real.exp_le_exp.mpr (by linarith))
  have w080981 : ∀ x : 𝓞 F, house (x : F) ≤ Real.exp (200 * v436608 F * w740804 F) →
      2 * house (x : F) + K + 2 ≤ 2 * g := fun x hx => by
    have := w957732 hx hX1 hK1 w619423
    linarith
  have w115161 : ∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ := by
    intro i
    rw [w780808]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact (w192857 K (s₀ i)).trans (w080981 _ (hs₀ i))
      · rw [w034153 j]
        exact (ht j).1
    · rw [Subsingleton.elim j 0, w632917]
      exact (w192857 K θ).trans (w080981 _ w425588)
  set Λ₁ : ℝ := 10 ^ 5 * (v436608 F : ℝ) ^ 2 * L with w424689
  have hr' : ((r₀ + (v436608 F + 1) + 1 : ℕ) : ℝ) ≤ 9 * v436608 F := by
    have : r₀ + (v436608 F + 1) + 1 ≤ 9 * v436608 F := by omega
    exact_mod_cast this
  have w302672 : ℓ * ((r₀ + (v436608 F + 1) + 1 : ℕ) : ℝ) ≤ Λ₁ := by
    have h0 : (0 : ℝ) ≤ ((r₀ + (v436608 F + 1) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ℓ * ((r₀ + (v436608 F + 1) + 1 : ℕ) : ℝ) ≤ (A + 2) * (9 * v436608 F) := by
          gcongr
      _ ≤ Λ₁ := by rw [hA, w424689]; exact w572908
  have w426375 : w899539 s₀ Λ₁ := w726963 w580439 (by rw [w424689]; exact w678164)
  have w619238 : w899539 s' (10 * Λ₁ + 5) :=
    hSE F r₀ _ s₀ s' e₀ v₀ Λ₁ ℓ w426375 (fun i => hs'₀ i) w848464 w302672
      (fun i => by
        rw [w780808]
        have := w627266 K (s₀ i)
        have := w080981 _ (hs₀ i)
        have := house_nonneg ((s₀ i : 𝓞 F) : F)
        simp only [v₀]
        linarith)
      w115161
  have hΛ : 10 * Λ₁ + 5 ≤ 2 * 10 ^ 6 * (v436608 F : ℝ) ^ 2 * L := by rw [w424689]; exact w721503
  have hG : (0 : ℝ) < (2 * g) ^ v436608 F * g := by positivity
  refine ⟨r₀ + (v436608 F + 1) + 1, s', Fin.natAdd (r₀ + (v436608 F + 1)) 0,
    Fin.castAdd 1 (Fin.natAdd r₀ 0), w254931 K θ, ℓ, ?_, ?_, w632917, ?_, ?_⟩
  · omega
  · intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at h'
    omega
  · intro i u hu
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact w562019 K (s₀ i) u hu
      · rw [w034153 j]
        intro h
        obtain w : InfinitePlace F := Classical.arbitrary _
        have hw := (ht j).2 w
        have hu' : w ((t j : 𝓞 F) : F) = |(u : ℝ)| := by
          rw [h, ← InfinitePlace.norm_embedding_eq]
          simp
        have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
        rw [hu'] at hw
        linarith
    · rw [Subsingleton.elim j 0, w632917]
      exact w562019 K θ u hu
  · refine ⟨w726963 w619238 hΛ, w115161, ⟨by linarith, ?_, ?_⟩, ?_⟩
    · linarith
    · have hb := w094062 F
      have w055743 : 0 ≤ 1 + Real.log (finrank ℚ F) := by
        linarith [Real.log_natCast_nonneg (finrank ℚ F)]
      have hsq : (1 + Real.log (finrank ℚ F)) ^ 2 ≤ (v436608 F : ℝ) ^ 2 := by gcongr
      unfold w423536
      rw [Real.log_exp]
      linarith
    · refine ⟨fun i => w403033 e₁ (c i), (2 * g) ^ v436608 F * g, hG, ?_, fun i => ?_⟩
      · have : (fun i => v080867 s' (w403033 e₁ (c i))) = fun i => v080867 t (c i) :=
          funext fun i => by rw [w772934, show s' ∘ e₁ = t from funext w034153]
        rw [this]
        exact hframe
      · exact w139622 e₁ (by positivity) (w696798 i)

theorem w510090 : w272917 := w243543

end w439130.w906888
