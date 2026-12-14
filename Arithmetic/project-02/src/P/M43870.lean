import P.M98742
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588
open scoped NNReal Classical

namespace v992012

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}

theorem w158288 (b : Valuation Ω ℝ≥0) (T : Finset Ω) : ∃ l : Ω, l ≠ 0 ∧ ∀ a ∈ T, b (l * a) ≤ 1 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a T _ ih =>
    obtain ⟨l, hl, h⟩ := ih
    by_cases ha : b (l * a) ≤ 1
    · refine ⟨l, hl, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ha
      · exact h x hx
    · have w713276 : l * a ≠ 0 := fun e => ha (by simp [e])
      have hgt : 1 < b (l * a) := lt_of_not_ge ha
      refine ⟨l * (l * a)⁻¹, mul_ne_zero hl (inv_ne_zero w713276), fun x hx => ?_⟩
      rw [show l * (l * a)⁻¹ * x = (l * x) / (l * a) by ring, map_div₀, div_le_one₀ (zero_lt_one.trans hgt)]
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact le_rfl
      · exact (h x hx).trans hgt.le

theorem w941986 (b : Valuation Ω ℝ≥0) {ι W : Type} [AddCommGroup W] [Module Ω W] (s : Finset ι)
    (S : Set W) (f : ι → Ω) (v : ι → W) (hf : ∀ e ∈ s, b (f e) ≤ 1) (hs : ∀ e ∈ s, v e ∈ S) :
    ∑ e ∈ s, f e • v e ∈ Submodule.span b.integer S :=
  Submodule.sum_mem _ fun e he =>
    Submodule.smul_mem _ (⟨f e, (Valuation.mem_integer_iff _ _).2 (hf e he)⟩ : b.integer)
      (Submodule.subset_span (hs e he))

theorem w017175 (V : ValuationSubring F) {x y : V.ValueGroup} (h : x ^ 3 = y ^ 3) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (pow_lt_pow_left₀ hxy zero_le (by norm_num)).ne
  · exact hxy
  · exact absurd h (pow_lt_pow_left₀ hxy zero_le (by norm_num)).ne'

theorem w158778 {E : Ext Ω F ρ r} {n : ℕ} (b : Valuation Ω ℝ≥0) {d : Finset (w702225 Ω F ρ)}
    (hd : w668408 E n d) (j : Fin ρ) : ∃ l : Ω, l ≠ 0 ∧ l • (Pi.single j 1 : Fin ρ → Ω) ∈ v142819 b d := by
  have hmem : (Pi.single j 1 : Fin ρ → Ω) ∈ Submodule.span Ω (w410163 d : Set (Fin ρ → Ω)) := by
    rw [hd.base.2]; exact Submodule.mem_top
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hmem
  obtain ⟨l, hl, hT⟩ := w158288 b (d.biUnion fun i => (w410163 d).image fun e => i.c * f e)
  refine ⟨l, hl, fun i hi => ?_⟩
  have : i.c • l • (Pi.single j 1 : Fin ρ → Ω) = ∑ e ∈ w410163 d, (l * (i.c * f e)) • e := by
    rw [← hf, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [smul_smul, smul_smul]; ring_nf
  rw [this]
  exact w941986 b _ _ _ (fun e => e) (fun e he => hT _ (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image_of_mem _ he⟩))
    fun e he => he

theorem w445452 {E : Ext Ω F ρ r} {n : ℕ} {b₀ : Valuation Ω ℝ≥0} {d d' : Finset (w702225 Ω F ρ)}
    (hd : w042895 L t E n b₀ d) (hd' : w668408 E n d') {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V)
    {i : w702225 Ω F ρ} (hi : i ∈ d') : i.g ∈ w502884 (w648733 d) V := by
  have hs := hd.adm.sec V hV
  have hs' := hd'.sec V hV
  have w905690 : w592866 d' V = w592866 d V := w017175 V (hs'.1.trans hs.1.symm)
  have hsg : v458770 d' V = v458770 d V := w017175 V (hs'.2.1.trans hs.2.1.symm)
  obtain ⟨u, x, σ, hu, -, -, hvu, -, ⟨p, -, -, w, w477261⟩, -⟩ := hd.w253013 V fun a _ => hV a
  have hbasis : ∀ j, ((Pi.single j u : Fin ρ → F), (0 : F)) ∈ w502884 (w648733 d) V := by
    intro j
    obtain ⟨l, hl, hball⟩ := w158778 b₀ hd.adm j
    have h1 : u • up F (l • (Pi.single j 1 : Fin ρ → Ω)) ∈ w502884 (w648733 d) V := by
      unfold w502884
      rw [w477261]
      exact Submodule.subset_span (Set.mem_union_left _ ⟨_, hball, rfl⟩)
    have h2 := w738408 (hV l⁻¹) h1
    convert h2 using 1
    ext k
    · simp only [up, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = j
      · subst hk
        have hl' : algebraMap Ω F l ≠ 0 := (map_ne_zero _).2 hl
        simp only [Pi.single_eq_same, mul_one]
        rw [map_inv₀, mul_comm u, ← mul_assoc, inv_mul_cancel₀ hl', one_mul]
      · simp [hk]
    · simp [up]
  obtain ⟨i₁, hi₁, he₁⟩ := Finset.exists_mem_eq_sup d
    (let ⟨i', hi', _⟩ := hd.adm.base.1; ⟨i', hi'⟩) fun i => V.valuation i.g.2
  have hle : V.valuation i.g.2 ≤ V.valuation i₁.g.2 := by
    rw [← he₁]
    have h : V.valuation i.g.2 ≤ v458770 d' V := Finset.le_sup (f := fun i : w702225 Ω F ρ => V.valuation i.g.2) hi
    exact h.trans_eq hsg
  set q := i.g.2 / i₁.g.2 with w603913
  have hq : q ∈ V := by
    by_cases h0 : i₁.g.2 = 0
    · simp [w603913, h0]
    · exact (v759039 V h0).1 hle
  have w423175 : q * i₁.g.2 = i.g.2 := by
    by_cases h0 : i₁.g.2 = 0
    · have : i.g.2 = 0 := by simpa [h0] using hle
      simp [w603913, h0, this]
    · exact div_mul_cancel₀ _ h0
  have hδ : ∀ k, (i.g.1 k - q * i₁.g.1 k) / u ∈ V := by
    intro k
    rw [← v759039 V hu, hvu]
    have e : i.g.1 k - q * i₁.g.1 k =
        (i.g.1 k - i.g.2 * E.v674267 V k) - q * (i₁.g.1 k - i₁.g.2 * E.v674267 V k) := by
      rw [← w423175]; ring
    rw [e]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · exact w905690 ▸ hs'.2.2 i hi k
    · rw [map_mul]
      exact mul_le_of_le_one_left' (V.valuation_le_one ⟨q, hq⟩) |>.trans (hs.2.2 i₁ hi₁ k)
  have heq : i.g = q • i₁.g + ∑ k, ((i.g.1 k - q * i₁.g.1 k) / u) • ((Pi.single k u : Fin ρ → F), (0 : F)) := by
    ext m
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
        smul_eq_mul, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [div_mul_cancel₀ _ hu]; ring
    · rw [Prod.snd_add, Prod.snd_sum]
      simp [w423175]
  rw [heq]
  refine add_mem (w738408 hq (Submodule.subset_span ?_)) (Submodule.sum_mem _ fun k _ => w738408 (hδ k) (hbasis k))
  exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi₁)

theorem w780579 {E : Ext Ω F ρ r} {n : ℕ} {d d' : Finset (w702225 Ω F ρ)} (hd : w668408 E n d) (hd' : w668408 E n d')
    {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {i : w702225 Ω F ρ} (hi : i ∈ d') :
    V.valuation i.s ≤ (d.image w702225.s).sup V.valuation := by
  have w905690 : w592866 d' V = w592866 d V := w017175 V ((hd'.sec V hV).1.trans (hd.sec V hV).1.symm)
  rw [Finset.sup_image]
  have h : V.valuation i.s ≤ w592866 d' V := Finset.le_sup (f := fun i : w702225 Ω F ρ => V.valuation i.s) hi
  exact h.trans_eq w905690

theorem w046310 {d : Finset (w702225 Ω F ρ)} {V : ValuationSubring F} (c : Ω) {y : w467740 F ρ}
    (h : y ∈ w502884 (w648733 d) V) : c • y ∈ w502884 (w648733 (d.image (w702225.w942729 c))) V := by
  unfold w502884 at h ⊢
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i.w942729 c, Finset.mem_image_of_mem _ hi, rfl⟩))
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have e : c • (a • x) = a • (c • x) := by
      change c • ((a : F) • x) = (a : F) • (c • x)
      rw [← algebraMap_smul F c, ← algebraMap_smul F c, smul_smul, smul_smul, mul_comm]
    rw [e]
    exact Submodule.smul_mem _ a hx

end v992012

open v992012 in
theorem w756273 : w959243 := by
  intro _ w265582 _ L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ b₀ n d d' hd hd'
  have hG : ∀ i ∈ d', ∃ A : Finset Ω, ∀ (V : ValuationSubring F) (c : F), c ∈ V →
      (∀ a ∈ A, c * algebraMap Ω F a ∈ V) → c • i.g ∈ w502884 (w648733 d) V := fun i hi =>
    w265582.w946033 Ω F (w467740 F ρ) (w648733 d) i.g fun V hV => w445452 hd hd' hV hi
  have hS : ∀ i ∈ d', ∃ A : Finset Ω, ∀ (V : ValuationSubring F) (c : F), c ∈ V →
      (∀ a ∈ A, c * algebraMap Ω F a ∈ V) → c • i.s ∈ w502884 (d.image w702225.s) V := fun i hi =>
    w265582.w946033 Ω F F (d.image w702225.s) i.s fun V hV => (w672283 V _ _).2 (w780579 hd.adm hd' hV hi)
  have hE : ∀ i ∈ d', ∃ f : (Fin ρ → Ω) → Ω, ∑ e ∈ w410163 d, f e • e = i.e := fun i _ => by
    have hm : i.e ∈ Submodule.span Ω (w410163 d : Set (Fin ρ → Ω)) := by
      rw [hd.adm.base.2]; exact Submodule.mem_top
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hm
    exact ⟨f, hf⟩
  choose! w810138 w467323 using hG
  choose! w468798 w001722 using hS
  choose! w864189 hfE using hE
  obtain ⟨i₀, hi₀, hc₀⟩ := hd.adm.base.1
  refine ⟨d'.biUnion fun i => w810138 i ∪ w468798 i ∪ (w410163 d).image (w864189 i) ∪ {i.c / i₀.c}, ?_⟩
  intro b c c' hc w626819 hA i hi
  have hA' : ∀ a, a ∈ w810138 i ∪ w468798 i ∪ (w410163 d).image (w864189 i) ∪ {i.c / i₀.c} → b.1 (c' * a) ≤ b.1 c :=
    fun a ha => hA a (Finset.mem_biUnion.2 ⟨i, hi, ha⟩)
  have hbc : 0 < b.1 c := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)
  have w740289 : ∀ a, b.1 (c' * a) ≤ b.1 c → b.1 (c' / c * a) ≤ 1 := fun a h => by
    rw [show c' / c * a = c' * a / c by ring, map_div₀, div_le_one₀ hbc]; exact h
  have hb : b.1 (c' / c) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hbc]; exact w626819
  have hcc : c * (c' / c) = c' := by field_simp
  refine ⟨fun V hV => ⟨?_, ?_⟩, ?_, ?_⟩
  · have hmul : ∀ a ∈ w810138 i, algebraMap Ω F (c' / c) * algebraMap Ω F a ∈ V := fun a ha => by
      rw [← map_mul]; exact hV _ (w740289 a (hA' a (by simp [ha])))
    have h := w467323 i hi V _ (hV _ hb) hmul
    rw [algebraMap_smul] at h
    have h2 := w046310 c h
    rwa [smul_smul, hcc] at h2
  · have hmul : ∀ a ∈ w468798 i, algebraMap Ω F (c' / c) * algebraMap Ω F a ∈ V := fun a ha => by
      rw [← map_mul]; exact hV _ (w740289 a (hA' a (by simp [ha])))
    have h := (w672283 V _ _).1 (w001722 i hi V _ (hV _ hb) hmul)
    rw [Finset.sup_image] at h
    obtain ⟨i₂, hi₂, e₂⟩ := Finset.exists_mem_eq_sup d ⟨i₀, hi₀⟩ (V.valuation ∘ w702225.s)
    rw [e₂] at h
    calc V.valuation (i.w942729 c').s
        = V.valuation (algebraMap Ω F c) * V.valuation (algebraMap Ω F (c' / c) • i.s) := by
          rw [← map_mul, smul_eq_mul, ← mul_assoc, ← map_mul, hcc]; simp only [w702225.w942729, Algebra.smul_def]
      _ ≤ V.valuation (algebraMap Ω F c) * V.valuation i₂.s := by gcongr; exact h
      _ = V.valuation (i₂.w942729 c).s := by rw [← map_mul]; simp only [w702225.w942729, Algebra.smul_def]
      _ ≤ w592866 (d.image (w702225.w942729 c)) V :=
          Finset.le_sup (f := fun i : w702225 Ω F ρ => V.valuation i.s) (Finset.mem_image_of_mem _ hi₂)
  · change c' • i.e ∈ _
    rw [← hfE i hi, Finset.smul_sum]
    have e : ∀ x ∈ w410163 d, c' • w864189 i x • x = (c' / c * w864189 i x) • (c • x) := fun x _ => by
      rw [smul_smul, smul_smul]; congr 1; field_simp
    rw [Finset.sum_congr rfl e]
    refine w941986 b.1 _ _ _ (fun x => c • x) (fun x hx => ?_) (fun x hx => ?_)
    · rw [mul_comm (c' / c), show w864189 i x * (c' / c) = c' / c * w864189 i x by ring]
      exact w740289 _ (hA' _ (by simp [Finset.mem_image_of_mem _ hx]))
    · obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i'.w942729 c, Finset.mem_image_of_mem _ hi', rfl⟩)
  · have h1 : b.1 (c' * (i.c / i₀.c)) ≤ b.1 c := hA' _ (by simp)
    calc b.1 (i.w942729 c').c = b.1 (c' * (i.c / i₀.c)) * b.1 i₀.c := by
          rw [← map_mul]; congr 1; simp only [w702225.w942729]; field_simp
      _ ≤ b.1 c * b.1 i₀.c := by gcongr
      _ = b.1 (i₀.w942729 c).c := (map_mul _ _ _).symm
      _ ≤ _ := Finset.le_sup (f := fun i : w702225 Ω F ρ => b.1 i.c) (Finset.mem_image_of_mem _ hi₀)

end w439130.w893729.v024315
