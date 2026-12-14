module
public import P.M46938

@[expose] public section

noncomputable section
namespace w387988.w898504
open Finset Real NumberField IsDedekindDomain
open scoped Pointwise Classical

private lemma w148046 {Ω α : Type} (s : Finset Ω) (V : Ω → α) :
    (w403676.v656763 s).w536605 V = ∑ ω ∈ s, (Real.log #s - Real.log #{ω' ∈ s | V ω' = V ω}) / #s := by
  unfold w403676.w536605
  rw [Finset.sum_comp (fun x => (Real.log #s - Real.log #{ω' ∈ s | V ω' = x}) / #s) V]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
  have hpos : 0 < #{ω' ∈ s | V ω' = V ω} := Finset.card_pos.mpr ⟨ω, by simp [hω]⟩
  have hs : 0 < #s := Finset.card_pos.mpr ⟨ω, hω⟩
  have w300820 : (w403676.v656763 s).w987722 (fun ω' => V ω' = V ω) = #{ω' ∈ s | V ω' = V ω} / #s := by
    simp [w403676.w987722, w403676.v656763, div_eq_mul_inv]
  rw [w300820, nsmul_eq_mul, Real.negMulLog, Real.log_div (by positivity) (by positivity)]
  field_simp
  ring

private def w652132 {Ω β : Type} (s : Finset Ω) (Y : Ω → β) (ω : Ω) : ℕ := #{ω' ∈ s | Y ω' = Y ω}

private lemma w412792 {Ω α β : Type} (s : Finset Ω) (X : Ω → α) (Y : Ω → β) :
    (w403676.v656763 s).w974530 X Y = (∑ ω ∈ s, (Real.log (w652132 s Y ω) -
      Real.log (w652132 s (fun ω => (X ω, Y ω)) ω))) / #s := by
  rw [w403676.w974530, w148046, w148046, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [w652132]
  rw [div_sub_div_same, sub_sub_sub_cancel_left]
  convert rfl using 4
  congr 2
  ext
  simp only [Finset.mem_filter]

private lemma w656302 {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (w403676.v656763 s).w249543 := by
  have h : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  refine ⟨fun _ => by simp only [w403676.v656763]; positivity, ?_⟩
  simp only [w403676.v656763, Finset.sum_const, nsmul_eq_mul]
  field_simp

private lemma w384271 {Ω β : Type} (s : Finset Ω) (t : Finset β) (f : Ω → β)
    (hf : ∀ ω ∈ s, f ω ∈ t) {M : ℝ} (hM : 0 ≤ M) :
    (#{ω ∈ s | (w652132 s f ω : ℝ) ≤ M} : ℝ) ≤ #t * M := by
  set S := {ω ∈ s | (w652132 s f ω : ℝ) ≤ M} with w677583
  have hS : ∀ ω ∈ S, f ω ∈ t := fun ω hω => hf ω (Finset.mem_filter.mp hω).1
  rw [Finset.card_eq_sum_card_fiberwise hS, show (#t : ℝ) * M = ∑ _y ∈ t, M by simp]
  push_cast
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : ∃ ω ∈ S, f ω = y
  · obtain ⟨ω, hω, rfl⟩ := h
    have hsub : {ω' ∈ S | f ω' = f ω} ⊆ {ω' ∈ s | f ω' = f ω} :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (Finset.mem_filter.mp hω).2
  · push Not at h
    rw [Finset.filter_false_of_mem h]
    simpa using hM

private lemma w828236 {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K)))
    (B C : Finset K) (σ : v750023 K) (hC : (0 : K) ∉ C) :
    σ.w630835 P B C = (∑ ω ∈ σ.A' ×ˢ B ×ˢ C,
      (Real.log (w652132 (σ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1)) ω) +
        Real.log (w652132 (σ.A' ×ˢ B ×ˢ C)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) ω) -
        Real.log #C - Real.log #B)) / #(σ.A' ×ˢ B ×ˢ C) := by
  rw [v750023.w630835, v750023.v008408, w412792, w412792, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω hω => ?_
  obtain ⟨a₀, b₀, c₀⟩ := ω
  obtain ⟨ha, hb, hc⟩ : a₀ ∈ σ.A' ∧ b₀ ∈ B ∧ c₀ ∈ C := by simpa using hω
  have hc₀ : c₀ ≠ 0 := fun h => hC (h ▸ hc)
  have h1 : w652132 (σ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1, ω.1 + ω.2.1, v711957 P σ.n ω.1)) (a₀, b₀, c₀) = #C := by
    unfold w652132
    refine (congrArg Finset.card (?_ : _ = {a₀} ×ˢ {b₀} ×ˢ C)).trans (by simp)
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, -, hc'⟩, h₁, h₂, -⟩
      subst h₁
      exact ⟨rfl, add_left_cancel h₂, hc'⟩
    · rintro ⟨rfl, rfl, hc'⟩
      exact ⟨⟨ha, hb, hc'⟩, rfl, rfl, rfl⟩
  have h2 : w652132 (σ.A' ×ˢ B ×ˢ C)
      (fun ω => (ω.2.2, ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) (a₀, b₀, c₀) = #B := by
    unfold w652132
    refine (congrArg Finset.card (?_ : _ = {a₀} ×ˢ B ×ˢ {c₀})).trans (by simp)
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, hb', -⟩, h₁, h₂, -, -⟩
      subst h₁
      exact ⟨mul_right_cancel₀ hc₀ h₂, hb', rfl⟩
    · rintro ⟨rfl, hb', rfl⟩
      exact ⟨⟨ha, hb', hc⟩, rfl, rfl, rfl, rfl⟩
  rw [h1, h2]
  ring

private lemma w824855 {K : Type} [Field K] [NumberField K] (B C : Finset K) (σ : v750023 K)
    (ω : K × K × K) :
    w652132 (σ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) ω =
      #B * σ.w949345 C ω.1 ω.2.2 := by
  have hq : ∀ (s : Setoid K) (x y : K), Quotient.mk s x = Quotient.mk s y ↔ s.r y x :=
    fun s x y => ⟨fun h => Setoid.symm (Quotient.exact h), fun h => Quotient.sound (Setoid.symm h)⟩
  unfold w652132 v750023.w949345
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun p => (p.2.1, p.1, p.2.2)) (fun p => (p.2.1, p.1, p.2.2)) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨a, b, c⟩ h
    simp only [mem_coe, mem_filter, mem_product, Prod.mk.injEq, hq] at h ⊢
    exact ⟨h.1.2.1, ⟨⟨h.1.1, h.1.2.2⟩, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  · rintro ⟨b, a, c⟩ h
    simp only [mem_coe, mem_filter, mem_product, Prod.mk.injEq, hq] at h ⊢
    exact ⟨⟨h.2.1.1, h.1, h.2.1.2⟩, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private lemma w188085 {Ω β : Type} {s : Finset Ω} (Y : Ω → β) {ω : Ω} (h : ω ∈ s) :
    1 ≤ w652132 s Y ω :=
  Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨h, rfl⟩⟩

private lemma w432270 {Ω β γ : Type} {s t : Finset Ω} (hst : s ⊆ t) (Y : Ω → β) (Z : Ω → γ) (ω : Ω)
    (h : ∀ ω' ∈ s, Y ω' = Y ω → Z ω' = Z ω) : w652132 s Y ω ≤ w652132 t Z ω :=
  Finset.card_le_card fun ω' w399353 => by
    rw [Finset.mem_filter] at w399353 ⊢
    exact ⟨hst w399353.1, h ω' w399353.1 w399353.2⟩

private lemma w802909 {Ω β γ : Type} {s : Finset Ω} (Y : Ω → β) (Z : Ω → γ) (ω : Ω)
    (h : ∀ ω' ∈ s, Y ω' = Y ω ↔ Z ω' = Z ω) : w652132 s Y ω = w652132 s Z ω :=
  congrArg Finset.card (Finset.filter_congr h)

theorem v655071 : v028199 := by
  unfold v028199
  intro hE η κ R₀ K _ _ P A B C N n₀ w858191 L hη w387727 hκ w690720 hR₀ hA hB hC w671926 w819175 hAN hBN w226095 hR hm w952903 hsum w728137
    hres hL hdisj hcover w351366
  have w787410 : (A ×ˢ B ×ˢ C).Nonempty := hA.product (hB.product hC)
  have w461513 : (0 : ℝ) < #(A ×ˢ B ×ˢ C) := by exact_mod_cast w787410.card_pos
  have w356215 : (#(A ×ˢ B ×ˢ C) : ℝ) = #A * #B * #C := by simp [mul_assoc]
  have w921895 : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have w633376 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have w163632 : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hA.card_pos.trans_le hAN
  have w128625 : (0 : ℝ) < N := by linarith
  set m := Real.log N with w358442
  have hκη : 0 < κ * η := mul_pos hκ hη
  have w154262 : 60 ≤ κ * η * m := by rw [div_le_iff₀ hκη] at hm; linarith
  have hm0 : 0 < m := by have := div_pos (by norm_num : (0 : ℝ) < 60) hκη; linarith
  have w523214 : 0 < η * m := mul_pos hη hm0
  set T := Real.exp (η * m) / 10 with w954161
  have hT : 0 < T := by positivity
  have w154330 : Real.log T = η * m - Real.log 10 := by
    rw [w954161, Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
  have w249780 : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  have w756955 : Real.log (10 * R₀) = Real.log 10 + Real.log R₀ := Real.log_mul (by norm_num) w249780.ne'
  have w594416 : 0 ≤ Real.log R₀ := Real.log_nonneg (by exact_mod_cast hR₀)
  set δ := η * m - Real.log (10 * R₀) with w930953
  have hδ : 9 / 10 * (η * m) ≤ δ := by rw [w930953]; linarith
  have w522544 : 0 < δ := by linarith
  have w903400 : δ ≤ Real.log T := by rw [w154330, w930953, w756955]; linarith
  have w399598 : (N : ℝ) ^ (-η) = Real.exp (-(η * m)) := by
    rw [Real.rpow_def_of_pos w128625]; congr 1; ring
  have hmem : ∀ ω ∈ A ×ˢ B ×ˢ C, ω.1 ∈ A ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω h => by simpa using h
  have htop : ∀ x y : K, Quotient.mk (⊤ : Setoid K) x = Quotient.mk ⊤ y := fun _ _ => Quotient.sound trivial
  obtain ⟨w645129, w681631⟩ : ∃ f : K × K × K → ℕ,
      ∀ ω, f ω = w652132 (A ×ˢ B ×ˢ C) (fun ω => ω.1 + ω.2.1) ω := ⟨_, fun _ => rfl⟩
  obtain ⟨w725691, w623787⟩ : ∃ f : K × K × K → ℕ,
      ∀ ω, f ω = w652132 (A ×ˢ B ×ˢ C) (fun ω => ω.1 * ω.2.2) ω := ⟨_, fun _ => rfl⟩
  obtain ⟨w897197, w589721⟩ : ∃ f : K × K × K → ℕ,
      ∀ ω, f ω = w652132 (A ×ˢ B ×ˢ C) (fun ω => (Quotient.mk w858191 ω.2.2, ω.1 * ω.2.2)) ω := ⟨_, fun _ => rfl⟩
  obtain ⟨w204547, w351372⟩ : ∃ f : v750023 K → K × K × K → ℕ, ∀ τ ω,
      f τ ω = w652132 (τ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1 + ω.2.1, v711957 P τ.n ω.1)) ω := ⟨_, fun _ _ => rfl⟩
  obtain ⟨w157111, w223444⟩ : ∃ f : v750023 K → K × K × K → ℕ, ∀ τ ω,
      f τ ω = w652132 (τ.A' ×ˢ B ×ˢ C)
        (fun ω => (ω.1 * ω.2.2, Quotient.mk τ.lam ω.1, Quotient.mk τ.mu ω.2.2)) ω := ⟨_, fun _ _ => rfl⟩
  have w998640 : ∀ g : K × K × K → ℝ, ∑ ω ∈ A ×ˢ B ×ˢ C, g ω = ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, g ω := by
    intro g
    have hU : A ×ˢ B ×ˢ C = L.biUnion fun τ => τ.A' ×ˢ B ×ˢ C := by
      ext ⟨a, b, c⟩
      simp only [mem_product, mem_biUnion]
      rw [← hcover, mem_biUnion]
      constructor
      · rintro ⟨⟨τ, hτ, ha⟩, hb, hc⟩
        exact ⟨τ, hτ, ha, hb, hc⟩
      · rintro ⟨τ, hτ, ha, hb, hc⟩
        exact ⟨⟨τ, hτ, ha⟩, hb, hc⟩
    rw [hU, Finset.sum_biUnion]
    intro τ hτ τ' hτ' w713276
    exact Finset.disjoint_product.mpr (Or.inl (hdisj hτ hτ' w713276))
  have hsub : ∀ τ ∈ L, τ.A' ×ˢ B ×ˢ C ⊆ A ×ˢ B ×ˢ C :=
    fun τ hτ => Finset.product_subset_product_left (hL τ hτ).1.1
  have w243587 : ∀ τ ∈ L, ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 1 ≤ w204547 τ ω ∧ w204547 τ ω ≤ w645129 ω := by
    intro τ hτ ω hω
    rw [w351372, w681631]
    exact ⟨w188085 _ hω, w432270 (hsub τ hτ) _ _ ω fun ω' _ h => congrArg Prod.fst h⟩
  have w429878 : ∀ τ ∈ L, ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 1 ≤ w157111 τ ω ∧ w157111 τ ω ≤ w725691 ω := by
    intro τ hτ ω hω
    rw [w223444, w623787]
    exact ⟨w188085 _ hω, w432270 (hsub τ hτ) _ _ ω fun ω' _ h => congrArg Prod.fst h⟩
  have w986228 : ∀ τ ∈ L, τ.w993365 P → ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, w204547 τ ω ≤ #C := by
    intro τ hτ hd ω hω
    obtain ⟨a₀, b₀, c₀⟩ := ω
    obtain ⟨ha, hb, hc⟩ : a₀ ∈ τ.A' ∧ b₀ ∈ B ∧ c₀ ∈ C := by simpa using hω
    rw [w351372]
    unfold w652132
    refine (Finset.card_le_card (?_ : _ ⊆ {a₀} ×ˢ {b₀} ×ˢ C)).trans (by simp)
    rintro ⟨a, b, c⟩ h
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq] at h ⊢
    have w824370 : a = a₀ := hd a h.1.1 a₀ ha h.2.2
    subst w824370
    exact ⟨rfl, add_left_cancel h.2.1, h.1.2.2⟩
  have hrx : ∀ τ ∈ L, ∀ ω, w157111 τ ω = #B * τ.w949345 C ω.1 ω.2.2 := fun τ _ ω => by
    rw [w223444, w824855]
  have hstart : (v750023.v317341 A n₀ w858191).w630835 P B C = (∑ ω ∈ A ×ˢ B ×ˢ C, (Real.log (w645129 ω) +
      Real.log (w897197 ω) - Real.log #C - Real.log #B)) / #(A ×ˢ B ×ˢ C) := by
    rw [w828236 P B C _ w819175]
    simp only [v750023.v317341]
    congr 1
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [w681631, w589721, w802909 (fun ω => (ω.1 + ω.2.1, v711957 P n₀ ω.1)) (fun ω => ω.1 + ω.2.1) ω,
      w802909 (fun ω => (ω.1 * ω.2.2, Quotient.mk (⊤ : Setoid K) ω.1, Quotient.mk w858191 ω.2.2))
        (fun ω => (Quotient.mk w858191 ω.2.2, ω.1 * ω.2.2)) ω]
    · intro ω' _
      simp only [Prod.mk.injEq, htop ω'.1 ω.1, true_and]
      exact and_comm
    · intro ω' w399353
      simp only [Prod.mk.injEq, hres ω'.1 (hmem ω' w399353).1 ω.1 (hmem ω hω).1, and_true]
  have w158458 : ∑ τ ∈ L, (#τ.A' / #A : ℝ) * τ.w630835 P B C = (∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C,
      (Real.log (w204547 τ ω) + Real.log (w157111 τ ω) - Real.log #C - Real.log #B)) / #(A ×ˢ B ×ˢ C) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [w828236 P B C τ w819175]
    simp only [← w351372, ← w223444]
    have hA' : (0 : ℝ) < #τ.A' := by exact_mod_cast (hL τ hτ).1.2.1.card_pos
    simp only [card_product, Nat.cast_mul]
    field_simp
  rw [w412792] at w952903
  simp only [← w623787, ← w589721] at w952903
  have w849384 : (v750023.v317341 A n₀ w858191).w250974 P B C ≤ 6 * m := by
    have hP := w656302 w787410
    have hb : ∀ {α β : Type} (X : K × K × K → α) (Y : K × K × K → β) (t : Finset α) (M : ℝ),
        (∀ ω ∈ A ×ˢ B ×ˢ C, X ω ∈ t) → (#t : ℝ) ≤ M →
        (w403676.v656763 (A ×ˢ B ×ˢ C)).w974530 X Y ≤ Real.log M := by
      intro α β X Y t M hX hM
      obtain ⟨-, h1, h2, -⟩ := hE (w403676.v656763 (A ×ˢ B ×ˢ C)) X Y Y hP
      have hsub : (A ×ˢ B ×ˢ C).image X ⊆ t := by
        intro x hx
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
        exact hX ω hω
      have hpos : (0 : ℝ) < #((A ×ˢ B ×ˢ C).image X) := by exact_mod_cast (w787410.image X).card_pos
      refine h1.trans (h2.trans (Real.log_le_log hpos ?_))
      exact (by exact_mod_cast Finset.card_le_card hsub : (#((A ×ˢ B ×ˢ C).image X) : ℝ) ≤ #t).trans hM
    have w324147 : (#A : ℝ) ≤ N := by exact_mod_cast hAN
    have w357792 : (#B : ℝ) ≤ N := by exact_mod_cast hBN
    have w510368 : (#C : ℝ) ≤ N := by exact_mod_cast w226095
    have hAC : (#(A * C) : ℝ) ≤ N * N := by
      calc (#(A * C) : ℝ) ≤ #A * #C := by exact_mod_cast Finset.card_mul_le
        _ ≤ N * N := by gcongr
    have w401467 : Real.log (N * N) = 2 * m := by rw [Real.log_mul w128625.ne' w128625.ne']; ring
    unfold v750023.w250974 v750023.v008408
    simp only [v750023.v317341]
    have t1 := hb (fun ω => ω.1) (fun ω => v711957 P n₀ ω.1) A N (fun ω h => (hmem ω h).1) w324147
    have t2 := hb (fun ω => ω.2.1) (fun ω => v711957 P n₀ ω.2.1) B N (fun ω h => (hmem ω h).2.1) w357792
    have w823203 := hb (fun ω => ω.1) (fun ω => Quotient.mk (⊤ : Setoid K) ω.1) A N (fun ω h => (hmem ω h).1) w324147
    have w748634 := hb (fun ω => ω.2.2) (fun ω => Quotient.mk w858191 ω.2.2) C N (fun ω h => (hmem ω h).2.2) w510368
    have w874698 := hb (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk (Setoid.comap Prod.snd w858191) (ω.1, ω.2.2)) (A * C)
      (N * N) (fun ω h => Finset.mul_mem_mul (hmem ω h).1 (hmem ω h).2.2) hAC
    rw [w401467] at w874698
    linarith
  have w895568 : (#{ω ∈ A ×ˢ B ×ˢ C | (w645129 ω : ℝ) ≤ #C * T} : ℝ) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
    simp only [w681631]
    refine (w384271 _ (A + B) _
      (fun ω hω => Finset.add_mem_add (hmem ω hω).1 (hmem ω hω).2.1) (by positivity)).trans ?_
    rw [w356215]
    calc (#(A + B) : ℝ) * (#C * T) ≤ (#A * #B * (N : ℝ) ^ (-η)) * (#C * T) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = #A * #B * #C * (Real.exp (-(η * m)) * Real.exp (η * m)) / 10 := by rw [w399598, w954161]; ring
      _ = #A * #B * #C / 10 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have w017530 : (#{ω ∈ A ×ˢ B ×ˢ C | (w725691 ω : ℝ) ≤ #B * T} : ℝ) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
    simp only [w623787]
    refine (w384271 _ (A * C) _
      (fun ω hω => Finset.mul_mem_mul (hmem ω hω).1 (hmem ω hω).2.2) (by positivity)).trans ?_
    rw [w356215]
    calc (#(A * C) : ℝ) * (#B * T) ≤ (#A * #C * (N : ℝ) ^ (-η)) * (#B * T) :=
          mul_le_mul_of_nonneg_right w728137 (by positivity)
      _ = #A * #B * #C * (Real.exp (-(η * m)) * Real.exp (η * m)) / 10 := by rw [w399598, w954161]; ring
      _ = #A * #B * #C / 10 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have w228270 : ∀ {x y : ℕ}, 1 ≤ x → x ≤ y → Real.log x ≤ Real.log y := fun hx hxy =>
    Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hxy)
  have he : ∀ τ ∈ L, ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 0 ≤ Real.log (w645129 ω) - Real.log (w204547 τ ω) ∧
      0 ≤ Real.log (w725691 ω) - Real.log (w157111 τ ω) := fun τ hτ ω hω =>
    ⟨sub_nonneg.mpr (w228270 (w243587 τ hτ ω hω).1 (w243587 τ hτ ω hω).2),
      sub_nonneg.mpr (w228270 (w429878 τ hτ ω hω).1 (w429878 τ hτ ω hω).2)⟩
  have w681908 : ∀ τ ∈ L, (#(τ.A' ×ˢ B ×ˢ C) : ℝ) ≤ ∑ ω ∈ τ.A' ×ˢ B ×ˢ C,
      ((if (w645129 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) + 2 * (if (w725691 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
        2 / δ * ((Real.log (w645129 ω) - Real.log (w204547 τ ω)) +
          (Real.log (w725691 ω) - Real.log (w157111 τ ω)))) := by
    intro τ hτ
    have hg1 : ∀ ω, 0 ≤ (if (w645129 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) := fun ω => by split_ifs <;> norm_num
    have hg2 : ∀ ω, 0 ≤ (if (w725691 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) := fun ω => by split_ifs <;> norm_num
    rcases (hL τ hτ).2.2 with hd | hx
    · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun ω hω => ?_
      obtain ⟨he1, w441559⟩ := he τ hτ ω hω
      have hpos : 0 ≤ 2 / δ * ((Real.log (w645129 ω) - Real.log (w204547 τ ω)) +
          (Real.log (w725691 ω) - Real.log (w157111 τ ω))) := by positivity
      by_cases h1 : (w645129 ω : ℝ) ≤ #C * T
      · simp only [h1, ↓reduceIte]
        linarith [hg2 ω]
      · push Not at h1
        have w239942 : Real.log (#C * T) < Real.log (w645129 ω) := Real.log_lt_log (by positivity) h1
        rw [Real.log_mul w163632.ne' hT.ne'] at w239942
        have w667311 : Real.log (w204547 τ ω) ≤ Real.log #C := w228270 (w243587 τ hτ ω hω).1 (w986228 τ hτ hd ω hω)
        have w849748 : δ ≤ (Real.log (w645129 ω) - Real.log (w204547 τ ω)) +
            (Real.log (w725691 ω) - Real.log (w157111 τ ω)) := by linarith
        have h2 : 2 ≤ 2 / δ * ((Real.log (w645129 ω) - Real.log (w204547 τ ω)) +
            (Real.log (w725691 ω) - Real.log (w157111 τ ω))) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ w522544]
          linarith
        linarith [hg1 ω, hg2 ω]
    · have hx' : (#(τ.A' ×ˢ B ×ˢ C) : ℝ) ≤
          2 * #{ω ∈ τ.A' ×ˢ B ×ˢ C | τ.w949345 C ω.1 ω.2.2 < R₀} := by
        rw [card_product, card_product, ← mul_assoc]
        exact_mod_cast hx
      refine hx'.trans ?_
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
      have hnn : ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 0 ≤ 2 * ((if (w725691 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
          1 / δ * ((Real.log (w645129 ω) - Real.log (w204547 τ ω)) +
            (Real.log (w725691 ω) - Real.log (w157111 τ ω)))) := fun ω hω => by
        obtain ⟨he1, w441559⟩ := he τ hτ ω hω
        have := hg2 ω
        positivity
      calc ∑ ω ∈ τ.A' ×ˢ B ×ˢ C with τ.w949345 C ω.1 ω.2.2 < R₀, 2 * ((1 : ℕ) : ℝ)
          ≤ ∑ ω ∈ τ.A' ×ˢ B ×ˢ C with τ.w949345 C ω.1 ω.2.2 < R₀,
              2 * ((if (w725691 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
                1 / δ * ((Real.log (w645129 ω) - Real.log (w204547 τ ω)) +
                  (Real.log (w725691 ω) - Real.log (w157111 τ ω)))) := by
            refine Finset.sum_le_sum fun ω w399353 => ?_
            obtain ⟨hω, hlt⟩ := Finset.mem_filter.mp w399353
            obtain ⟨he1, w441559⟩ := he τ hτ ω hω
            have hpos : 0 ≤ 1 / δ * ((Real.log (w645129 ω) - Real.log (w204547 τ ω)) +
                (Real.log (w725691 ω) - Real.log (w157111 τ ω))) := by positivity
            by_cases h2 : (w725691 ω : ℝ) ≤ #B * T
            · simp only [h2, ↓reduceIte]
              push_cast
              linarith
            · push Not at h2
              have w239942 : Real.log (#B * T) < Real.log (w725691 ω) := Real.log_lt_log (by positivity) h2
              rw [Real.log_mul w633376.ne' hT.ne'] at w239942
              have hlt' : (w157111 τ ω : ℝ) < #B * R₀ := by
                rw [hrx τ hτ ω]
                push_cast
                exact mul_lt_mul_of_pos_left (by exact_mod_cast hlt) w633376
              have w667311 : Real.log (w157111 τ ω) < Real.log (#B * R₀) :=
                Real.log_lt_log (by exact_mod_cast (w429878 τ hτ ω hω).1) hlt'
              rw [Real.log_mul w633376.ne' w249780.ne'] at w667311
              have w849748 : δ ≤ (Real.log (w645129 ω) - Real.log (w204547 τ ω)) +
                  (Real.log (w725691 ω) - Real.log (w157111 τ ω)) := by
                rw [w930953, w756955]
                linarith
              have h3 : 1 ≤ 1 / δ * ((Real.log (w645129 ω) - Real.log (w204547 τ ω)) +
                  (Real.log (w725691 ω) - Real.log (w157111 τ ω))) := by
                rw [div_mul_eq_mul_div, le_div_iff₀ w522544]
                linarith
              push_cast
              linarith [hg2 ω]
        _ ≤ ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, 2 * ((if (w725691 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
                1 / δ * ((Real.log (w645129 ω) - Real.log (w204547 τ ω)) +
                  (Real.log (w725691 ω) - Real.log (w157111 τ ω)))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω hω _ => hnn ω hω
        _ ≤ _ := by
            refine Finset.sum_le_sum fun ω _ => ?_
            rw [mul_add, ← mul_assoc, mul_one_div]
            linarith [hg1 ω]
  have w785228 : (#(A ×ˢ B ×ˢ C) : ℝ) ≤ #(A ×ˢ B ×ˢ C) / 10 + 2 * (#(A ×ˢ B ×ˢ C) / 10) +
      2 / δ * ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (w645129 ω) - Real.log (w204547 τ ω)) +
        (Real.log (w725691 ω) - Real.log (w157111 τ ω))) := by
    have h1 : ∑ ω ∈ A ×ˢ B ×ˢ C, (if (w645129 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
      rw [Finset.sum_boole]
      exact w895568
    have h2 : ∑ ω ∈ A ×ˢ B ×ˢ C, (if (w725691 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
      rw [Finset.sum_boole]
      exact w017530
    rw [w998640] at h1 h2
    calc (#(A ×ˢ B ×ˢ C) : ℝ) = ∑ τ ∈ L, (#(τ.A' ×ˢ B ×ˢ C) : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, w998640]
          simp
      _ ≤ _ := Finset.sum_le_sum w681908
      _ = ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, (if (w645129 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) +
          2 * ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, (if (w725691 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
          2 / δ * ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (w645129 ω) - Real.log (w204547 τ ω)) +
            (Real.log (w725691 ω) - Real.log (w157111 τ ω))) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ _ := by gcongr
  have w478351 : ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (w645129 ω) - Real.log (w204547 τ ω)) +
        (Real.log (w725691 ω) - Real.log (w157111 τ ω))) =
      ∑ ω ∈ A ×ˢ B ×ˢ C, (Real.log (w645129 ω) + Real.log (w897197 ω) - Real.log #C - Real.log #B) -
      ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C,
        (Real.log (w204547 τ ω) + Real.log (w157111 τ ω) - Real.log #C - Real.log #B) +
      ∑ ω ∈ A ×ˢ B ×ˢ C, (Real.log (w725691 ω) - Real.log (w897197 ω)) := by
    rw [w998640 (fun ω => Real.log (w645129 ω) + Real.log (w897197 ω) - Real.log #C - Real.log #B),
      w998640 (fun ω => Real.log (w725691 ω) - Real.log (w897197 ω)), ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [hstart, w158458] at w351366
  set S := ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (w645129 ω) - Real.log (w204547 τ ω)) +
    (Real.log (w725691 ω) - Real.log (w157111 τ ω))) with w677583
  have w533634 : η / 70 * (v750023.v317341 A n₀ w858191).w250974 P B C ≤ η / 70 * (6 * m) :=
    mul_le_mul_of_nonneg_left w849384 (by positivity)
  have w952788 : S / #(A ×ˢ B ×ˢ C) ≤ η * m / 10 + 4 * Real.log 2 / κ := by
    rw [w478351, add_div, sub_div]
    linarith
  have hS : S ≤ #(A ×ˢ B ×ˢ C) * (η * m / 10 + 4 * Real.log 2 / κ) := by
    rw [div_le_iff₀ w461513] at w952788
    linarith
  have h1 : 7 / 10 * #(A ×ˢ B ×ˢ C) ≤ 2 / δ * (#(A ×ˢ B ×ˢ C) * (η * m / 10 + 4 * Real.log 2 / κ)) :=
    (by linarith : 7 / 10 * (#(A ×ˢ B ×ˢ C) : ℝ) ≤ 2 / δ * S).trans
      (mul_le_mul_of_nonneg_left hS (by positivity))
  have h3 : 7 / 10 * δ ≤ 2 * (η * m / 10 + 4 * Real.log 2 / κ) := by
    have w860464 : (#(A ×ˢ B ×ˢ C) : ℝ) * (7 / 10) ≤
        #(A ×ˢ B ×ˢ C) * (2 * (η * m / 10 + 4 * Real.log 2 / κ) / δ) := by
      calc _ = 7 / 10 * (#(A ×ˢ B ×ˢ C) : ℝ) := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    have := le_of_mul_le_mul_left w860464 w461513
    rwa [le_div_iff₀ w522544] at this
  have h5 := mul_le_mul_of_nonneg_right h3 hκ.le
  have w911673 : 2 * (η * m / 10 + 4 * Real.log 2 / κ) * κ = η * m * κ / 5 + 8 * Real.log 2 := by
    field_simp
    ring
  have h7 : 9 / 10 * (η * m) * κ ≤ δ * κ := mul_le_mul_of_nonneg_right hδ hκ.le
  have w376869 : κ * η * m = η * m * κ := by ring
  have w203211 : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
  linarith

end w387988.w898504
