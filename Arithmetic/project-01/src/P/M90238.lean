module
public import P.M65005
public import P.M92286

@[expose] public section

noncomputable section
open w439130.w611278.v274497 w439130.w611278.Dual w439130.w611278.w561494 w439130.w611278.w681870 NumberField IntermediateField
  Polynomial
open scoped NNReal ENNReal
namespace w439130.w611278.v274497
open v782823

def w193774 : Prop := w060863 fun K _ _ L _ _ ι _ _ _ δ n g _ φ x s t => ∀ (m₀ r : ℕ) (θ θ' : Fin r → w687479),
  m₀ ≠ 0 → w083526 K L m₀ θ θ' → ∀ c ∈ w170831 K (𝓞 K) (v489398 K φ x),
    s.v ((m₀ * n ^ (Fintype.card ι * δ + 6)) ^ g * c) * t ≤ 1

theorem w883022 : w997902 → w941874 → w603376 → w116516 → w046099 →
    w783048 → w189488 → w376048 → w083560 → w575404 → v732650 → w193774 := by
  intro hK w282145 w188932 w649277 w634891 hSI w403742 w538962 w181890 w887421 w137398 _ K _ A L _ W ι _ _ G δ n 𝒞 g φ x F _ _
    ψ s hψ hx hφ m₀ _ _ _ hm₀ hd c hc
  obtain ⟨u₀, l, Φ, w214820⟩ := 𝒞.equations
  have hn : n ≠ 0 := 𝒞.ne
  obtain ⟨L', _, J', _, θ, θ', w734074, hroots, hdiag⟩ := hd.v852754 hn fun i => (w214820 i).1
  obtain ⟨⟨w, T, hT⟩, w383254⟩ := w282145 s (Fin G × J')
  obtain ⟨w873187, hwc, hint, w996302⟩ := w383254 w T hT
  have w143865 : (n : w687479) ≠ 0 := Nat.cast_ne_zero.2 hn
  set u : Fin G → ℂ := fun i => (u₀ i : ℂ) + (n : ℂ) ^ 2 * ∑ j, θ j • T (i, j) with hu
  have w166589 : AlgebraicIndependent w687479 fun i : Fin G =>
      ∑ j, algebraMap w687479 ℂ (θ j) * T (i, j) := by
    have h := hdiag.v457027 (fun _ : Unit => 1) w873187 (fun _ _ _ => rfl) fun r r' _ => rfl
    exact h.comp (fun i : Fin G => ((), i)) (fun i i' hii => by simpa using hii)
  have w011652 : AlgebraicIndependent w687479 u := by
    have h := w805293 w166589 (fun i => (u₀ i : w687479)) (pow_ne_zero 2 w143865)
    convert h using 1
    funext i
    simp [u, Algebra.smul_def]
  obtain ⟨b, χ, w055743, hbu, hχ⟩ := (w887421 K A L W ι G δ n 𝒞).2 u w011652
  set y : ι → ℂ := fun i => MvPolynomial.aeval u (l i) * v455516 𝒞.p 𝒞.f b i with hy
  have w432456 : ∀ i, (Φ i).eval₂ (MvPolynomial.aeval u).toRingHom (y i) = 0 := by
    intro i
    have h := (w214820 i).2 b w055743
    rw [hbu] at h
    exact h
  have w266118 := fun i => w181890 L L' G δ n u₀ (l i) (Φ i) J' θ s w T u (y i) (w214820 i).1 hn w734074
    (hroots i)
    (fun j => (hdiag.w012600 j).2.1) hT (fun i => rfl) (w432456 i)
  have w761500 : s.v (n : w687479) ≠ 0 := (Valuation.ne_zero_iff _).2 w143865
  have hlu : ∀ i, MvPolynomial.aeval u (l i) ≠ 0 := by
    intro i h
    have h1 := (w266118 i).1
    rw [h, map_zero] at h1
    exact w761500 (le_antisymm h1 zero_le)
  have w502249 : ∀ i, s.v n * w (v455516 𝒞.p 𝒞.f b i) ≤ 1 := by
    intro i
    calc s.v n * w (v455516 𝒞.p 𝒞.f b i)
          ≤ w (MvPolynomial.aeval u (l i)) * w (v455516 𝒞.p 𝒞.f b i) := by
          gcongr; exact (w266118 i).1
      _ = w (y i) := (map_mul w _ _).symm
      _ ≤ 1 := (w266118 i).2.1
  set m : ℕ := m₀ * n ^ (Fintype.card ι * δ) with hm
  have hm0 : (m : w687479) ≠ 0 :=
    Nat.cast_ne_zero.2 (mul_ne_zero hm₀ (pow_ne_zero _ hn))
  have w720066 : s.v (m : w687479) ≠ 0 := (Valuation.ne_zero_iff _).2 hm0
  set β : ℝ≥0 := (s.v (m : w687479) * s.v (n : w687479) ^ 2)⁻¹ with hβ
  choose E hE using fun k : Fin G => w635454 w188932 w873187
    (fun a : Fin G × J' => if a.1 = k then algebraMap w687479 ℂ (θ' a.2 / (n : w687479) ^ 2) else 0)
  have w904687 : ∀ k i, E k (u i) = if k = i then 1 else 0 := by
    intro k i
    have h1 : u i = algebraMap w687479 ℂ (u₀ i : w687479) + ((n : w687479) ^ 2) • ∑ j, θ j • T (i, j) := by
      simp [u, Algebra.smul_def]
    rw [h1, map_add, Derivation.map_algebraMap, zero_add, Derivation.map_smul, map_sum]
    simp only [Derivation.map_smul, hE]
    by_cases hki : k = i
    · subst hki
      simp only [ite_true, Algebra.smul_def, ← map_mul, ← map_sum]
      rw [← map_one (algebraMap w687479 ℂ)]
      congr 1
      rw [← hdiag.one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    · simp [Ne.symm hki, hki]
  have w409569 : ∀ k a, w (E k (T a)) ≤ β := by
    intro k a
    rw [hE]
    split_ifs
    · rw [hwc, map_div₀, map_pow, hβ, div_eq_mul_inv, mul_inv]
      gcongr
      have h1 : s.v ((m : w687479) * θ' a.2) ≤ 1 := hint _ (hdiag.w012600 a.2).2.2
      rw [map_mul] at h1
      exact (NNReal.le_inv_iff_mul_le w720066).2 (by rwa [mul_comm])
    · simp
  set E₀ : Subfield ℂ := Subfield.closure (Set.range (v929462 K) ∪ Set.range T) with w636585
  have w756927 : ∀ a, T a ∈ E₀ := fun a => Subfield.subset_closure (Or.inr ⟨a, rfl⟩)
  have w075212 : ∀ c, v929462 K c ∈ E₀ := fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
  have w370221 : Countable E₀ := by
    have := w827542 K
    exact w384150 ((Set.countable_range _).union (Set.countable_range _))
  have w070823 : ∀ i, u i ∈ adjoin w687479 (Set.range T) := fun i =>
    add_mem (_root_.intCast_mem _ _) (mul_mem (pow_mem (_root_.natCast_mem _ _) _)
      (sum_mem fun j _ =>
        IntermediateField.smul_mem _ (subset_adjoin _ _ (Set.mem_range_self (i, j)))))
  have w745425 : ∀ i, w779523 u (y i) := fun i => w006667 (w214820 i).1.monic (w432456 i)
  obtain ⟨Z, w921384, w799734⟩ := w352749 L'
  obtain ⟨N, M, I, w530810, w212592, hIN, w802460, hMI, w375233⟩ := w649277 w E₀ (Finset.univ.image y ∪ Z) w370221 (by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact w668279 w756927 (w734661 w070823 (w745425 i))
    · obtain ⟨q, rfl⟩ := w921384 z hz
      exact w668279 w756927 (w854992 (IntermediateField.algebraMap_mem _ q)))
  have hIM : ∀ σ ∈ I, ∀ z ∈ M, σ z = z := fun σ hσ z hz => (hMI z).1 hz σ hσ
  have w153368 : ∀ σ ∈ I, ∀ a, σ (T a) = T a := fun σ hσ a => hIM σ hσ _ (w802460 (w756927 a))
  have hIK : ∀ σ ∈ I, ∀ c, σ (v929462 K c) = v929462 K c := fun σ hσ c => hIM σ hσ _ (w802460 (w075212 c))
  have w593586 : ∀ σ ∈ I, ∀ i,
      σ (u i) = (u₀ i : ℂ) + (n : ℂ) ^ 2 * ∑ j, σ (algebraMap w687479 ℂ (θ j)) * T (i, j) := by
    intro σ hσ i
    simp [u, map_add, map_mul, map_sum, Algebra.smul_def, w153368 σ hσ]
  have w062961 : ∀ ρ : ℂ ≃+* ℂ, w847327 ρ L' → w847327 ρ L := fun ρ h c => h ⟨c, w734074 c.2⟩
  have w766336 : ∀ ρ ∈ I, w847327 ρ L' → ∀ i, ρ (u i) = u i := by
    intro ρ hρ w586594 i
    rw [w593586 ρ hρ i]
    simp only [u, Algebra.smul_def]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show algebraMap w687479 ℂ (θ j) = v929462 L' ⟨θ j, (hdiag.w012600 j).1⟩ from rfl, w586594]
  have hPL := hK.w158682 K ℂ A (v929462 K)
  have w219009 : χ.comp (algebraMap K A.v777681) = v929462 K := (hPL.2.1 _ _ hχ).1
  have w994012 : ∀ ρ ∈ I, w847327 ρ L' → (ρ : ℂ →+* ℂ).comp χ = χ := by
    intro ρ hρ w586594
    have w932241 : ∀ i, ρ (y i) = y i := fun i => (w266118 i).2.2 N ρ
      (w212592 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      (w799734 N fun z hz => w212592 _ (Finset.mem_union_right _ hz)) w586594 (w766336 ρ hρ w586594) (hIN ρ hρ)
    have w227885 : ∀ i, ρ (v455516 𝒞.p 𝒞.f b i) = v455516 𝒞.p 𝒞.f b i := by
      intro i
      have h1 : v455516 𝒞.p 𝒞.f b i = y i / MvPolynomial.aeval u (l i) := by
        rw [eq_div_iff (hlu i)]
        simp only [y]
        ring
      rw [h1, map_div₀, w932241 i, w758951 (w062961 ρ w586594) (w766336 ρ hρ w586594) (w214820 i).1.w012600.1]
    have hsend : w581457 𝒞.p ρ b b := by
      refine ⟨ρ (𝒞.p b (𝒞.f none)) / 𝒞.p b (𝒞.f none), funext fun i => ?_⟩
      have h2 : 𝒞.p b i = v455516 𝒞.p 𝒞.f b i * 𝒞.p b (𝒞.f none) := by
        simp [v455516, div_mul_cancel₀ _ w055743]
      rw [Pi.smul_apply, smul_eq_mul, h2, map_mul, w227885 i]
      field_simp
    obtain ⟨h, hh⟩ := 𝒞.w039551 ρ (w062961 ρ w586594) b b hsend
    have h3 := (hPL.2.2.2 ℂ (ρ : ℂ →+* ℂ) (v929462 K) h).2 _ _ hχ
    rw [hh] at h3
    exact (hPL.2.1 _ _ hχ).2 _ h3
  have w194872 : ∀ i, w779523 u (v455516 𝒞.p 𝒞.f b i) := by
    intro i
    have hl : w779523 u (MvPolynomial.aeval u (l i)) := w854992
      (IntermediateField.algebra_adjoin_le_adjoin w687479 _ (by
        rw [← MvPolynomial.aeval_range]; exact ⟨l i, rfl⟩))
    have h1 : v455516 𝒞.p 𝒞.f b i = y i / MvPolynomial.aeval u (l i) := by
      rw [eq_div_iff (hlu i)]
      simp only [y]
      ring
    rw [h1]
    refine w421417 (S := {y i, MvPolynomial.aeval u (l i)}) ?_ _
      (div_mem (Subfield.subset_closure (by simp)) (Subfield.subset_closure (by simp)))
    rintro z (rfl | rfl)
    exacts [w745425 i, hl]
  have w394962 : ∀ z, w779523 u (χ z) := by
    have hBc : Countable (Subfield.closure (Set.range (v929462 L) ∪
        Set.range fun a : ι × ι => 𝒞.p b a.1 / 𝒞.p b a.2)) := by
      have := w827542 L
      exact w384150 ((Set.countable_range _).union (Set.countable_range _))
    have w039761 := (w887421 K A L W ι G δ n 𝒞).1 _ hBc (fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩))
      |>.1 b χ hχ (fun i j => Subfield.subset_closure (Or.inr ⟨(i, j), rfl⟩))
    intro z
    refine w421417 ?_ _ (w039761 z)
    rintro z (⟨c, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact w854992 (IntermediateField.algebraMap_mem _ _)
    · have h1 : 𝒞.p b i / 𝒞.p b j = v455516 𝒞.p 𝒞.f b i / v455516 𝒞.p 𝒞.f b j := by
        simp only [v455516]
        rw [div_div_div_cancel_right₀ w055743]
      simp only
      rw [h1]
      refine w421417 (S := {v455516 𝒞.p 𝒞.f b i, v455516 𝒞.p 𝒞.f b j}) ?_ _
        (div_mem (Subfield.subset_closure (by simp)) (Subfield.subset_closure (by simp)))
      rintro z (rfl | rfl)
      exacts [w194872 i, w194872 j]
  obtain ⟨R, _, τ, hτ1, w517240, w634432, w626923⟩ := w517735 I L'
  set t : Option R → Fin G → ℂ := fun r i => ∑ j, τ r (algebraMap w687479 ℂ (θ j)) * T (i, j) with ht
  have w932184 : AlgebraicIndependent w687479 (Function.uncurry t) :=
    hdiag.v457027 τ w873187 (fun r r' => hIK _ (mul_mem (inv_mem (w517240 r')) (w517240 r))) w634432
  set w386454 : Option R → A.v777681 →+* ℂ := fun r => (τ r : ℂ →+* ℂ).comp χ with w712017
  have w395039 : ∀ r, (w386454 r).comp (algebraMap K A.v777681) = v929462 K := by
    intro r
    rw [w712017, RingHom.comp_assoc, w219009]
    ext c
    exact hIK _ (w517240 r) c
  choose P hP using fun r => (hPL.1 (w386454 r) (w395039 r)).exists
  have w981017 : ∀ r z, w779523 (t r) (w386454 r z) := by
    intro r z
    refine w734661 (fun i => ?_) (w074614 (τ r) (w394962 z))
    rw [w593586 _ (w517240 r) i]
    exact add_mem (_root_.intCast_mem _ _) (mul_mem (pow_mem (_root_.natCast_mem _ _) _)
      (subset_adjoin _ _ (Set.mem_range_self i)))
  obtain ⟨ζ, hζ, w107972⟩ := w538962 K A g φ x R (Fin G) t P w386454 hx hφ w932184 (fun r => ⟨hP r, w981017 r⟩)
  have w970441 : ∀ σ ∈ I, ∀ z, σ (ζ z) = ζ z := by
    intro σ hσ z
    obtain ⟨π, hπ⟩ := w626923 σ hσ
    have w807033 : (σ : ℂ →+* ℂ).comp (v929462 K) = v929462 K := RingHom.ext (hIK σ hσ)
    have w365465 : ∀ r, A.w565484 (σ : ℂ →+* ℂ) w807033 (P r) = P (π r) := by
      intro r
      have w826302 : (τ (π r))⁻¹ * (σ * τ r) ∈ I := mul_mem (inv_mem (w517240 _)) (mul_mem hσ (w517240 r))
      have w106902 := w994012 _ w826302 (hπ r)
      have h1 := (hPL.2.2.2 ℂ (σ : ℂ →+* ℂ) (v929462 K) w807033).2 _ _ (hP r)
      have h2 : (σ : ℂ →+* ℂ).comp (w386454 r) = w386454 (π r) := by
        ext y
        have h4 := congrArg (fun f => τ (π r) (f y)) w106902
        change σ (τ r (χ y)) = τ (π r) (χ y)
        rw [← h4]
        change σ (τ r (χ y)) = τ (π r) ((τ (π r)).symm (σ (τ r (χ y))))
        rw [RingEquiv.apply_symm_apply]
      rw [h2] at h1
      exact (hPL.1 _ (w395039 (π r))).unique h1 (hP (π r))
    have hsum : A.w565484 (σ : ℂ →+* ℂ) w807033 (∑ r, P r) = ∑ r, P r := by
      rw [map_sum]
      simp_rw [w365465]
      exact Equiv.sum_comp π P
    have h3 := (hPL.2.2.2 ℂ (σ : ℂ →+* ℂ) (v929462 K) w807033).2 _ _ hζ
    rw [hsum] at h3
    exact congrArg (fun f => f z) ((hPL.2.1 _ _ hζ).2 _ h3)
  have w553300 : ∀ k (r : R) i, E k (t (some r) i) = 0 := by
    intro k r i
    have w581550 : ¬ w847327 (τ (some r)) L' := by
      intro h
      have h' := w634432 (some r) none (by rw [hτ1, inv_one, one_mul]; exact h)
      exact Option.some_ne_none r h'
    have w220495 : ∀ j, E k (τ (some r) (algebraMap w687479 ℂ (θ j)) * T (i, j)) =
        τ (some r) (algebraMap w687479 ℂ (θ j)) * E k (T (i, j)) := by
      intro j
      obtain ⟨q, hq⟩ := v485978 (τ (some r)) (θ j)
      rw [hq, ← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def]
    simp only [t, map_sum, w220495, hE]
    by_cases hik : i = k
    · subst hik
      simp only [ite_true]
      calc ∑ j, τ (some r) (algebraMap w687479 ℂ (θ j)) * algebraMap w687479 ℂ (θ' j / (n : w687479) ^ 2)
          = (∑ j, τ (some r) (algebraMap w687479 ℂ (θ j)) * algebraMap w687479 ℂ (θ' j)) *
              algebraMap w687479 ℂ ((n : w687479) ^ 2)⁻¹ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [div_eq_mul_inv, map_mul, mul_assoc]
        _ = 0 := by rw [hdiag.zero _ (hIK _ (w517240 _)) w581550, zero_mul]
    · simp [hik]
  have w875972 : ∀ z, ζ z ∈ M := fun z => (hMI _).2 fun σ hσ => w970441 σ hσ z
  have w375782 : ζ.comp (algebraMap K A.v777681) = v929462 K := (hPL.2.1 _ _ hζ).1
  obtain ⟨O, hO, w430579⟩ :=
    hSI K (Fin G × J') s w T E₀ M hT rfl w802460 w375233 A.v777681 g x ζ hx w375782 w875972
  have hreg := hc O hO (fun r => O.algebraMap_mem r)
  have w586251 := fun k => w634891 K (Fin G × J') s w T E₀ M hT rfl w802460 w375233 (E k) β (w409569 k)
  have w366450 : w386454 none = χ := by
    rw [w712017]
    simp only [hτ1]
    rfl
  have hbound : ∀ I' : Fin g → Fin G, s.v (c : w687479) * w (v080867 φ x χ (E ∘ I')) ≤ β ^ g := by
    intro I'
    have w225853 : ∀ k (c' : K), (E ∘ I') k (ζ (algebraMap K A.v777681 c')) = 0 := by
      intro k c'
      rw [← RingHom.comp_apply, w375782]
      exact Derivation.map_algebraMap _ _
    have h1 :=
      ((w403742 K A.v777681 g (algebraMap K A.v777681 c * φ) x ζ (E ∘ I') w β).1 w225853).2
      (O : Set A.v777681) (fun z hz => ⟨w430579 z hz, fun k => w586251 (I' k) _ (w875972 z) (w430579 z hz)⟩)
      (by simpa only [v489398, mul_smul] using hreg)
    have h2 : v080867 (algebraMap K A.v777681 c * φ) x ζ (E ∘ I') =
        v929462 K c * v080867 φ x ζ (E ∘ I') := by
      simp only [v080867, map_mul, mul_assoc]
      rw [← RingHom.comp_apply ζ, w375782]
    rw [h2, map_mul, show w (v929462 K c) = s.v (c : w687479) from hwc _] at h1
    rcases w107972 (E ∘ I') (fun k r i => w553300 _ r i) with h | h <;> rw [w366450] at h
    · rwa [h] at h1
    · rwa [h, Valuation.map_neg] at h1
  have w674493 := w137398 K A L W ι G δ n 𝒞 g φ x F ψ s hψ hx hφ w b χ E w055743 (by rw [hbu]; exact w011652) hχ
    hwc
    (fun z hz => w996302 z (w734661 w070823 (by rw [hbu] at hz; exact hz))) w502249
    (fun i j => by rw [hbu]; exact w904687 i j)
  set V : ℝ≥0 := Finset.univ.sup fun I' : Fin g → Fin G => w (v080867 φ x χ (E ∘ I')) with hV
  have w093242 : s.v (c : w687479) * V ≤ β ^ g := by
    by_cases hc0 : s.v (c : w687479) = 0
    · simp [hc0]
    · rw [mul_comm, ← le_div_iff₀ (pos_iff_ne_zero.2 hc0)]
      exact Finset.sup_le fun I' _ =>
        (le_div_iff₀ (pos_iff_ne_zero.2 hc0)).2 (by rw [mul_comm]; exact hbound I')
  have key : s.v (m : w687479) ^ g * s.v (n : w687479) ^ (2 * g) * (s.v (c : w687479) * V) ≤ 1 := by
    calc _ ≤ s.v (m : w687479) ^ g * s.v (n : w687479) ^ (2 * g) * β ^ g := by gcongr
      _ = 1 := by
        rw [hβ, inv_pow, pow_mul, ← mul_pow,
          mul_inv_cancel₀ (pow_ne_zero _ (mul_ne_zero w720066 (pow_ne_zero _    w761500)))]
  have hsplit :
      s.v (((m₀ : w687479) * (n : w687479) ^ (Fintype.card ι * δ + 6)) ^ g * (c : w687479)) =
        (s.v (m : w687479) ^ g * s.v (n : w687479) ^ (2 * g) * s.v (c : w687479)) *
          s.v (n : w687479) ^ (4 * g) := by
    simp only [hm, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
    ring
  rw [hsplit, ENNReal.coe_mul, mul_assoc, ENNReal.coe_pow]
  calc _ ≤ ((s.v (m : w687479) ^ g * s.v (n : w687479) ^ (2 * g) * s.v (c : w687479) : ℝ≥0) : ℝ≥0∞) * V := by
        gcongr
    _ ≤ 1 := by
        rw [← ENNReal.coe_mul, ENNReal.coe_le_one_iff]
        calc _ = s.v (m : w687479) ^ g * s.v (n : w687479) ^ (2 * g) * (s.v (c : w687479) * V) := by ring
          _ ≤ 1 := key

open Module in
theorem v748001.w200652 (k : w997902) [Algebra w687479 ℂ] {K L : w186652} [NumberField K] [NumberField L]
    {A : w864268 K} {W ι : Type} [AddCommGroup W] [Fintype ι] {G δ n : ℕ} (𝒞 : v748001 A L W ι G δ n)
    (h0 : A.dim ≠ 0) {m} (hm : m.v703907) {H : ℝ} (hH : w002538 m H) :
    w716735 K A m (H + A.dim * (finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L -
      Real.log |(discr K : ℝ)| / finrank ℚ K) + (Fintype.card ι * δ + 6 : ℕ) * Real.log n)) := by
  have S := w652370
  have extend : w136300 := S.w758264 k
  have w290733 : w941874 := S.w534150 k extend
  have basis : w497107 := S.w629597 k w290733
  have fields : w575404 := S.w693749 k S.w378300
  have hD : w193774 := w883022 k w290733 S.w072832 (S.w087148 S.w378300 (S.inertia S.decomposition))
    (S.w332850 k w290733) (S.w078450 k w290733 basis (S.w446730 k w290733 basis)) S.w225687
    (S.w939391 k S.w072832 S.exchange) (S.w747221 w290733) fields
    (S.tangent k S.w072832 S.exchange S.w225687 fields S.w461171 (S.w937253 k extend) S.w813048)
  have hx := ((k.w566188 K A.v777681 A.dim).1 m).1
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
  obtain ⟨m₀, r, θ, θ', hm₀, hd, e⟩ := w683868 𝒞.le
  obtain ⟨F, _, _, ψ, w005232, hcov, w592256⟩ := S.invariant k S.w072832 S.w225687 (S.w991886 k) K A m hm h0
  have h := S.w445411 k K A.v777681 F (algebraMap K w687479) ψ w005232 A.dim m
    ((m₀ * n ^ (Fintype.card ι * δ + 6)) ^ A.dim) H _ (pow_ne_zero _ (mul_ne_zero hm₀ (pow_ne_zero _ 𝒞.ne))) hcov
    (fun c hc s => by
      simpa [Function.comp_def] using hD K A L W ι G δ n 𝒞 A.dim (m.coeff : A.v777681) _ F ψ s w005232 hx w592256 m₀ r θ θ'
        hm₀ hd c hc) hH le_rfl
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Real.log_pow, Real.log_mul (Nat.cast_ne_zero.2 hm₀)
    (pow_ne_zero _ (Nat.cast_ne_zero.2 𝒞.ne)), Real.log_pow, e] at h
  exact ⟨h, fun 𝒩 hN => by rwa [k.w562150 K (𝓞 K) ⊥ A 𝒩 (Or.inl hN) A.dim (w458626.w944922 k.w625828 hx)]⟩

end w439130.w611278.v274497
