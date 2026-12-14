import P.M02339
import P.M03505
import P.M18744
import P.M86175
import P.M06154
import P.M58392

noncomputable section
namespace w439130.w285463
open w705092 w705092.Field w705092.w113691 Module NumberField IsDedekindDomain Polynomial
open scoped LaurentSeries

variable {F : Type} [Field F] [NumberField F] (T : w798481) (U : w578518) {g n r : ℕ} {ε a b B : ℝ}

abbrev w473136 (S : Finset (FinitePlace F)) : Finset (HeightOneSpectrum (𝓞 F)) :=
  S.map FinitePlace.equivHeightOneSpectrum.toEmbedding

theorem w212057 (S : Finset (HeightOneSpectrum (𝓞 F))) : ∃ S', w473136 S' = S :=
  FinitePlace.equivHeightOneSpectrum.finsetCongr.surjective S

theorem w684574 (S : Finset (FinitePlace F)) : bound (w473136 S) (1 + ε) (1 + ε) B =
    (1 + ε) * (w563039 (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B := by
  rw [bound, ← w701820, mul_add (1 + ε)]

include T

theorem w663533 {p : ValuationSubring F → Prop} {q : FinitePlace F → Prop} (S : Finset (FinitePlace F))
    (h : ∀ (w : FinitePlace F) O, (∀ c, c ∈ O ↔ w c ≤ 1) → (p O ↔ q w)) :
    (∀ l ∉ w473136 S, p (l.valuation F).valuationSubring) ↔ ∀ w ∉ S, q w := by
  refine (FinitePlace.equivHeightOneSpectrum.forall_congr fun w => imp_congr ?_ ?_).symm
  · exact not_congr (Finset.mem_map' FinitePlace.equivHeightOneSpectrum.toEmbedding).symm
  exact (h w _ fun c => by simpa using T.w109672 F w.maximalIdeal c).symm

include U

theorem v003542 {C : w285463 F} {x : C.v294081} {j : C.field →ₐ[F] F⸨X⸩} (hx : w877088 x j) (pos : 0 < C.w236986)
    {S : Finset (FinitePlace F)} (good : C.w392824 (w473136 S)) :
    w742906 C.w236986 (w801563 j) ∧ ∀ w ∉ S, w060234 C.w236986 (w801563 j) w.1 :=
  ⟨(U.w307904 F ⟨C, x, ∅, by simp, by simp⟩ j hx).1,
    (w663533 T S fun w O hO => (U.w971740 F C x w O hO).2 j pos hx).1 good⟩

theorem w305171 (pos : 0 < g) (h : w803467 g r ε B) : w212658 g r ε B := by
  rintro F _ _ C x j S hr rfl hx good
  obtain ⟨S, rfl⟩ := w212057 S
  exact w684574 S ▸ h F hr _ S (v003542 T U hx pos good).1 (v003542 T U hx pos good).2

theorem w193641 (pos : 0 < g) (h : w308967 g r a b B) : w685212 g r a b B := by
  rintro F E _ _ _ _ _ C x j S hr rfl hx good m hm
  obtain ⟨S, rfl⟩ := w212057 S
  exact w701820 S ▸ h F E hr _ S (v003542 T U hx pos good).1 (v003542 T U hx pos good).2 m hm

omit U in
theorem v688826 {C : w285463 F} {x : C.v294081} {j : C.field →ₐ[F] F⸨X⸩} (hx : w877088 x j) (c : w801563 j) :
    ∃ f, j f = c.1 := by
  obtain ⟨V, -, hV⟩ := (T.w372552 F C).2.2 x
  obtain ⟨f, -, hf⟩ := (hV j hx).le c.2
  exact ⟨f, hf⟩

theorem v714870 {P : Pair F} {j : P.C.field →ₐ[F] F⸨X⸩} (hx : w877088 P.x j) {I : Ideal (w801563 j)}
    (hI : P.v450328 j I) : I ≠ ⊥ ∧ I.IsRadical ∧ finrank F (w801563 j ⧸ I) = P.v838020 := by
  obtain ⟨-, I', hI', h⟩ := U.w307904 F P j hx
  obtain rfl : I = I' := Ideal.ext fun c => (v688826 T hx c).elim fun f hf => (hI f c hf).trans (hI' f c hf).symm
  exact h

theorem w288241 (pos : 0 < g) (h : w905256 g n r ε B) : w199020 g n r ε B := by
  rintro F _ _ P j I S hr rfl rfl hx hI good
  obtain ⟨S, rfl⟩ := w212057 S
  obtain ⟨ne, w570589, deg⟩ := v714870 T U hx hI
  exact w684574 S ▸ h F hr _ I S (U.w307904 F P j hx).1 ne w570589 deg
    ((w663533 T S fun w O hO => (U.w052117 F P w O hO).1 j I pos hx hI).1 good)

omit T U [NumberField F] in
open CategoryTheory in
theorem w205634 {C : w285463 F} {y : C.X} {f : C.field} {c : F} (h : w593040 y (f - algebraMap F _ c)) :
    w593040 y f ↔ c = 0 := by
  refine ⟨fun ⟨s, hs, e⟩ => by_contra fun ne => ?_, fun e => by simpa [e] using h⟩
  obtain ⟨t, ht, e'⟩ := h
  let κ : F →+* C.X.presheaf.stalk y :=
    ((AlgebraicGeometry.Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ y trivial).hom
  have key : algebraMap _ C.field (κ c) = algebraMap F _ c := C.X.presheaf.germ_stalkSpecializes_apply _ _ _
  have : κ c = s - t := IsFractionRing.injective _ C.field (by rw [key, map_sub, e, e', sub_sub_cancel])
  exact sub_mem hs ht (this ▸ (Ne.isUnit ne).map κ)

theorem w482895 (pos : 0 < g) (h : w602307 g n r ε B) : w036227 g n r ε B := by
  rintro F E _ _ _ _ _ P j y χ S hr rfl hx inj hΔ val good
  obtain ⟨S, rfl⟩ := w212057 S
  obtain ⟨w482450, I, hI, -⟩ := U.w307904 F P j hx
  obtain ⟨e, he⟩ := U.values F P.C P.x j hx
  have ne (i) : y i ≠ P.x := fun e => P.off (e ▸ hΔ.ge ⟨i, rfl⟩)
  have inj' : Function.Injective χ := fun i i' hi => inj (congrArg Subtype.val
    (e.injective (((he ⟨_, ne i⟩ _).1 (val i)).symm.trans (hi.trans ((he ⟨_, ne i'⟩ _).1 (val i'))))))
  have mem (c) : c ∈ I ↔ ∀ i, χ i c = 0 := by
    obtain ⟨f, hf⟩ := v688826 T hx c
    simp only [hI f c hf, ← Finset.mem_coe, hΔ, Set.forall_mem_range, w205634 (val _ f c hf)]
  exact w684574 S ▸ h F E hr _ χ S w482450 inj' ((w663533 T S fun w O hO =>
    ((U.w052117 F P w O hO).1 j I pos hx hI).trans (U.w921824 F _ n _ χ I w inj' mem)).1 good)

theorem w602500 (w727006 : v746865.w920195) (h0 : 0 ≤ ε) (h : w447128 n r ε B) :
    w341530 n r (1 + ε) (1 + ε) B := by
  intro F E _ _ _ _ _ P u f α S hr hu hf good
  obtain ⟨S, rfl⟩ := w212057 S
  have sep := (((U.w430693 F).1 P).2 u f hu).1.map (f := algebraMap F E)
  have sub := (w663533 T S fun w O hO => (U.w052117 F P w O hO).2 u f hu).1 good
  have le := (w727006.1 F {w | ¬ w966096 f w} S).2 S.finite_toSet fun w hw => by_contra fun hS => hw (sub w hS)
  refine (h F E hr f α (separable_prod_X_sub_C_iff.1 (hf ▸ sep)) hf).trans (w684574 S ▸ ?_)
  gcongr

theorem w659473 (h : w341530 n r a b B) {E : Type} [Field E] [NumberField E] [Algebra F E]
    (hr : finrank ℚ F ≤ r) {f : F[X]} {α : Fin n → E} (inj : Function.Injective α)
    (hf : f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i))) (fin : {w | ¬ w966096 f w}.Finite) :
    w266979 α / finrank F E ≤ a * w563039 {w | ¬ w966096 f w} + b * Real.log |(NumberField.discr F : ℝ)| + B := by
  obtain ⟨P, u, hu⟩ := (U.w430693 F).2 f
    (monic_of_injective (algebraMap F E).injective (hf ▸ monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _))
    ((separable_map (algebraMap F E)).1 (hf ▸ separable_prod_X_sub_C_iff.2 inj))
  have := h F E P u f α _ hr hu hf
    ((w663533 T fin.toFinset fun w O hO => (U.w052117 F P w O hO).2 u f hu).2 fun w hw => by simpa using hw)
  rwa [bound, ← w701820, Set.Finite.coe_toFinset] at this

omit T U in
theorem v885381 {c h s B₀ B₁ : ℝ} (hc : c < 1) (s0 : 0 ≤ s) (hs : s ≤ h + B₀) (le : h ≤ c * s + B₁) :
    h < (|B₀| + |B₁|) / (1 - max c 0) + 1 := by
  have p : 0 < 1 - max c 0 := sub_pos.2 (max_lt hc one_pos)
  refine (le_div_iff₀ p).2 ?_ |>.trans_lt (lt_add_one _)
  nlinarith [le_max_left c 0, le_max_right c 0, le_abs_self B₀, le_abs_self B₁, abs_nonneg B₀,
    mul_le_mul_of_nonneg_right (le_max_left c 0) s0, mul_le_mul_of_nonneg_left hs (le_max_right c 0)]

theorem w018220 (w727006 : v746865.w920195) (h₁ : w705092.w608852) (h₂ : w297339) : w814531 := by
  refine fun n three c hc c' B => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨B₀, H⟩ := h₁ n three
    obtain ⟨E, _, _, f, α, inj, hf, fin, w641148, le⟩ := H _
    have := w659473 T U h (by simp) inj hf fin
    exact w641148.not_gt (v885381 (B₁ := B) hc (w727006.1 ℚ _ ∅).1 le (by simpa using this))
  · obtain ⟨B₀, H⟩ := h₂ n three
    obtain ⟨F, E, _, _, _, _, _, f, α, hr, inj, hf, fin, w641148, small, le⟩ := H _
    have := w659473 T U h hr inj hf fin
    have one : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    refine w641148.not_gt (v885381 (B₁ := |c'| * B₀ + B) hc (Real.log_nonneg one) le ?_)
    nlinarith [(w727006.1 F {w | ¬ w966096 f w} ∅).1, le_abs_self c', abs_nonneg c']

theorem w324781 (back : w084354.w998960) (w560302 : w474855) (h : w705092.w710469) : w014805 := by
  refine fun F _ _ => ⟨fun g pos => ?_, fun P pos => ?_⟩
  · obtain ⟨A, -, I, w482450, -, -, ⟨ne, w570589, deg⟩, -⟩ := h F g pos
    obtain ⟨C, x, j, rfl, hx, rfl, -⟩ := T.v037707 back pos w482450
    obtain ⟨Δ, h₁, h₂, hI⟩ := U.w139050 F C x j I hx ne w570589
    exact ⟨⟨C, x, Δ, h₁, h₂⟩, rfl, (v714870 T U (P := ⟨C, x, Δ, h₁, h₂⟩) hx hI).2.2.symm.trans deg⟩
  · obtain ⟨j, hx⟩ := (T.w372552 F P.C).1 P.x
    obtain ⟨w482450, I, hI, ne, w570589, -⟩ := U.w307904 F P j hx
    exact ⟨_, (w663533 T ((w560302 F _ _ pos w482450).2 I ne w570589).toFinset fun w O hO =>
      (U.w052117 F P w O hO).1 j I pos hx hI).2 fun w hw => by simpa using hw⟩

end w439130.w285463
