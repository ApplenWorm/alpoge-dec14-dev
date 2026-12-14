module
public import P.M85616

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w308576

open MvPolynomial v160468 Matrix w439130.v587466 w141474

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : w558219 R K g}
  {k : Type} [Field k] {ρ : F.v760493 k}

theorem w511945 [CharZero K] [Fintype (w203432 ρ)] (h₁ : w226594)
    (h₂ : w530900) (h₃ : w510136) (h₄ : w177074) (h₅ : w071592)
    (h₆ : w110070) (hg : 0 < g)
    (G : w970956 ρ (∏ a : w203432 ρ, a.w680985) (FractionRing ρ.Red))
    (h0 : ∏ a : w203432 ρ, a.w680985 ≠ 0) : ∃ Γ : G.v452872.w335355.v700250,
      (letI := G.algebra; w518590 (𝒟 := G.w335355) Γ) ∧
      (∀ f i, algebraMap R (v108557 K _) (F.frame f i) ∈ Γ.w187836 1) ∧
        ∀ t, Nonempty (G.v452872.w924271 Γ t) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, F.scale (algebraMap R K (∏ a : w203432 ρ, a.w680985)) =
      2 ^ e * algebraMap R K (∏ a : w203432 ρ, a.w680985) := by
    refine Finset.prod_induction _ (fun r => ∃ e : ℕ,
      F.scale (algebraMap R K r) = 2 ^ e * algebraMap R K r) ?_ ⟨0, by simp⟩ fun a _ => ?_
    · rintro a b ⟨d, hd⟩ ⟨e, he⟩
      exact ⟨d + e, by rw [map_mul, map_mul, hd, he]; ring⟩
    · obtain ⟨d, hd⟩ := F.w034165 a.1.1
      refine ⟨d + (F.w463037 + g * F.w719261), ?_⟩
      rw [w203432.w680985, map_mul, map_mul, hd, (h₆ R K g F _ G.patch).1]
      ring
  let := G.algebra
  have := (h₁ R K F.injective _ h0).1
  obtain ⟨Γ, hΓ⟩ := h₅ R K g F _ _ G.patch G.w335355 _ e he G.standard
  exact ⟨Γ, hΓ, fun f i => (hΓ.1 1 _).2 (by rw [zpow_one]; exact F.w674581 f i),
    w043953 h₁ h₂ h₃ h₄ hg G h0 Γ hΓ⟩

theorem w480383 (h₁ : w226594) (h₂ : w220353) (h₃ : w143745)
    (h₄ : w486388) (h₅ : w161079) (h₆ : w530900)
    (h₇ : w510136) (h₈ : w177074) (h₉ : w168683) (h₁₀ : w655131)
    (h₁₁ : w346895) (h₁₂ : w719242) (h₁₃ : w071592) (w046448 : w110070)
    (c₁ : w520367) (c₂ : w486465) (c₃ : w701662) :
    w960669.w308576 := by
  intro R K E Θ _ _ _ _ _ _ g hg F ι Λ k _ ρ ⟨i₀⟩ w799002
  classical
  obtain ⟨E₀, w636585⟩ := w379107 h₉ ρ.red i₀ (ρ.w738438 i₀)
  let H : R := ∏ a : w203432 ρ, a.w680985
  have hH : ρ.red H ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => a.w142981
  have w152520 : H ≠ 0 := fun h => hH (by rw [h, map_zero])
  have hunit : ∀ w : ρ.Red, w ≠ 0 → IsUnit (algebraMap ρ.Red (FractionRing ρ.Red) w) :=
    fun w hw => IsUnit.mk0 _ (by simpa using hw)
  have hdvd : ∀ a : w203432 ρ, a.w680985 ∣ H :=
    fun a => Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  obtain ⟨G⟩ := h₂ R K g F k ρ i₀ E₀ H (FractionRing ρ.Red) (AlgHom.id _ _) Function.injective_id
    (hdvd ⟨(i₀, E₀), w636585⟩) (hunit _ hH)
  obtain ⟨Loc, _, _, _, _, _⟩ : ∃ (Loc : w203432 ρ → Type) (_ : ∀ a, CommRing (Loc a))
      (_ : ∀ a, Algebra ρ.Red (Loc a)) (_ : ∀ a, Algebra k (Loc a))
      (_ : ∀ a, IsScalarTower k ρ.Red (Loc a)),
      ∀ a, IsLocalization.Away (ρ.red a.w680985) (Loc a) :=
    ⟨fun a => Localization.Away (ρ.red a.w680985), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩
  let j : ∀ a : w203432 ρ, Loc a →ₐ[ρ.Red] FractionRing ρ.Red :=
    fun a => ⟨IsLocalization.Away.lift (ρ.red a.w680985) (hunit _ a.w142981),
      IsLocalization.Away.lift_eq _ _⟩
  have hj : ∀ a, Function.Injective (j a) := fun a =>
    (IsLocalization.lift_injective_iff _).2 fun x y => by
      rw [(IsFractionRing.injective ρ.Red (FractionRing ρ.Red)).eq_iff,
        (IsLocalization.injective (Loc a)
          (powers_le_nonZeroDivisors_of_noZeroDivisors a.w142981)).eq_iff]
  have hP := fun a : w203432 ρ => h₂ R K g F k ρ a.1.1 a.1.2 a.w680985 _ (j a) (hj a) dvd_rfl
    (IsLocalization.Away.algebraMap_isUnit (ρ.red a.w680985))
  have P := fun a => (hP a).some
  choose res hres using fun a => w283156 h₁ h₃ h₄ h₅ hg (P a) G (j a) (hj a) w152520
    (hdvd a)
  obtain ⟨Γ, w702503, hΓ, hs⟩ := w511945 h₁ h₆ h₇ h₈ h₁₃ w046448 hg G w152520
  have w299957 : ∃ o, F.den o ∣ H := ⟨i₀, (dvd_mul_right _ _).trans (hdvd ⟨(i₀, E₀), w636585⟩)⟩
  have w200063 : ∀ a : w203432 ρ, ∃ o, F.den o ∣ a.w680985 := fun a => ⟨a.1.1, dvd_mul_right _ _⟩
  have w114572 : ∀ a : w203432 ρ, a.w680985 ≠ 0 := fun a h => a.w142981 (by rw [h, map_zero])
  obtain ⟨cG, w344235⟩ := c₁ R K E Θ g F ι Λ k ρ H _ G hg w152520 w299957 w799002
  choose w593578 w860387 using fun a => c₁ R K E Θ g F ι Λ k ρ a.w680985 _ (P a) hg (w114572 a) (w200063 a) w799002
  have hex : ∀ z : FractionRing ρ.Red, (∀ a, ∃ w, (res a).w830426 w = z) →
      ∃ w, G.v452872.coord w = z := fun z hz => h₁₀ R K g F k ρ _ z fun i E hE => by
    obtain ⟨w, rfl⟩ := hz ⟨(i, E), hE⟩
    obtain ⟨n, v, w573381⟩ := IsLocalization.Away.surj (ρ.red (w203432.w680985 ⟨(i, E), hE⟩)) w
    refine ⟨n, v, ?_⟩
    have := congrArg (j ⟨(i, E), hE⟩) w573381
    rw [map_mul, map_pow, AlgHom.commutes, AlgHom.commutes, mul_comm] at this
    rw [hres]
    exact this
  let 𝒜 : v420879 (F.w355885 ρ) := {
    Gen := FractionRing ρ.Red
    Index := w203432 ρ
    Loc := Loc
    gen := G.v452872
    loc := fun a => (P a).v452872
    res := res
    w927926 := IsFractionRing.injective ρ.Red _
    w638511 := hex
    w920673 := fun f => hunit _ (ρ.w384605 f)
    split := fun a => (P a).split h₁₁
    w290419 := Γ
    w028762 := hΓ
    w049599 := fun t => (hs t).some }
  have hcov : w750797 𝒜 Λ := {
    gen := cG
    loc := w593578
    res := fun a e => by
      change (res a).matrix *ᵥ _ = _
      rw [w344235, w860387 a]
      exact c₂ R K E g F ι k ρ _ _ _ _ (P a) G (res a) e
    w049599 := fun t e => by
      change ((hs t).some).matrix *ᵥ _ = _
      rw [w344235]
      exact c₃ R K E g F ι k ρ H G Γ w702503 w799002.1 t (hs t).some e }
  refine ⟨𝒜, ⟨hcov⟩, ?_, ?_⟩
  · intro A _ x i E hx hE
    refine ⟨Set.univ, Ideal.span_univ, fun c _ => ?_⟩
    let a : w203432 ρ := ⟨(i, E), hE⟩
    have ha : IsUnit (x (ρ.red a.w680985)) := hx
    obtain ⟨y, hy⟩ := w904839 (Loc a) ((algebraMap A (Localization.Away c)).comp x)
      (ρ.red a.w680985) (by rw [RingHom.comp_apply]; exact ha.map _)
    exact ⟨a, y, hy⟩
  · intro A _ x i hx
    obtain ⟨E, hE⟩ := w379107 h₉ (x.comp ρ.red) i hx
    let a : w203432 ρ := ⟨(i, E), fun h => hE (by rw [RingHom.comp_apply, h, map_zero])⟩
    have ha : IsUnit (x (ρ.red a.w680985)) := IsUnit.mk0 _ (by
      rw [w203432.w680985, map_mul, map_mul]
      exact mul_ne_zero hx hE)
    obtain ⟨y, hy⟩ := w904839 (Loc a) x _ ha
    exact ⟨a, y, hy, (P a).v110816 h₁₂ y⟩

end w439130.w611278.w960669.w308576
