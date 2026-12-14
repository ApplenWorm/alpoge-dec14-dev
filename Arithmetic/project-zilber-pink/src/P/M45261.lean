import Mathlib
import P.M07519
set_option autoImplicit false

noncomputable section
namespace w810138.F
open MvPolynomial

variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}

private theorem w646130 {c₀ : κ} {W : Set A} {P : MvPolynomial κ ℂ} :
    P ∈ w255389 θ c₀ W ↔ ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (v343061 θ c₀ τ) P = 0 := by
  simp only [w255389, mem_vanishingIdeal_iff, Set.forall_mem_image, Set.mem_ofPred_eq, aeval_eq_eval,
    and_imp]

private theorem w557754 {c₀ : κ} {W W' : Set A} (h : W ⊆ W') : w255389 θ c₀ W' ≤ w255389 θ c₀ W :=
  vanishingIdeal_anti_mono (Set.image_mono fun _ hτ => ⟨h hτ.1, hτ.2⟩)

private theorem w145022 {P P' : Ideal (MvPolynomial κ ℂ)} (h : P ≤ P') : v246913 X θ P' ⊆ v246913 X θ P :=
  fun _ hτ => ⟨hτ.1, fun Q hQ k hk => hτ.2 Q (h hQ) k hk⟩

private theorem w199048 {c₀ c₁ : κ} {W : Set A} :
    MvPolynomial.X c₁ ∉ w255389 θ c₀ W ↔ ∃ τ ∈ W, θ τ c₀ ≠ 0 ∧ θ τ c₁ ≠ 0 := by
  rw [w646130]
  push Not
  refine exists_congr fun τ => and_congr_right fun _ => ?_
  simp only [eval_X, v343061]
  exact ⟨fun ⟨h0, h1⟩ => ⟨h0, (div_ne_zero_iff.1 h1).1⟩, fun ⟨h0, h1⟩ => ⟨h0, div_ne_zero h1 h0⟩⟩

private theorem w079658 {𝓕 : Set (A → ℂ)} {W : Set A} (h : w989219 X 𝓕 W) :
    W ⊆ X := by
  obtain ⟨T, -, h⟩ := h.1
  exact h ▸ fun _ hτ => hτ.1

private theorem w666532 (c : κ) : v556251 X (w357546 θ) {τ ∈ X | θ τ c = 0} := by
  refine ⟨{fun τ => θ τ c}, ?_, ?_⟩
  · rintro f rfl
    exact ⟨1, MvPolynomial.X c, isHomogeneous_X ℂ c, fun _ => Set.mem_univ _, by funext τ; simp⟩
  · ext τ
    simp

private theorem w939148 {W : Set A} (hW : w989219 X (w357546 θ) W) {c₀ c₁ : κ}
    (h₀ : ∃ τ ∈ W, θ τ c₀ ≠ 0) (h₁ : ∃ τ ∈ W, θ τ c₁ ≠ 0) :
    ∃ τ ∈ W, θ τ c₀ ≠ 0 ∧ θ τ c₁ ≠ 0 := by
  by_contra w713276
  push Not at w713276
  rcases hW.2.2 _ _ (w666532 c₀) (w666532 c₁) (fun τ hτ => by
      by_cases h : θ τ c₀ = 0
      · exact Or.inl ⟨w079658 hW hτ, h⟩
      · exact Or.inr ⟨w079658 hW hτ, w713276 τ hτ h⟩) with h | h
  · obtain ⟨τ, hτ, h0⟩ := h₀
    exact h0 (h hτ).2
  · obtain ⟨τ, hτ, h1⟩ := h₁
    exact h1 (h hτ).2

private theorem w196662 (hM : v827334 X θ 𝒯) {W : Set A} (hW : w989219 X (w357546 θ) W) :
    ∃ c, ∃ τ ∈ W, θ τ c ≠ 0 := by
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (hM.ne τ (w079658 hW hτ))
  exact ⟨c, τ, hτ, hc⟩

private theorem w929497 {Y : Set A} (hY : v556251 X (w357546 θ) Y) :
    v246913 X θ (vanishingIdeal ℂ (θ '' Y)) = Y := by
  obtain ⟨S, hS, rfl⟩ := hY
  ext τ
  refine ⟨fun ⟨hX, h⟩ => ⟨hX, fun f hf => ?_⟩, fun hτ => ⟨hτ.1, fun Q hQ k _ => ?_⟩⟩
  · obtain ⟨k, P, hP, -, rfl⟩ := hS hf
    refine h P (mem_vanishingIdeal_iff.2 ?_) k hP
    rintro _ ⟨σ, hσ, rfl⟩
    simpa using hσ.2 _ hf
  · simpa using mem_vanishingIdeal_iff.1 hQ (θ τ) ⟨τ, hτ, rfl⟩

private theorem w126969 [Fintype κ] (hK1 : v575289) (hK2 : v952115) (hM : v827334 X θ 𝒯) {W : Set A}
    (hW : w989219 X (w357546 θ) W) {n : ℕ} {c : Fin (n + 1) → Set A} (hc : StrictMono c)
    (hci : ∀ i, w989219 X (w357546 θ) (c i) ∧ c i ⊆ W) {c₁ : κ} (h0 : ∃ τ ∈ c 0, θ τ c₁ ≠ 0) :
    n ≤ w348426 (w255389 θ c₁ W) := by
  have hK := (hK2 A κ X θ 𝒯 hM).2 c₁
  have w562577 : ∀ i, ∃ τ ∈ c i, θ τ c₁ ≠ 0 := fun i => by
    obtain ⟨τ, hτ, h⟩ := h0
    exact ⟨τ, hc.monotone (Fin.zero_le i) hτ, h⟩
  have hprime : ∀ i, (w255389 θ c₁ (c i)).IsPrime := fun i => (hK.1 _ (hci i).1 (w562577 i)).1
  have hlt : ∀ i j, i < j → w255389 θ c₁ (c j) < w255389 θ c₁ (c i) := by
    intro i j hij
    refine lt_of_le_of_ne (w557754 (hc hij).le) fun heq => (hc hij).ne ?_
    rw [← (hK.1 _ (hci i).1 (w562577 i)).2.1, ← (hK.1 _ (hci j).1 (w562577 j)).2.1, heq]
  have hmono : StrictMono fun i => w348426 (w255389 θ c₁ (c i)) := fun i j hij =>
    (hK1 κ _ (hprime j)).2.2.1 _ (hprime i) (hlt i j hij)
  have hle : ∀ i : Fin (n + 1), (i : ℕ) ≤ w348426 (w255389 θ c₁ (c i)) := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have := hmono (Fin.castSucc_lt_succ (i := i))
      simp only [Fin.val_succ, Fin.val_castSucc] at ih this ⊢
      omega
  obtain ⟨τ, hτ, h1⟩ := h0
  have hWp := (hK.1 W hW ⟨τ, (hci 0).2 hτ, h1⟩).1
  have hlast := hle (Fin.last n)
  rw [Fin.val_last] at hlast
  rcases (w557754 (hci (Fin.last n)).2 : w255389 θ c₁ W ≤ _).lt_or_eq with h | h
  · exact hlast.trans ((hK1 κ _ hWp).2.2.1 _ (hprime _) h).le
  · rw [h]
    exact hlast

private theorem v480167 [Fintype κ] (hK1 : v575289) (hK2 : v952115) (hM : v827334 X θ 𝒯) {W : Set A}
    (hW : w989219 X (w357546 θ) W) {c₀ c₁ : κ} (h₀ : ∃ τ ∈ W, θ τ c₀ ≠ 0)
    (h₁ : ∃ τ ∈ W, θ τ c₁ ≠ 0) :
    ∃ c : Fin (w348426 (w255389 θ c₀ W) + 1) → Set A, StrictMono c ∧
      (∀ i, w989219 X (w357546 θ) (c i) ∧ c i ⊆ W) ∧ ∃ τ ∈ c 0, θ τ c₁ ≠ 0 := by
  have hK := (hK2 A κ X θ 𝒯 hM).2 c₀
  obtain ⟨hWp, w426353, T, hT, hχ⟩ := hK.1 W hW h₀
  have w300802 : w255389 θ c₀ X ≤ w255389 θ c₀ W := w557754 (w079658 hW)
  have key : ∀ P : Ideal (MvPolynomial κ ℂ), P.IsPrime → w255389 θ c₀ W ≤ P →
      MvPolynomial.X c₁ * ∏ i ∈ T, MvPolynomial.X i ∉ P →
      w989219 X (w357546 θ) (v246913 X θ P) ∧ w255389 θ c₀ (v246913 X θ P) = P ∧ v246913 X θ P ⊆ W ∧
        ∃ τ ∈ v246913 X θ P, θ τ c₁ ≠ 0 := by
    intro P hP w325611 hg
    have w325582 : ∏ i ∈ T, MvPolynomial.X i ∉ P := fun hm => hg (Ideal.mul_mem_left _ _ hm)
    have hX1 : MvPolynomial.X c₁ ∉ P := fun hm => hg (Ideal.mul_mem_right _ _ hm)
    obtain ⟨hsub, w718637⟩ := (hK.2 P (w300802.trans w325611)).2 hP ⟨T, hT, w325582⟩
    refine ⟨hsub, w718637, fun τ hτ => ?_, ?_⟩
    · rw [← w426353]
      exact w145022 w325611 hτ
    · rw [← w718637] at hX1
      obtain ⟨τ, hτ, -, h1⟩ := w199048.1 hX1
      exact ⟨τ, hτ, h1⟩
  have step : ∀ m : ℕ, ∀ P : Ideal (MvPolynomial κ ℂ), P.IsPrime → w255389 θ c₀ W ≤ P →
      MvPolynomial.X c₁ * ∏ i ∈ T, MvPolynomial.X i ∉ P → w348426 P = m →
      ∃ c : Fin (m + 1) → Set A, StrictAnti c ∧ (∀ i, w989219 X (w357546 θ) (c i) ∧ c i ⊆ W) ∧
        c 0 = v246913 X θ P ∧ ∃ τ ∈ c (Fin.last m), θ τ c₁ ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro P hP w325611 hg _
      obtain ⟨hsub, -, w217322, w562577⟩ := key P hP w325611 hg
      refine ⟨fun _ => v246913 X θ P, fun i j hij => absurd hij ?_, fun _ => ⟨hsub, w217322⟩, rfl, w562577⟩
      rw [Subsingleton.elim (α := Fin 1) i j]
      exact lt_irrefl _
    | succ m ih =>
      intro P hP w325611 hg hr
      obtain ⟨P', hP', hlt, hg', hr'⟩ := (hK1 κ P hP).2.2.2 _ hg m hr
      obtain ⟨c, hc, hci, hc0, hlast⟩ := ih P' hP' (w325611.trans hlt.le) hg' hr'
      obtain ⟨hsub, w718637, w217322, -⟩ := key P hP w325611 hg
      obtain ⟨-, w444149, -, -⟩ := key P' hP' (w325611.trans hlt.le) hg'
      refine ⟨Matrix.vecCons (v246913 X θ P) c, strictAnti_vecCons.2 ⟨?_, hc⟩, ?_, rfl, ?_⟩
      · rw [hc0]
        refine lt_of_le_of_ne (w145022 hlt.le) fun heq => hlt.ne ?_
        rw [← w718637, ← w444149, heq]
      · intro i
        refine Fin.cases ⟨hsub, w217322⟩ (fun j => ?_) i
        simpa using hci j
      · rw [← Fin.succ_last, Matrix.cons_val_succ]
        exact hlast
  have hg : MvPolynomial.X c₁ * ∏ i ∈ T, MvPolynomial.X i ∉ w255389 θ c₀ W := by
    intro hm
    rcases hWp.mem_or_mem hm with h | h
    · exact w199048.2 (w939148 hW h₀ h₁) h
    · exact hχ h
  obtain ⟨c, hc, hci, -, hlast⟩ := step _ _ hWp le_rfl hg rfl
  refine ⟨fun i => c i.rev, hc.comp Fin.rev_strictAnti, fun i => hci _, ?_⟩
  simpa using hlast

private theorem w329955 [Fintype κ] (hK1 : v575289) (hK2 : v952115) (hM : v827334 X θ 𝒯) {W : Set A}
    (hW : w989219 X (w357546 θ) W) {c₀ : κ} (h₀ : ∃ τ ∈ W, θ τ c₀ ≠ 0) :
    dim X (w357546 θ) W = w348426 (w255389 θ c₀ W) := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨c, hc, hci, -⟩ := v480167 hK1 hK2 hM hW h₀ h₀
    exact ⟨c, hc, hci⟩
  · rintro n ⟨c, hc, hci⟩
    obtain ⟨c₁, τ, hτ, h1⟩ := w196662 hM (hci 0).1
    obtain ⟨d, hd, hdi, w579870⟩ := v480167 hK1 hK2 hM hW ⟨τ, (hci 0).2 hτ, h1⟩ h₀
    exact (w126969 hK1 hK2 hM hW hc hci ⟨τ, hτ, h1⟩).trans
      (w126969 hK1 hK2 hM hW hd hdi w579870)

private theorem w318652 [Fintype κ] (hK1 : v575289) (hK2 : v952115) (hM : v827334 X θ 𝒯) : w937705 X (w357546 θ) where
  empty := by
    refine ⟨{fun _ => 1}, ?_, ?_⟩
    · rintro f rfl
      exact ⟨0, C 1, isHomogeneous_C _ _, fun _ => Set.mem_univ _, by funext; simp⟩
    · ext
      simp
  union := by
    rintro Y Z ⟨S, hS, rfl⟩ ⟨S', hS', rfl⟩
    refine ⟨{f | ∃ a ∈ S, ∃ b ∈ S', f = a * b}, ?_, ?_⟩
    · rintro f ⟨a, ha, b, hb, rfl⟩
      obtain ⟨k, P, hP, -, rfl⟩ := hS ha
      obtain ⟨l, Q, hQ, -, rfl⟩ := hS' hb
      exact ⟨k + l, P * Q, hP.mul hQ, fun _ => Set.mem_univ _, by funext τ; simp⟩
    · ext τ
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨hX, h⟩ | ⟨hX, h⟩)
        · exact ⟨hX, by rintro f ⟨a, ha, b, hb, rfl⟩; simp [h a ha]⟩
        · exact ⟨hX, by rintro f ⟨a, ha, b, hb, rfl⟩; simp [h b hb]⟩
      · rintro ⟨hX, h⟩
        by_cases hY : ∀ a ∈ S, a τ = 0
        · exact Or.inl ⟨hX, hY⟩
        · push Not at hY
          obtain ⟨a, ha, hat⟩ := hY
          refine Or.inr ⟨hX, fun b hb => ?_⟩
          have hab := h _ ⟨a, ha, b, hb, rfl⟩
          simp only [Pi.mul_apply, mul_eq_zero] at hab
          exact hab.resolve_left hat
  wf := by
    intro 𝒞 h𝒞 w005232
    obtain ⟨I, ⟨Y, hY, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2
      (inferInstance : IsNoetherian (MvPolynomial κ ℂ) (MvPolynomial κ ℂ))
      ((fun Y => vanishingIdeal ℂ (θ '' Y)) '' 𝒞) (h𝒞.image _)
    refine ⟨Y, hY, fun Y' hY' hle => ?_⟩
    have heq := (vanishingIdeal_anti_mono (Set.image_mono hle)).eq_of_not_lt
      (hmax _ ⟨Y', hY', rfl⟩)
    rw [← w929497 (w005232 Y hY), ← w929497 (w005232 Y' hY'), heq]
  bdd := by
    refine ⟨Fintype.card κ, ?_⟩
    rintro n ⟨c, hc, hci⟩
    obtain ⟨c₁, τ, hτ, h1⟩ := w196662 hM (hci 0).1
    have hlast := (hci (Fin.last n)).1
    have w562577 : ∃ τ ∈ c (Fin.last n), θ τ c₁ ≠ 0 := ⟨τ, hc.monotone (Fin.zero_le _) hτ, h1⟩
    exact (w126969 hK1 hK2 hM hlast hc
      (fun i => ⟨(hci i).1, hc.monotone (Fin.le_last i)⟩) ⟨τ, hτ, h1⟩).trans
      (hK1 κ _ ((hK2 A κ X θ 𝒯 hM).2 c₁ |>.1 _ hlast w562577).1).2.1

end w810138.F

theorem w810138.F.w785560 : w810138.F.v575289 → w810138.F.v952115 → w810138.F.w738794 := by
  intro hK1 hK2 A κ inst X θ 𝒯 hM
  exact ⟨w810138.F.w318652 hK1 hK2 hM, fun W c₀ hW h₀ => w810138.F.w329955 hK1 hK2 hM hW h₀⟩
