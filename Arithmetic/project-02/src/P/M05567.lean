import P.M76460
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588
open scoped NNReal Classical Matrix

namespace w662055

section Transport

variable {L Ω V₁ V₂ : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
  [AddCommGroup V₁] [Module Ω V₁] [AddCommGroup V₂] [Module Ω V₂]

theorem w190435 {E : V₁ →ₗ[Ω] V₂} (hE : Function.Injective E) {U : Submodule Ω V₁} {r : ℕ}
    {f : Fin r → V₂} (hf : Submodule.span Ω (Set.range f) = U.map E) :
    ∃ g : Fin r → V₁, Submodule.span Ω (Set.range g) = U ∧ ∀ i, E (g i) = f i := by
  have hmem : ∀ i, ∃ u ∈ U, E u = f i := fun i =>
    (Submodule.mem_map).1 (hf ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose g _ hg using hmem
  refine ⟨g, Submodule.map_injective_of_injective hE ?_, hg⟩
  rw [Submodule.map_span, ← Set.range_comp, show (E ∘ g) = f from funext hg, hf]

theorem w821484 {b : Valuation Ω ℝ≥0} {ν₁ : V₁ → ℝ≥0} {ν₂ : V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂}
    (hν : ∀ v, ν₁ v = ν₂ (E v)) {r : ℕ} {g : Fin r → V₁} {f : Fin r → V₂} (hg : ∀ i, E (g i) = f i)
    (h : w430315 b ν₂ f) : w430315 b ν₁ g := by
  intro a
  rw [hν, map_sum]
  simp only [map_smul, hg]
  exact h a

theorem w711013 {ν₁ : w267866 L t → V₁ → ℝ≥0} {ν₂ : w267866 L t → V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂}
    (hE : Function.Injective E) (hν : ∀ b v, ν₁ b v = ν₂ b (E v)) {U : Submodule Ω V₁}
    (h : w092911 ν₂ (U.map E)) : w092911 ν₁ U := by
  refine ⟨fun b => ?_, ?_⟩
  · obtain ⟨r, f, hs, hon⟩ := h.1 b
    obtain ⟨g, hgs, hg⟩ := w190435 hE hs
    exact ⟨r, g, hgs, w821484 (hν b) hg hon⟩
  · obtain ⟨N, r, f, hs, w775088, a, ha, w789970⟩ := h.2
    obtain ⟨g, hgs, hg⟩ := w190435 hE hs
    refine ⟨N, r, g, hgs, ?_, a, ha, fun b hb => w821484 (hν b) hg (w789970 b hb)⟩
    intro γ b b' hm c
    rw [hν, hν, map_sum, map_sum]
    simp only [map_smul, hg]
    exact w775088 γ b b' hm c

theorem w535836 {ν₁ : V₁ → ℝ≥0} {ν₂ : V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂} (hν : ∀ v, ν₁ v = ν₂ (E v))
    {r : ℕ} (g : Fin r → V₁) : w907786 Ω ν₁ g = w907786 Ω ν₂ (E ∘ g) := by
  unfold w907786
  congr 1
  funext m
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hν, map_sum]
  simp only [map_smul, Function.comp_apply]

theorem w425743 (d₁ : w359346 L t V₁ V₁ V₁) (d₂ : w359346 L t V₂ V₂ V₂)
    {ν₁ : w267866 L t → V₁ → ℝ≥0} {ν₂ : w267866 L t → V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂}
    (hE : Function.Injective E) (hν : ∀ b v, ν₁ b v = ν₂ b (E v)) {U : Submodule Ω V₁}
    [FiniteDimensional Ω U] (h₁ : w092911 ν₁ U) (h₂ : w092911 ν₂ (U.map E)) : w180682 ν₁ U = w180682 ν₂ (U.map E) := by
  obtain ⟨hli, w217862⟩ := w621096 U
  have w239256 : Submodule.span Ω (Set.range (E ∘ v929462 U)) = U.map E := by
    rw [Set.range_comp, ← Submodule.map_span, w217862]
  have w219049 : LinearIndependent Ω (E ∘ v929462 U) := hli.map' E (LinearMap.ker_eq_bot.2 hE)
  have a₁ := (d₁.basis ν₁ _ (v929462 U) (by rw [w217862]; exact h₁) hli).2.1
  have a₂ := (d₂.basis ν₂ _ (E ∘ v929462 U) (by rw [w239256]; exact h₂) w219049).2.1
  rw [w217862] at a₁
  rw [w239256] at a₂
  rw [a₁, a₂]
  congr 1
  funext b
  rw [w535836 (hν b)]

end Transport

section w067722

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {m : ℕ}

variable (Ω) in
def v248192 (e : Fin m → V) : (Fin m → Ω) →ₗ[Ω] V where
  toFun w := ∑ i, w i • e i
  map_add' w w' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum, smul_smul]

theorem w852433 (e : Fin m → V) (w : Fin m → Ω) : v248192 Ω e w = ∑ i, w i • e i := rfl

theorem w462493 {e : Fin m → V} (he : LinearIndependent Ω e) : Function.Injective (v248192 Ω e) := by
  intro w w' h
  have h0 := Fintype.linearIndependent_iff.1 he (w - w') (by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h)
  funext i
  exact sub_eq_zero.1 (h0 i)

theorem w644737 (e : Fin m → V) : (⊤ : Submodule Ω (Fin m → Ω)).map (v248192 Ω e) = .span Ω (Set.range e) := by
  ext x
  simp [Submodule.mem_span_range_iff_exists_fun, w852433]

theorem w195761 (i : Fin m) : (1 : Matrix (Fin m) (Fin m) Ω) i = Pi.single i 1 := by
  funext j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

theorem w177140 (e : Fin m → V) (i : Fin m) : v248192 Ω e ((1 : Matrix (Fin m) (Fin m) Ω) i) = e i := by
  rw [w195761, w852433, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem w783102 (e : Fin m → V) (S : Set (Fin m)) :
    (Submodule.span Ω ((1 : Matrix (Fin m) (Fin m) Ω) '' S)).map (v248192 Ω e) = .span Ω (e '' S) := by
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, (w177140 e j).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, ⟨j, hj, rfl⟩, w177140 e j⟩

end w067722


section Line

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem w390442 (w544947 : w476863 L t) {V : Type} [AddCommGroup V] [Module Ω V] (ν : w267866 L t → V → ℝ≥0) :
    w180682 ν (⊥ : Submodule Ω V) = 0 := by
  have w573381 : (fun b => w553964 (w907786 Ω (ν b) (v929462 (⊥ : Submodule Ω V)))) = (0 : w267866 L t → ℝ) := by
    funext b
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by rw [finrank_bot]; infer_instance
    simp [w907786, w553964]
  unfold w180682
  rw [w573381]
  exact w544947.w327158.v665726

variable (L t) in
def w188104 (b : w267866 L t) (w : Fin 1 → Ω) : ℝ≥0 := b.1 (w 0)

theorem w874145 (b : w267866 L t) : w430315 b.1 (w188104 L t b) (fun _ : Fin 1 => (1 : Fin 1 → Ω)) := by
  intro a
  simp [w188104, Finset.univ_unique]

theorem w834749 : Submodule.span Ω (Set.range fun _ : Fin 1 => (1 : Fin 1 → Ω)) = ⊤ := by
  rw [eq_top_iff]
  rintro w -
  have hw : w = w 0 • (1 : Fin 1 → Ω) := by
    funext i
    fin_cases i
    simp
  rw [hw]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

theorem w095105 : w092911 (w188104 L t) (⊤ : Submodule Ω (Fin 1 → Ω)) := by
  refine ⟨fun b => ⟨1, _, w834749, w874145 b⟩, v752461.v906890, 1, _, w834749, ?_, 1, one_ne_zero,
    fun b _ => w874145 b⟩
  intro γ b b' hm a
  simp only [w188104, Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact hm _

theorem w870946 (k : w032377) (hB : v696127 L t) : w180682 (w188104 L t) (⊤ : Submodule Ω (Fin 1 → Ω)) = 0 := by
  have d := k.w246212.degree L Ω t hB (Fin 1 → Ω) (Fin 1 → Ω) (Fin 1 → Ω)
  have h := (d.line (w188104 L t) ⊤ 1 w095105 Submodule.mem_top one_ne_zero).2
  have hs : (Ω ∙ (1 : Fin 1 → Ω)) = ⊤ := by
    rw [← w834749, Set.range_const]
  rw [hs] at h
  rw [h]
  unfold w525959
  simp only [w188104, Pi.one_apply, map_one, w094607]
  exact (k.w246212.mean L Ω t hB).w327158.v665726

theorem w612438 (k : w032377) (hB : v696127 L t) (i : Fin 1) :
    v791119 (Ω := Ω) (w188104 L t) (1 : Matrix (Fin 1) (Fin 1) Ω) i = 0 := by
  have h1 : Submodule.span Ω ((1 : Matrix (Fin 1) (Fin 1) Ω) '' {j | j ≤ i}) = ⊤ := by
    rw [eq_top_iff, ← w834749]
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    refine ⟨0, show (0 : Fin 1) ≤ i from (Subsingleton.elim _ _).le, ?_⟩
    funext x
    rw [Subsingleton.elim x 0]
    exact Matrix.one_apply_eq (0 : Fin 1)
  have h2 : Submodule.span Ω ((1 : Matrix (Fin 1) (Fin 1) Ω) '' {j | j < i}) = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨j, hj, -⟩
    exact absurd (show j < i from hj) (by simp [Subsingleton.elim j i])
  unfold v791119
  rw [h1, h2, w870946 k hB, w390442 (k.w246212.mean L Ω t hB)]
  ring

end Line

end w662055

open w662055 in
theorem w240382 : w369144 := by
  intro k hSub w837120 w483299 L Ω _ _ _ t hB r ν hν s Ξ κ ε hκ w463900 hε
  have w544947 : w476863 L t := k.w246212.mean L Ω t hB
  have w214359 := k.w246212.degree L Ω t hB (Fin r → Ω) (Fin s → Ω) (Fin s → Ω)
  have w750049 := k.w246212.degree L Ω t hB (Fin s → Ω) (Fin s → Ω) (Fin s → Ω)
  have hμ := (w214359.w720259 ν Ξ.mulVecLin ⊤ hν).1
  have hk := hSub L Ω t hB r ν hν s Ξ
  have w532320 : 0 ≤ v463997 (w630835 ν Ξ) := by
    have h := hk ⊥ bot_le
    rwa [w390442 w544947] at h
  have hle : ∀ b v, v687809 (ν b) Ξ.mulVecLin ⊤ (Ξ *ᵥ v) ≤ ν b v := fun b v =>
    csInf_le (OrderBot.bddBelow _) ⟨v, Submodule.mem_top, Matrix.mulVecLin_apply Ξ v, rfl⟩
  have hfac : ∀ a a', Ξ *ᵥ a = Ξ *ᵥ a' → κ ⬝ᵥ a = κ ⬝ᵥ a' := fun a a' h =>
    sub_eq_zero.1 (by rw [← dotProduct_sub]; exact hκ _ (by rw [Matrix.mulVec_sub, h, sub_self]))
  obtain ⟨n', e, hli, w217862, hsum⟩ := w837120 L Ω t hB (Fin s → Ω) (fun b => v687809 (ν b) Ξ.mulVecLin ⊤)
    ((⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin) (v463997 (w630835 ν Ξ)) (ε / 2) hμ hk (half_pos hε)
  rcases n' with _ | n
  ·
    have hz : ∀ v, Ξ *ᵥ v = 0 := fun v => by
      have h : Ξ *ᵥ v ∈ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := ⟨v, trivial, rfl⟩
      rw [← w217862, Set.range_eq_empty, Submodule.span_empty] at h
      exact (Submodule.mem_bot Ω).1 h
    have w336326 : κ = 0 := funext fun i => by
      have h := hκ (Pi.single i 1) (hz _)
      rwa [dotProduct_single, mul_one] at h
    refine ⟨0, 0, 0, w188104 L t, w095105, fun b v => ?_, by rw [w336326, Matrix.vecMul_zero],
      ⟨{0}, fun b => ⟨0, by simp, fun v _ => by simp⟩⟩, fun i => (w612438 k hB i).ge, ?_⟩
    · rw [Matrix.zero_mulVec]
      simp [w188104]
    · rw [w870946 k hB]
      linarith
  ·
    have w952469 := w462493 hli
    have hrange : (⊤ : Submodule Ω (Fin (n + 1) → Ω)).map (v248192 Ω e) =
        (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := by
      rw [w644737, w217862]
    obtain ⟨w838454, w165505⟩ : ∃ w838454 : w267866 L t → (Fin (n + 1) → Ω) → ℝ≥0,
        ∀ b w, w838454 b w = v687809 (ν b) Ξ.mulVecLin ⊤ (v248192 Ω e w) := ⟨_, fun _ _ => rfl⟩
    have hA : w092911 w838454 ⊤ := w711013 w952469 w165505 (by rw [hrange]; exact hμ)
    obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective (v248192 Ω e) (LinearMap.ker_eq_bot.2 w952469)
    obtain ⟨π, hπ⟩ : ∃ π : Matrix (Fin (n + 1)) (Fin r) Ω, ∀ v, v248192 Ω e (π *ᵥ v) = Ξ *ᵥ v := by
      refine ⟨LinearMap.toMatrix' (P ∘ₗ Ξ.mulVecLin), fun v => ?_⟩
      have h : Ξ *ᵥ v ∈ (⊤ : Submodule Ω (Fin (n + 1) → Ω)).map (v248192 Ω e) := by
        rw [hrange]
        exact ⟨v, trivial, rfl⟩
      obtain ⟨w, -, hw⟩ := h
      rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, Matrix.mulVecLin_apply, ← hw,
        ← LinearMap.comp_apply P (v248192 Ω e), hP, LinearMap.id_apply]
    have hpre : ∀ j, ∃ u, Ξ *ᵥ u = e j := fun j => by
      have h : e j ∈ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := w217862 ▸ Submodule.subset_span ⟨j, rfl⟩
      obtain ⟨u, -, hu⟩ := h
      exact ⟨u, hu⟩
    choose u hu using hpre
    obtain ⟨w976281, w684951⟩ : ∃ w976281 : Fin (n + 1) → Ω, ∀ j, w976281 j = κ ⬝ᵥ u j := ⟨_, fun _ => rfl⟩
    have w398832 : ∀ w, Ξ *ᵥ (∑ j, w j • u j) = v248192 Ω e w := fun w => by
      rw [← Matrix.mulVecLin_apply, map_sum, w852433]
      simp only [map_smul, Matrix.mulVecLin_apply, hu]
    have w303175 : ∀ w, κ ⬝ᵥ (∑ j, w j • u j) = w976281 ⬝ᵥ w := fun w => by
      simp only [dotProduct, w684951, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have w036682 : ∀ w a, v248192 Ω e w = Ξ *ᵥ a → w976281 ⬝ᵥ w = κ ⬝ᵥ a := fun w a h => by
      rw [← w303175]
      exact hfac _ _ (by rw [w398832, h])
    have w268660 : w258027 w838454 w976281 := by
      obtain ⟨Z, w512847⟩ := w463900
      refine ⟨Z, fun b => ?_⟩
      obtain ⟨c, hc, w144612⟩ := w512847 b
      refine ⟨c, hc, fun w hw => ?_⟩
      have hmem : v248192 Ω e w ∈ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := by
        rw [← hrange]
        exact ⟨w, trivial, rfl⟩
      obtain ⟨a, -, ha, hna⟩ :=
        ((k.w246212.norm Ω (Fin r → Ω) (Fin s → Ω) b.1).w799526 (ν b) Ξ.mulVecLin ⊤ (hν.1 b)).2 _ hmem
      rw [w036682 w a (by rw [← ha, Matrix.mulVecLin_apply])]
      exact w144612 a (by rw [hna, ← w165505]; exact hw)
    have w225860 := k.w246212.degree L Ω t hB (Fin (n + 1) → Ω) (Fin (n + 1) → Ω) (Fin (n + 1) → Ω)
    have w424931 : ∀ i, v791119 (Ω := Ω) w838454 (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Ω) i =
        v791119 (Ω := Ω) (fun b => v687809 (ν b) Ξ.mulVecLin ⊤) e i := fun i => by
      have hS : ∀ S : Set (Fin (n + 1)),
          w180682 w838454 (Submodule.span Ω ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Ω) '' S)) =
            w180682 (fun b => v687809 (ν b) Ξ.mulVecLin ⊤) (Submodule.span Ω (e '' S)) := fun S => by
        rw [← w783102 (Ω := Ω) e S]
        exact w425743 w225860 w750049 w952469 w165505 (w225860.sub _ _ _ hA le_top)
          (w750049.sub _ _ _ hμ (by rw [← hrange]; exact Submodule.map_mono le_top))
      unfold v791119
      rw [hS, hS]
    obtain ⟨ν', hν', hle', w406896, hst', w397599⟩ := w483299 L Ω t hB (n + 1) w838454 hA w976281 (ε / 2) w268660 (half_pos hε)
    refine ⟨n, π, w976281, ν', hν', fun b v => ?_, ?_, w406896, hst', ?_⟩
    · calc ν' b (π *ᵥ v) ≤ w838454 b (π *ᵥ v) := hle' b _
        _ = v687809 (ν b) Ξ.mulVecLin ⊤ (Ξ *ᵥ v) := by rw [w165505, hπ]
        _ ≤ ν b v := hle b v
    · funext i
      have h := w036682 (π *ᵥ Pi.single i 1) (Pi.single i 1) (hπ _)
      rwa [Matrix.dotProduct_mulVec, dotProduct_single, dotProduct_single, mul_one, mul_one] at h
    · simp only [w424931] at w397599
      linarith

end w439130.w893729.v024315
