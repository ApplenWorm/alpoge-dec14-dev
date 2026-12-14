import P.M58238

noncomputable section

namespace w439130.w285463.v861911



open IntermediateField MvPolynomial Module

theorem w175542 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {M M' : IntermediateField K Ω} (h : M ≤ M') {f : Ω} (hf : IsAlgebraic M f) :
    IsAlgebraic M' f := by
  rw [isAlgebraic_iff_isIntegral] at hf ⊢
  exact IsIntegral.map_of_comp_eq (IntermediateField.inclusion h).toRingHom (RingHom.id Ω)
    (RingHom.ext fun _ => rfl) hf

theorem w058293 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {X Y f : Ω}
    (hY : IsAlgebraic K⟮X⟯ Y) (hf : IsAlgebraic K⟮Y⟯ f) : IsAlgebraic K⟮X⟯ f := by
  let F' : IntermediateField K⟮X⟯ Ω := K⟮X⟯⟮Y⟯
  have : Algebra.IsAlgebraic K⟮X⟯ F' := isAlgebraic_adjoin_simple hY.isIntegral
  have h1 : IsAlgebraic (F'.restrictScalars K) f :=
    w175542 (M' := F'.restrictScalars K)
      (adjoin_simple_le_iff.mpr (by rw [mem_restrictScalars]; exact mem_adjoin_simple_self _ Y)) hf
  have h2 : IsAlgebraic F' f := by
    rw [isAlgebraic_iff_isIntegral] at h1 ⊢
    exact IsIntegral.map_of_comp_eq
      { toFun := fun y => ⟨y.1, y.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl } (RingHom.id Ω)
      (RingHom.ext fun _ => rfl) h1
  exact h2.restrictScalars K⟮X⟯

theorem w874713 {A B E L : Type} [CommRing A] [CommRing B] [Algebra A B] [Field E]
    [Field L] [Algebra E L] {t : A →+* E} {ρ : B →+* L} (h : v129616 t ρ) {r : ℕ}
    {b : Fin r → B} (hb : Algebra.adjoin A (Set.range b) = ⊤) :
    adjoin E (Set.range fun i => ρ (b i)) = ⊤ := by
  rw [eq_top_iff, ← h.2, adjoin_le_iff]
  rintro _ ⟨y, rfl⟩
  have hy : y ∈ Algebra.adjoin A (Set.range b) := hb ▸ Algebra.mem_top
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact subset_adjoin E _ ⟨i, rfl⟩
  | algebraMap a =>
    have := RingHom.congr_fun h.1 a
    simp only [RingHom.coe_comp, Function.comp_apply] at this
    rw [this]
    exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem w740765 {E L : Type} [Field E] [Field L] [Algebra E L]
    (hL : Algebra.Transcendental E L) {a : L} (h : FiniteDimensional E⟮a⟯ L) :
    Transcendental E a := by
  intro ha
  have := isAlgebraic_adjoin_simple ha.isIntegral
  have : Algebra.IsAlgebraic E⟮a⟯ L := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.trans E E⟮a⟯ L
  exact (Algebra.transcendental_iff_not_isAlgebraic.mp hL) this

theorem w142980 : w710205 := by
  intro _ w133031 w890316 w001086 w883164 w831082 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hℓ hc A B _ _ _ u w N n t ρ z G
    w601808 hD hk
  classical
  have hj : ∀ k, ∃ j, Transcendental (E k) (z j k) := fun k =>
    (w883164 (E k) (L k) n (fun i => z i k) (G k)).1 (hk k).2.2.2 (hk k).1
  choose j w268762 using hj
  obtain ⟨x, w099048⟩ : ∃ x : ∀ k, L k, ∀ k, x k = z (j k) k := ⟨_, fun _ => rfl⟩
  have hxt : ∀ k, Transcendental (E k) (x k) := fun k => by rw [w099048]; exact w268762 k
  have hxd : ∀ k, FiniteDimensional (E k)⟮x k⟯ (L k) ∧ finrank (E k)⟮x k⟯ (L k) ≤ n := by
    intro k
    rw [w099048]
    exact ((w883164 (E k) (L k) n (fun i => z i k) (G k)).2 (j k) (w268762 k)).2 (hk k).2.2.2
  have hud : ∀ k, FiniteDimensional (E k)⟮ρ k u⟯ (L k) ∧ finrank (E k)⟮ρ k u⟯ (L k) ≤ N :=
    fun k => hD (E k) (L k) (t k) (ρ k) (hk k).2.1 (hk k).2.2.1
  have hut : ∀ k, Transcendental (E k) (ρ k u) := fun k => w740765 (hk k).1 (hud k).1
  obtain ⟨j₀, w095346⟩ : ∃ j₀ : Fin 2, ∀ᶠ k in (𝒰 : Filter ℕ), j k = j₀ := by
    by_cases h0 : ∀ᶠ k in (𝒰 : Filter ℕ), j k = 0
    · exact ⟨0, h0⟩
    · refine ⟨1, (Ultrafilter.eventually_not.mpr h0).mono fun k w532320 => ?_⟩
      revert w532320
      generalize j k = a
      fin_cases a <;> simp
  have hxz : ℓ x = ℓ (z j₀) := by
    rw [← sub_eq_zero, ← map_sub, hℓ.2]
    exact w095346.mono fun k w532320 => by simp [w099048, w532320]
  have w178899 : Transcendental K (ℓ fun k => ρ k u) :=
    (w890316 𝒰 E L K Ω e ℓ he hℓ hc (fun k => ρ k u) hut).1
  have w706453 : Transcendental K (ℓ x) := (w890316 𝒰 E L K Ω e ℓ he hℓ hc x hxt).1
  have w264226 : Transcendental K (ℓ (z j₀)) := hxz ▸ w706453
  have hrel : ∀ k, ∃ G' : MvPolynomial (Fin 2) (E k), G' ≠ 0 ∧
      G'.totalDegree ≤ 2 * max n N ∧ aeval ![ρ k u, x k] G' = 0 := fun k =>
    w831082 (E k) (L k) (max n N) ![ρ k u, x k] (by
      intro i
      fin_cases i
      · exact ⟨hut k, (hud k).1, (hud k).2.trans (le_max_right _ _)⟩
      · exact ⟨hxt k, (hxd k).1, (hxd k).2.trans (le_max_left _ _)⟩)
  choose G' hG' using hrel
  obtain ⟨H, w152520, -, -, w387121⟩ := w133031 𝒰 E L K Ω e ℓ he hℓ hc (2 * max n N) G'
    (fun k => ⟨(hG' k).1, (hG' k).2.1⟩)
  let w476996 : Fin 2 → ∀ k, L k := ![fun k => ρ k u, x]
  have w017056 : aeval (fun i => ℓ (w476996 i)) H = 0 := by
    rw [w387121 w476996, ← map_zero ℓ]
    congr 1
    funext k
    have : (fun i => w476996 i k) = ![ρ k u, x k] := by funext i; fin_cases i <;> rfl
    rw [this]
    exact (hG' k).2.2
  have hXY : IsAlgebraic K⟮ℓ x⟯ (ℓ fun k => ρ k u) :=
    ((w883164 K Ω (2 * max n N) (fun i => ℓ (w476996 i)) H).2 1 w706453).1 w152520 w017056 0
  have hYX : IsAlgebraic K⟮ℓ fun k => ρ k u⟯ (ℓ x) :=
    ((w883164 K Ω (2 * max n N) (fun i => ℓ (w476996 i)) H).2 0 w178899).1 w152520 w017056 1
  obtain ⟨H2, w602886, -, -, w832981⟩ := w133031 𝒰 E L K Ω e ℓ he hℓ hc n G
    (fun k => ⟨(hk k).2.2.2.2.1, (hk k).2.2.2.2.2.2⟩)
  have w108952 : aeval (fun i => ℓ (z i)) H2 = 0 := by
    rw [w832981 z, ← map_zero ℓ]
    congr 1
    funext k
    exact (hk k).2.2.2.2.2.1
  have w935463 : ∀ i, IsAlgebraic K⟮ℓ x⟯ (ℓ (z i)) := by
    intro i
    have := ((w883164 K Ω n (fun i => ℓ (z i)) H2).2 j₀ w264226).1 w602886 w108952 i
    rw [hxz]
    exact this
  let w951282 : A →+* K := e.comp (RingHom.pi t)
  let w397178 : B →+* Ω := ℓ.comp (RingHom.pi ρ)
  let Ω₁ : IntermediateField K Ω := adjoin K (Set.range w397178)
  let ρ' : B →+* Ω₁ := w397178.codRestrict Ω₁ (fun b => subset_adjoin K _ ⟨b, rfl⟩)
  have w728969 : v129616 w951282 ρ' := by
    refine ⟨RingHom.ext fun a => Subtype.ext ?_, ?_⟩
    · show ℓ (fun k => ρ k (algebraMap A B a)) = algebraMap K Ω (e fun k => t k a)
      rw [hc]
      congr 1
      funext k
      exact RingHom.congr_fun (hk k).2.1.1 a
    · apply lift_injective
      rw [lift_adjoin, lift_top, ← Set.range_comp]
      rfl
  have hw' : ρ' w ≠ 0 := by
    intro h0
    have h1 : ℓ (fun k => ρ k w) = 0 := congrArg Subtype.val h0
    rw [hℓ.2] at h1
    obtain ⟨k, w532320⟩ := h1.exists
    exact (hk k).2.2.1 w532320
  have hfin := (hD K Ω₁ w951282 ρ' w728969 hw').1
  have w203289 : ∀ b : B, IsAlgebraic K⟮ℓ fun k => ρ k u⟯ (ℓ fun k => ρ k b) := by
    intro b
    have : Algebra.IsAlgebraic K⟮ρ' u⟯ Ω₁ := Algebra.IsAlgebraic.of_finite _ _
    have h1 : IsAlgebraic K⟮ρ' u⟯ (ρ' b) := Algebra.IsAlgebraic.isAlgebraic _
    rw [isAlgebraic_iff_isIntegral] at h1 ⊢
    have hsub : ∀ y : K⟮ρ' u⟯, ((y : Ω₁) : Ω) ∈ K⟮ℓ fun k => ρ k u⟯ := by
      intro y
      have := (mem_lift (y : Ω₁)).mpr y.2
      rw [lift_adjoin_simple] at this
      exact this
    exact IsIntegral.map_of_comp_eq
      { toFun := fun y => ⟨((y : Ω₁) : Ω), hsub y⟩, map_one' := rfl,
        map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
      Ω₁.val.toRingHom (RingHom.ext fun _ => rfl) h1
  obtain ⟨s, hs⟩ := w601808.out
  let w774495 : Fin s.card → B := fun i => (s.equivFin.symm i : B)
  have hbg : Algebra.adjoin A (Set.range w774495) = ⊤ := by
    have : Set.range w774495 = ↑s := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact (s.equivFin.symm i).2
      · intro hy
        exact ⟨s.equivFin ⟨y, hy⟩, by simp [w774495]⟩
    rw [this]
    exact hs
  have w821773 := w001086 𝒰 E L K Ω e ℓ he hℓ hc (fun k => ρ k u) N s.card (fun i k => ρ k (w774495 i))
    (fun k => ⟨hut k, (hud k).1, (hud k).2, w874713 (hk k).2.1 hbg⟩)
    (fun i => w203289 (w774495 i))
  have w221389 := w001086 𝒰 E L K Ω e ℓ he hℓ hc x n 2 z
    (fun k => ⟨hxt k, (hxd k).1, (hxd k).2, (hk k).2.2.2.1⟩) w935463
  refine ⟨⟨j₀, w264226⟩, le_antisymm ?_ ?_⟩
  · rw [adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    have hle : K⟮ℓ x⟯ ⊔ adjoin K (Set.range fun i => ℓ (z i)) ≤
        adjoin K (Set.range fun i => ℓ (z i)) := by
      refine sup_le ?_ le_rfl
      rw [adjoin_simple_le_iff, hxz]
      exact subset_adjoin K _ ⟨j₀, rfl⟩
    exact hle (w221389 _ (w058293 hXY (w203289 b)))
  · rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hle : K⟮ℓ fun k => ρ k u⟯ ⊔ adjoin K (Set.range fun i => ℓ fun k => ρ k (w774495 i)) ≤
        adjoin K (Set.range fun b => ℓ fun k => ρ k b) := by
      refine sup_le ?_ ?_
      · rw [adjoin_simple_le_iff]
        exact subset_adjoin K _ ⟨u, rfl⟩
      · rw [adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact subset_adjoin K _ ⟨w774495 i, rfl⟩
    exact hle (w821773 _ (w058293 hYX (w935463 i)))

end w439130.w285463.v861911
