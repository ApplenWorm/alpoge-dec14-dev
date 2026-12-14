import P.M83199

noncomputable section

open NumberField
open scoped LaurentSeries

namespace w439130.w705092.w151119
open w541206 w541206.v476208

private theorem w811699 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}
    (C : w569116 R g) (φ : R →+* R') (ψ : R' →+* R'') : C.map (ψ.comp φ) = (C.map φ).map ψ := by
  simp only [w569116.map]
  congr 1

private def v942309 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : Subring F where
  carrier := {a | w a ≤ 1}
  mul_mem' {a b} ha hb := by
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    change w (a * b) ≤ 1
    rw [map_mul]
    nlinarith [apply_nonneg w a, apply_nonneg w b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (w.add_le a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by
    change w (-a) ≤ 1
    rw [map_neg_eq_map]
    exact ha

private theorem w399461 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a : v942309 w)
    (ha : w (a : F) = 1) : IsUnit a := by
  have h0 : (a : F) ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact zero_ne_one ha
  have hinv : (a : F)⁻¹ ∈ v942309 w := by
    change w (a : F)⁻¹ ≤ 1
    rw [map_inv₀, ha, inv_one]
  have h : a * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  exact ⟨⟨a, ⟨_, hinv⟩, h, (mul_comm _ _).trans h⟩, rfl⟩

theorem w527957 : w096046 := by
  intro cells w150752 F _ _ g A hg hA
  obtain ⟨C, Φ, w553929, -, w177481, w742565, hΦ, hAC, -⟩ := cells.w513182 F g A hg hA
  set T : Set F := insert ((small g : F)⁻¹) ((fun p : ℕ × ℤ => C.c p.1 p.2) '' (w740608 g : Set (ℕ × ℤ)))
    with hT
  set S : Subring F := Subring.closure T with hS
  have w419358 : (small g : F) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have w485414 : IsUnit (small g : S) := by
    have hmem : (small g : F)⁻¹ ∈ S := Subring.subset_closure (Set.mem_insert _ _)
    have h : (small g : S) * ⟨_, hmem⟩ = 1 := Subtype.ext (by simp [w419358])
    exact ⟨⟨_, ⟨_, hmem⟩, h, (mul_comm _ _).trans h⟩, rfl⟩
  have hcoeff : ∀ j w, C.c j w ∈ S :=
    (cells.w930249.generate F S g C hg w485414 w553929).2 w177481
      (fun p hp => Subring.subset_closure (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩))
  obtain ⟨C₀, w841912, w005335, -, -⟩ := (cells.w930249.w814691 F g C w553929).2.2.2.2.2.2 S S.subtype
    Subtype.val_injective (fun j w => ⟨⟨_, hcoeff j w⟩, rfl⟩)
  obtain ⟨r, δ, hδ⟩ := cells.w977282 S g C₀ hg w485414 w841912
  obtain ⟨l, hl⟩ : ∃ l, ((δ l : S) : F) ≠ 0 := by
    let ρ := algebraMap F (AlgebraicClosure F)
    have hic : IsIntegrallyClosed (C.map ρ).ring := (w742565 _ ρ).mp ⟨(), by simp⟩
    have h := hδ (AlgebraicClosure F) (ρ.comp S.subtype)
    rw [w811699, w005335] at h
    obtain ⟨l, hl⟩ := h.mpr hic
    refine ⟨l, fun h0 => hl ?_⟩
    simp [h0]
  set Z : Set F := ({(small g : F), ((δ l : S) : F)} ∪
    (fun p : ℕ × ℤ => C.c p.1 p.2) '' (w740608 g : Set (ℕ × ℤ))) \ {0} with w512847
  have w793715 : Z.Finite :=
    ((Set.toFinite _).union ((w740608 g).finite_toSet.image _)).subset Set.sdiff_subset
  refine (w793715.biUnion fun x hx => FinitePlace.hasFiniteMulSupport (K := F) hx.2).subset ?_
  intro w hw
  by_contra hout
  apply hw
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hout
  have w313712 : ∀ x : F, x ≠ 0 → (x = (small g : F) ∨ x = ((δ l : S) : F) ∨
      x ∈ (fun p : ℕ × ℤ => C.c p.1 p.2) '' (w740608 g : Set (ℕ × ℤ))) → w x = 1 := by
    intro x hx0 hx
    refine hout x ⟨?_, hx0⟩
    rcases hx with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have w628883 : w (small g : F) = 1 := w313712 _ w419358 (Or.inl rfl)
  have w780382 : w ((δ l : S) : F) = 1 := w313712 _ hl (Or.inr (Or.inl rfl))
  have w799368 : S ≤ v942309 w := by
    rw [hS, Subring.closure_le]
    rintro x (rfl | ⟨p, hp, rfl⟩)
    · change w (small g : F)⁻¹ ≤ 1
      rw [map_inv₀, w628883, inv_one]
    · change w (C.c p.1 p.2) ≤ 1
      by_cases h0 : C.c p.1 p.2 = 0
      · simp [h0]
      · exact (w313712 _ h0 (Or.inr (Or.inr ⟨p, hp, rfl⟩))).le
  set ι := Subring.inclusion w799368 with hι
  have hsub : (v942309 w).subtype.comp ι = S.subtype := by
    ext x
    rfl
  have hD := (cells.w930249.w814691 S g C₀ w841912).2.2.2.2.2.1 (v942309 w) ι
  refine w150752 F g A w (v942309 w) (C₀.map ι) 1 Φ hg (fun a => Iff.rfl) w628883 hD.1 ?_ hΦ ?_
  · intro L _ _ ρ
    constructor
    · intro _
      have h := hδ L (ρ.comp ι)
      rw [w811699] at h
      refine h.mp ⟨l, ?_⟩
      exact (w399461 w (ι (δ l)) w780382).map ρ |>.ne_zero
    · intro _
      exact ⟨(), by simp⟩
  · rw [← w811699, hsub, w005335, hAC]

end w439130.w705092.w151119
