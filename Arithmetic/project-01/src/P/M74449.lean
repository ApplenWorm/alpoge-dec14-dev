module

public import P.M69096

@[expose] public section

noncomputable section

namespace w439130.v875870

open IsLocalRing

namespace w144540

theorem w752483 {A B ι κ : Type} [CommRing A] [CommRing B] (φ : A →+* B) (d : ι → Derivation ℤ A A)
    (δ : ι → Derivation ℤ B B) (hδ : ∀ l a, δ l (φ a) = φ (d l a)) (c : κ → ι) (L : List κ) (h : A) :
    φ (w761390 d (L.map c) h) = w761390 (δ ∘ c) L (φ h) := by
  induction L with
  | nil => simp [w761390]
  | cons i L ih =>
    simp only [w761390, List.map_cons, List.foldr_cons, Function.comp_apply] at ih ⊢
    rw [← ih, hδ]

theorem w040661 {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (φ : A →+* B) (d : Fin n → Derivation ℤ A A)
    (δ : Fin n → Derivation ℤ B B) (hδ : ∀ l a, δ l (φ a) = φ (d l a)) (p : Fin n → A) :
    φ (v511422 d p) = v511422 δ fun i => φ (p i) := by
  simp only [v511422, RingHom.map_det]
  congr 1
  ext i j
  simp [hδ]

def w050890 {r n : ℕ} (l : Fin r ↪ Fin n) : Fin r ⊕ {i // i ∉ Set.range l} ≃ Fin n :=
  haveI := Classical.decPred (· ∈ Set.range l)
  (Equiv.sumCongr (Equiv.ofInjective l l.injective) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range l))

@[simp] theorem w360376 {r n : ℕ} (l : Fin r ↪ Fin n) (m : Fin r) : w050890 l (Sum.inl m) = l m := by
  simp [w050890]

@[simp] theorem w676991 {r n : ℕ} (l : Fin r ↪ Fin n) (c : {i // i ∉ Set.range l}) :
    w050890 l (Sum.inr c) = c.1 := by
  simp [w050890]

theorem w232069 {B : Type} [CommRing B] {r n : ℕ} (l : Fin r ↪ Fin n) (δ : Fin n → Derivation ℤ B B)
    (u : Fin n → B) (g : Fin r → B) (hu : ∀ m, u (l m) = g m)
    (hw : ∀ i, i ∉ Set.range l → ∀ j, δ j (u i) = if i = j then 1 else 0) : v511422 δ u = v511422 (δ ∘ l) g := by
  unfold v511422
  rw [← Matrix.det_submatrix_equiv_self (w050890 l)]
  have w150941 : (Matrix.of fun i j => δ j (u i)).submatrix (w050890 l) (w050890 l) =
      Matrix.fromBlocks (Matrix.of fun m m' => (δ ∘ l) m' (g m)) (Matrix.of fun m c => δ c.1 (g m)) 0 1 := by
    ext (s | s) (t | t)
    · simp [hu]
    · simp [hu]
    · have w713276 : s.1 ≠ l t := fun h => s.2 ⟨t, h.symm⟩
      simp [hw s.1 s.2, w713276]
    · simp [hw s.1 s.2, Matrix.one_apply, Subtype.ext_iff]
  rw [w150941, Matrix.det_fromBlocks_zero₂₁]
  simp

end w144540

open w144540 in
theorem w167469 : w144540 := by
  intro hB hS hC hV hP A K _ _ _ ρ O n d y p h hdom hy hp w083319 w178376 hN
  obtain ⟨R, _, _, _, _, w947021, w387345, hmax, r, z, hz, w812489⟩ := hN
  let B := AdicCompletion (maximalIdeal R) R
  let _ : Algebra ℤ B := Ring.toIntAlgebra B
  let φ : A →+* B := algebraMap A B
  have hφ : ∀ a, φ a = algebraMap R B (algebraMap A R a) := fun a => IsScalarTower.algebraMap_apply A R B a
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin n → Derivation ℤ B B, ∀ l a, δ l (φ a) = φ (d l a) := by
    choose w381662 w899938 using fun l => hS A R (d l)
    choose w212861 w887109 using fun l => hC R (maximalIdeal R) (w381662 l)
    exact ⟨w212861, fun l a => by rw [hφ, hφ, ← w899938]; exact w887109 l _⟩
  have : Module.Flat A B := Module.Flat.trans A R B
  have : IsLocalHom φ := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have h1 : algebraMap A R a ∈ maximalIdeal R :=
      hmax ▸ Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).2 hna)
    rw [hφ] at ha
    exact (IsLocalRing.mem_maximalIdeal _).1 h1 (isUnit_of_map_unit _ _ ha)
  obtain ⟨F, _, O', ι, ρ', hcomm, w684318, hcomap⟩ := hV A B K ρ O hdom
  have w694965 : ∀ a, ρ' (φ a) = ι (ρ a) := fun a => RingHom.congr_fun hcomm a
  have w477261 : Ideal.span (Set.range fun i => φ (p i)) = maximalIdeal B := by
    have w172686 : Ideal.map φ (maximalIdeal A) = maximalIdeal B := by
      rw [AdicCompletion.maximalIdeal_eq_map, ← congrArg (Ideal.map (algebraMap R B)) hmax, Ideal.map_map,
        ← IsScalarTower.algebraMap_eq]
    rw [← w172686, ← hp, Ideal.map_span, ← Set.range_comp]
    rfl
  have hunit : IsUnit (v511422 δ fun i => φ (p i)) := by
    have := w083319.map φ
    rwa [w040661 φ d δ hδ] at this
  obtain ⟨l, hl⟩ := hP B n r δ (fun i => φ (p i)) z w477261 hunit hz
  let v := O'.valuation.comap ρ'
  have w240173 : Associated (φ h) (∏ i, z i) := by rw [hφ]; exact w812489
  have hv1 : ∀ a, v a ≤ 1 := fun a => (O'.valuation_le_one_iff _).2 (w684318.1 a)
  have hz' : ∀ i, v (z i) ≠ 0 ∧ v (z i) < 1 := by
    intro i
    refine ⟨?_, w684318.2 (z i) (hz.1 i)⟩
    obtain ⟨w, hw⟩ := w240173
    have w728137 : ρ' (∏ i, z i) ≠ 0 := by
      rw [← hw, map_mul, w694965]
      exact mul_ne_zero ((map_ne_zero ι).2 w178376) ((w.isUnit.map ρ').ne_zero)
    rw [map_prod, Finset.prod_ne_zero_iff] at w728137
    exact (Valuation.ne_zero_iff O'.valuation).2 (w728137 i (Finset.mem_univ i))
  obtain ⟨w046264, hlen, w713276, hineq⟩ := hB B O'.ValueGroup v r (δ ∘ l) z (φ h) hv1 hz' hl w240173
  let u : Fin n → A := fun i => Sum.elim (fun m => w761390 d ((w046264 m).map l) h) (fun c => y c.1)
    ((w050890 l).symm i)
  have hul : ∀ m, u (l m) = w761390 d ((w046264 m).map l) h := by
    intro m
    simp only [u, ← w360376 l m, Equiv.symm_apply_apply, Sum.elim_inl]
  have huc : ∀ c : {i // i ∉ Set.range l}, u c.1 = y c.1 := by
    intro c
    simp only [u, ← w676991 l c, Equiv.symm_apply_apply, Sum.elim_inr]
  have w513829 : φ (v511422 d u) = v511422 (δ ∘ l) fun m => w761390 (δ ∘ l) (w046264 m) (φ h) := by
    rw [w040661 φ d δ hδ]
    refine w232069 l δ _ _ (fun m => by rw [hul, w752483 φ d δ hδ]) ?_
    intro i hi j
    rw [show i = (⟨i, hi⟩ : {i // i ∉ Set.range l}).1 from rfl, huc, hδ, hy]
    split_ifs <;> simp
  have hrn : r ≤ n := by simpa using Fintype.card_le_of_embedding l
  refine ⟨u, fun i => ?_, fun h0 => w713276 ?_, ?_⟩
  · rcases hs : (w050890 l).symm i with m | c
    · exact Or.inr ⟨(w046264 m).map l, by simpa using (hlen m).trans_le hrn, by simp [u, hs]⟩
    · exact Or.inl ⟨c.1, by simp [u, hs]⟩
  · change O'.valuation (ρ' _) = 0
    rw [← w513829, w694965, h0, map_zero, map_zero]
  · have hequiv : (O'.valuation.comap ι).IsEquiv O.valuation :=
      Valuation.isEquiv_of_val_le_one fun x => by
        rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
          ValuationSubring.valuation_le_one_iff, ← hcomap, ValuationSubring.mem_comap]
    rw [← map_prod O.valuation, ← map_prod ρ, ← map_mul O.valuation, ← map_mul ρ]
    refine (hequiv _ _).1 ?_
    simp only [Valuation.comap_apply, map_mul, ← w694965, w513829]
    change v (φ (∏ i, u i)) ≤ v (φ h) * v (v511422 (δ ∘ l) fun m => w761390 (δ ∘ l) (w046264 m) (φ h))
    rw [map_prod, map_prod, ← (w050890 l).prod_comp, Fintype.prod_sum_type]
    simp only [w360376, w676991, hul, huc, w752483 φ d δ hδ]
    calc _ ≤ ∏ m, v (w761390 (δ ∘ l) (w046264 m) (φ h)) :=
          mul_le_of_le_one_right' (Finset.prod_le_one fun c _ => hv1 _)
      _ ≤ _ := hineq

end w439130.v875870
