import P.M65949
import P.M82773
set_option autoImplicit false

namespace w858682.Val
open Polynomial w740347.w307492 IntermediateField TensorProduct
noncomputable section
variable {k L Ω : Type} [Field k] [Field L] [Algebra k L] [Field Ω]

theorem ext {M : Type} [Field M] [Algebra Ω M] (W : ValuationSubring Ω) : ∃ W' : ValuationSubring M, W'.comap (algebraMap Ω M) = W :=
  (w955610.w776436 W (Empty.elim : Empty → M) (algebraicIndependent_empty_type_iff.2 (algebraMap Ω M).injective)).imp fun _ h => h.1
theorem w682756 {K : Type} [Field K] (f : K →+* L) (g : K →+* Ω) : ∃ (M : Type) (_ : Field M) (i : L →+* M) (j : Ω →+* M), ∀ a, i (f a) = j (g a) := by
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  obtain ⟨m, h⟩ := Ideal.exists_maximal (L ⊗[K] Ω)
  exact ⟨_, Ideal.Quotient.field m, (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom,
    (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom, fun a => congrArg (Ideal.Quotient.mk m)
      (Algebra.TensorProduct.tmul_one_eq_one_tmul a)⟩
theorem w660219 (F : IntermediateField k L) {z : L} (t : Transcendental F z) (W : ValuationSubring Ω) (φ : L →+* Ω) {ρ : Ω} (r : ρ ≠ 0) :
    ∃ (M : Type) (_ : Field M) (W' : ValuationSubring M) (j : Ω →+* M) (ψ : L →+* M), W'.comap j = W ∧
      ∀ b ∈ F, ψ b = j (φ b) ∧ W'.valuation (ψ (z + b)) = max (W'.valuation (j ρ)) (W'.valuation (ψ b)) := by
  obtain ⟨N, _, _, T, hT⟩ : ∃ (N : Type) (_ : Field N) (_ : Algebra Ω N) (T : N), Transcendental Ω T :=
    ⟨RatFunc Ω, _, _, _, RatFunc.transcendental_X⟩
  obtain ⟨U, u⟩ := ext (M := N) W
  obtain ⟨V, v1, ⟨-, v2⟩, v3⟩ := w290733 U hT
  have t' : Transcendental Ω (T * algebraMap Ω N ρ) := fun a => hT (by simpa [r] using a.mul (isAlgebraic_algebraMap ρ⁻¹))
  obtain ⟨M, _, i, j, e⟩ := w682756 (IsFractionRing.lift (K := FractionRing F[X]) (g := (aeval z : F[X] →ₐ[F] L).toRingHom)
    (transcendental_iff_injective.1 t))
    (IsFractionRing.lift (g := (aeval (T * algebraMap Ω N ρ) : Polynomial Ω →ₐ[Ω] N).toRingHom.comp (mapRingHom (φ.comp (algebraMap F L))))
      ((transcendental_iff_injective.1 t').comp (map_injective _ (RingHom.injective _))))
  replace e := fun p : F[X] => e (algebraMap _ _ p)
  simp only [IsFractionRing.lift_algebraMap] at e
  let _ := j.toAlgebra
  obtain ⟨W', w⟩ := ext (M := M) V
  replace w : W'.comap j = V := w
  subst w
  have e1 : ∀ b ∈ F, i b = j (algebraMap Ω N (φ b)) := fun b m => by simpa using e (C ⟨b, m⟩)
  have e2 : i z = j (T * algebraMap Ω N ρ) := by simpa using e X
  have w694113 : W'.valuation (j T) ≤ 1 := (W'.valuation_le_one_iff _).2 (((W'.comap j).valuation_le_one_iff T).1 v3.le)
  refine ⟨M, _, W', j.comp (algebraMap Ω N), i, u ▸ SetLike.ext fun a => by simpa using v1 a 1, fun b m => ⟨e1 b m, le_antisymm ?_ ?_⟩⟩
  · rw [map_add, e2, map_mul]
    exact (W'.valuation.map_add _ _).trans (max_le_max_right _ ((map_mul _ _ _).trans_le (mul_le_of_le_one_left' w694113)))
  rw [map_add, e2, e1 b m, ← map_add]
  have q := fun n => (v888293 W' j _ _).1 (v2 (X * C ρ + C (φ b)) n)
  simp only [map_add (aeval T), map_mul (aeval T), aeval_C, aeval_X] at q
  exact max_le ((congrArg _ (by simp)).trans_le (q 1)) ((congrArg _ (by simp)).trans_le (q 0))
theorem w795168 (σ : L ≃ₐ[k] L) {s : Set L} (h : ∀ a ∈ s, σ a = a) {c : L} (a : IsAlgebraic (adjoin k s) c) : IsAlgebraic (adjoin k s) (σ c) :=
  a.ringHom_of_comp_eq (RingHom.id _) (σ : L →+* L) (RingHom.injective _) (RingHom.ext fun b => (adjoin_induction k (p := fun x _ => σ x = x) h
    σ.commutes (fun _ _ _ _ a b => by rw [map_add, a, b]) (fun _ _ a => by rw [map_inv₀, a]) (fun _ _ _ _ a b => by rw [map_mul, a, b]) b.2).symm)
theorem w691908.v784864 {τ : Type} {y : τ → L} {g : ℕ} {a : L} (h : w691908 k g y a) (i : AlgebraicIndependent k y) : IsAlgebraic (adjoin k (Set.range y)) a :=
  by_contra fun n => h.elim fun P p => p.1 (algebraicIndependent_iff.1
    (AlgebraicIndependent.option_iff.2 ⟨i, transcendental_adjoin_iff.1 n⟩) P p.2.2)
def w236842 (al : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, g => w582664 al g * w236842 al n (w582664 al g) + (w582664 al g + w236842 al n (w582664 al g))

theorem w500014 [IsAlgClosed L] {al : ℕ → ℕ} (H : w123946 k L al) (n : ℕ) : ∀ (y : Fin n → L) (g : ℕ) (A : Finset L), AlgebraicIndependent k y →
    n + A.card ≤ g → (∀ a ∈ A, w691908 k g y a) → ∃ Z : Finset (Fin n → L), Z.card ≤ w236842 al n g ∧
      (∀ z ∈ Z, ∀ j, z j ≠ 0 ∧ w691908 k (w236842 al n g) (fun i : Set.Iio j => y i) (y j - z j)) ∧ ∀ O : ValuationSubring L, ∃ z ∈ Z,
        ∃ (Ω : Type) (_ : Field Ω) (W : ValuationSubring Ω) (e φ : L →+* Ω), W.comap e = O ∧ (∀ c, φ (algebraMap k L c) = e (algebraMap k L c)) ∧
          (∀ a ∈ A, W.valuation (φ a) = W.valuation (e a)) ∧
          ∀ j c, IsAlgebraic (adjoin k (y '' Set.Iio j)) c → W.valuation (e (z j)) ≤ W.valuation (φ (y j - c)) := by
  classical
  induction n with
  | zero => exact fun y _ _ _ _ _ => ⟨{y}, le_rfl, fun _ _ j => j.elim0, fun O => ⟨y, by simp, L, _, O, .id L, .id L, rfl, fun _ => rfl,
      fun _ _ => rfl, fun j => j.elim0⟩⟩
  | succ n ih =>
    intro Y g A hY c a
    obtain ⟨y, x, rfl⟩ : ∃ (y : Fin n → L) (x : L), Y = Fin.snoc y x := ⟨_, _, (Fin.snoc_init_self Y).symm⟩
    have q : ∀ j, (finSuccEquivLast j).elim x y = (Fin.snoc y x : Fin (n + 1) → L) j := fun j => by cases j using Fin.lastCases <;> simp
    have h : AlgebraicIndependent k fun o : Option (Fin n) => o.elim x y := (algebraicIndependent_equiv' finSuccEquivLast (funext q)).1 hY
    obtain ⟨hy, hx⟩ := AlgebraicIndependent.option_iff.1 h
    obtain ⟨S, A', s0, w537118, w032096, w141433, w456038⟩ := w441847 H h A (by simpa using c) fun b m => (a b m).w876644 finSuccEquivLast.injective q
    rw [Fintype.card_fin] at w032096
    obtain ⟨Z, w617143, w020316, w209388⟩ := ih y _ A' hy w032096 w141433
    obtain ⟨F, hF, w370229⟩ : ∃ F : IntermediateField k L, (∀ b, b ∈ F ↔ IsAlgebraic (adjoin k (Set.range y)) b) ∧ Transcendental F x :=
      ⟨(algebraicClosure _ L).restrictScalars k, fun _ => mem_algebraicClosure_iff, (transcendental_adjoin_iff.2 hx).algebraicClosure⟩
    have w020604 : ∀ b ∈ A', b ∈ F := fun b m => (hF b).2 ((w141433 b m).v784864 hy)
    have w317680 : ∀ c ∈ S, Transcendental F (x - c) := fun c m t => w370229 (by simpa using t.add (isAlgebraic_algebraMap (⟨c, w020604 c (w537118 m)⟩ : F)))
    have z0 : ∀ c ∈ S, x - c ≠ 0 := fun c m e => w317680 c m (e ▸ isAlgebraic_zero)
    have up : ∀ (s : Set (Fin n)) b, IsAlgebraic (adjoin k (y '' s)) b → b ∈ F := fun s b m => (hF b).2 (m.ringHom_of_comp_eq
      (inclusion (adjoin.mono _ _ _ (Set.image_subset_range _ _))).toRingHom (RingHom.id L) (RingHom.injective _) rfl)
    have w674330 : ∀ j : Fin n, (Fin.snoc y x : Fin (n + 1) → L) '' Set.Iio j.castSucc = y '' Set.Iio j := fun j => by
      rw [← Fin.image_castSucc_Iio, Set.image_image]; simp
    have w399631 : (Fin.snoc y x : Fin (n + 1) → L) '' Set.Iio (Fin.last n) = y '' Set.univ := by
      ext; simp [Fin.exists_fin_succ', Fin.castSucc_lt_last]
    refine ⟨Finset.image₂ (fun c z => Fin.snoc z (x - c)) S Z, (Finset.card_image₂_le _ _ _).trans (le_add_right (Nat.mul_le_mul
      ((Finset.card_le_card w537118).trans (le_add_self.trans w032096)) w617143)), fun z m₀ j => ?_, fun O => ?_⟩
    · obtain ⟨c, m, z, m', rfl⟩ := Finset.mem_image₂.1 m₀
      cases j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, sub_sub_cancel]
        exact ⟨z0 c m, ((w141433 c (w537118 m)).w876644 (f := fun t => ⟨t.castSucc, t.castSucc_lt_last⟩)
          (fun _ _ e => Fin.castSucc_injective _ (congrArg Subtype.val e)) (by simp)).mono (le_add_left le_self_add)⟩
      | cast j =>
        simp only [Fin.snoc_castSucc]
        exact ⟨(w020316 z m' j).1, ((w020316 z m' j).2.w876644 (f := fun t => ⟨t.1.castSucc, Fin.castSucc_lt_castSucc_iff.2 t.2⟩)
          (fun _ _ e => Subtype.ext (Fin.castSucc_injective _ (congrArg Subtype.val e))) (by simp)).mono (le_add_left le_add_self)⟩
    obtain ⟨c, cS, w962180⟩ := S.exists_min_image (fun r => O.valuation (x - r)) ⟨0, s0⟩
    obtain ⟨z, m, Ω, _, W, e, φ, rfl, w247127, w187560, w850106⟩ := w209388 O
    obtain ⟨M, _, W', j, ψ, rfl, w392929⟩ := w660219 F (w317680 c cS) W φ ((_root_.map_ne_zero e).2 (z0 c cS))
    simp only [le_antisymm_iff (a := ValuationSubring.valuation _ _), v888293] at w962180 w187560 w850106
    have w705478 : ∀ r ∈ F, W'.valuation (ψ (x - r)) = max (W'.valuation (j (e (x - c)))) (W'.valuation (ψ (c - r))) := fun r m => by
      simpa only [sub_add_sub_cancel] using (w392929 _ (sub_mem (w020604 c (w537118 cS)) m)).2
    obtain ⟨σ, ⟨σ1, σ2⟩, σ3⟩ := w456038 _ (W'.valuation.comap (j.comp e)) (W'.valuation.comap ψ) c cS w962180 (fun b m =>
      (congrArg W'.valuation (w392929 b (w020604 b m)).1).trans (le_antisymm (w187560 b m).1 (w187560 b m).2)) fun r m => w705478 r (w020604 r (w537118 m))
    refine ⟨_, Finset.mem_image₂_of_mem cS m, M, _, W', j.comp e, ψ.comp σ, rfl, fun c => (congrArg ψ (σ.commutes c)).trans
      ((w392929 _ (F.algebraMap_mem c)).1.trans (congrArg j (w247127 c))), σ3, fun i d t => ?_⟩
    rw [RingHom.comp_apply ψ, RingHom.coe_coe, map_sub σ]
    cases i using Fin.lastCases with
    | last =>
      rw [w399631] at t
      rw [Fin.snoc_last, Fin.snoc_last, σ1, w705478 _ (up _ _ (w795168 σ (Set.forall_mem_image.2 fun i _ => σ2 i) t))]
      exact le_max_left _ _
    | cast i =>
      rw [w674330] at t
      replace t := w795168 σ (Set.forall_mem_image.2 fun i _ => σ2 i) t
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, σ2, (w392929 _ (sub_mem ((hF (y i)).2 (isAlgebraic_algebraMap
        (⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : adjoin k (Set.range y)))) (up _ _ t))).1]
      exact w850106 i _ t

end
end w858682.Val
