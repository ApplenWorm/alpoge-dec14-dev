import P.M28944
import P.M97902

namespace w439130.w680124
open NumberField Module MvPolynomial w439130.V w439130.V.w618655 w439130.V.w052580

def w937632 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : w475708 k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n : ℕ) (T : Fin n → Fin (V.M + 1)),
    let w := w223371 V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M ≤ g → AlgebraicIndependent ℚ t → (∀ o, w854558 g t (w o)) →
      w776944 k V.v777681 n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.w884527 x →
        x b = 0 ∨ (w536890 (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w692478 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : w475708 k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n : ℕ) (T : Fin n → Fin (V.M + 1)),
    let w := w223371 V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M ≤ g → AlgebraicIndependent ℚ t → (∀ o, w854558 g t (w o)) →
      w776944 k V.v777681 n → 0 < n →
      ∀ d D : ℕ, ∃ (Ψ : MvPolynomial (Fin (V.M + 1)) ℤ) (e : ℕ), Ψ.IsHomogeneous e ∧
        w618655.v992012 (2 ^ (G g + 3) ^ (g + 2) + 2 ^ (20 * (d + 1) ^ 2 * (G (g + d) * (Nat.log 2 D + 2) + 1))) Ψ ∧
        MvPolynomial.map (Int.castRingHom k) Ψ ∉ V.ideal ∧
        ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F ≤ d → (discr F).natAbs ≤ D →
          ∀ x : Fin (V.M + 1) → F, V.w884527 x → aeval x Ψ = 0

namespace w161533

theorem w867373 (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] :
    ∃ e : Ω[K⁄k] ≃ₗ[K] Ω[K⁄ℚ], ∀ z, e (KaehlerDifferential.D k K z) = KaehlerDifferential.D ℚ K z := by
  have : Algebra.FormallyUnramified ℚ k := .of_isSeparable _ _
  have inj : Function.Injective (KaehlerDifferential.map ℚ k K K) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨c, rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map ℚ k K a).1 ha
    rw [Subsingleton.elim c 0, map_zero]
  refine ⟨(LinearEquiv.ofBijective _ ⟨inj, KaehlerDifferential.map_surjective ℚ k K⟩).symm, fun z => ?_⟩
  rw [LinearEquiv.symm_apply_eq]
  exact (KaehlerDifferential.map_D ℚ k K K z).symm

theorem w817652 (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n m : ℕ) :
    ∃ Φ : w187923 k K n m →ₗ[K] w187923 ℚ K n m, Function.Injective Φ ∧ ∀ z : Fin m → Fin n → K,
      Φ (PiTensorProduct.tprod K fun a => w172914 k n (z a)) = PiTensorProduct.tprod K fun a => w172914 ℚ n (z a) := by
  obtain ⟨e, he⟩ := w867373 k K
  refine ⟨PiTensorProduct.map fun _ => exteriorPower.map n e.toLinearMap, ?_, fun z => ?_⟩
  · refine Function.LeftInverse.injective
      (g := PiTensorProduct.map fun _ => exteriorPower.map n e.symm.toLinearMap) fun a => ?_
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    simp only [← exteriorPower.map_comp, LinearEquiv.symm_comp, exteriorPower.map_id, PiTensorProduct.map_id,
      LinearMap.id_apply]
  · rw [PiTensorProduct.map_tprod]
    refine congrArg _ (funext fun a => ?_)
    rw [w172914, w172914, exteriorPower.map_apply_ιMulti]
    exact congrArg _ (funext fun i => he _)

theorem w865841 (k : Type) {K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]
    {n : ℕ} {O : ValuationSubring K} (h : w556954 ℚ n O) : w556954 k n O := by
  obtain ⟨hQ, hO, z, hz, hunit⟩ := h
  let S : Subalgebra ℚ k := { O.toSubring.comap (algebraMap k K) with
    algebraMap_mem' := fun q => by
      have := hQ q
      rwa [IsScalarTower.algebraMap_apply ℚ k K] at this }
  have hk : ∀ a : k, algebraMap k K a ∈ O := fun a => by
    rcases O.mem_or_inv_mem (algebraMap k K a) with h | h
    · exact h
    · rw [← map_inv₀] at h
      have := S.inv_mem_of_algebraic (x := ⟨a⁻¹, h⟩) (Algebra.IsAlgebraic.isAlgebraic _)
      have ha : a ∈ S := by simpa using this
      exact ha
  have hmem : ∀ P : MvPolynomial (Fin (n - 1)) k, aeval z P ∈ O := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => rw [aeval_C]; exact hk a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz i)
  refine ⟨hk, hO, z, hz, fun P hP => ?_⟩
  obtain ⟨Q, w307765, R, hR⟩ := MvPolynomial.exists_dvd_map_of_isAlgebraic (R := ℚ) hP
  have h1 := hunit Q w307765
  rw [← MvPolynomial.aeval_map_algebraMap k, hR, map_mul, map_mul] at h1
  refine le_antisymm ((O.valuation_le_one_iff _).2 (hmem P)) (h1.ge.trans ?_)
  exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hmem R))

theorem w718380 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] {n : ℕ}
    (h : w776944 k K n) : w776944 ℚ K n := by
  obtain ⟨⟨s, hs⟩, m, ω, ⟨h0, g, hg, hω⟩, hreg⟩ := h
  obtain ⟨Φ, inj, hΦ⟩ := w817652 k K n m
  refine ⟨⟨s, (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).2 hs⟩, m, fun i => Φ (ω i),
    ⟨fun h => h0 (inj (h.trans (map_zero Φ).symm)), g, hg.restrictScalars (algebraMap ℚ k).injective,
      fun i => (congrArg Φ (hω i)).trans (map_smul Φ _ _)⟩, fun i O hO => ?_⟩
  obtain ⟨t, c, z, hc, hz, hs⟩ := hreg i O (w865841 k hO)
  refine ⟨t, c, z, hc, hz, ?_⟩
  simp only [hs, map_sum, map_smul, hΦ]

theorem w374898 {k : Type} [Field k] (θ : k) {M : ℕ} (b : Fin (M + 1))
    (f : MvPolynomial (Option (Fin (M + 1))) ℤ) : ∃ (Q : MvPolynomial (Fin (M + 1)) k) (e : ℕ),
      ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (M + 1) → L), x b ≠ 0 → aeval x Q =
        x b ^ e * aeval (fun o : Option (Fin (M + 1)) => o.elim (algebraMap k L θ) fun i => x i / x b) f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨C (a : k), 0, fun L _ _ x _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨P, e, hP⟩ := hp
    obtain ⟨Q, e', hQ⟩ := hq
    refine ⟨X b ^ e' * P + X b ^ e * Q, e + e', fun L _ _ x hx => ?_⟩
    simp only [map_add, map_mul, map_pow, aeval_X, hP L x hx, hQ L x hx]
    ring
  | mul_X p o hp =>
    obtain ⟨P, e, hP⟩ := hp
    cases o with
    | none =>
      refine ⟨P * C θ, e, fun L _ _ x hx => ?_⟩
      simp only [map_mul, aeval_X, aeval_C, hP L x hx, Option.elim_none, mul_assoc]
    | some i =>
      refine ⟨P * X i, e + 1, fun L _ _ x hx => ?_⟩
      simp only [map_mul, aeval_X, hP L x hx, Option.elim_some]
      field_simp
      ring

theorem w867504 {k : Type} [Field k] (V : w475708 k) {j : Fin (V.M + 1)} (hj : X j ∉ V.ideal) :
    V.v724479 j ≠ 0 := fun h0 => hj ((w534333.w484235.v583550 V (X j)).2 (by rw [aeval_X]; exact h0))

theorem w574982 {τ K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) (w : τ → K) :
    w440010 w fun o => φ (w o) := fun f hf =>
  (comp_aeval_apply w φ.toIntAlgHom f).symm.trans (by rw [hf, map_zero])

theorem w312409 {k : Type} [Field k] (V : w475708 k) (θ : k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal)
    {F : Type} [Field F] [Algebra k F] {x : Fin (V.M + 1) → F} (hx : V.w884527 x) (hxb : x b ≠ 0) :
    w440010 (w223371 V θ hb) fun o : Option (Fin (V.M + 1)) => o.elim (algebraMap k F θ) fun i => x i / x b := by
  intro f hf
  obtain ⟨Q, e, hQ⟩ := w374898 θ b f
  let φ := V.v777681.val.toRingHom
  have h1 := w574982 φ _ f hf
  have h2 : (fun o => φ (w223371 V θ hb o)) = fun o : Option (Fin (V.M + 1)) =>
      o.elim (algebraMap k V.w045115 θ) fun i => V.v724479 i / V.v724479 b := funext fun o => by cases o <;> rfl
  rw [h2] at h1
  have h3 : Q ∈ V.ideal := by
    rw [w534333.w484235.v583550, hQ _ _ (w867504 V hb)]
    exact mul_eq_zero_of_right _ h1
  have h4 := hx.2 Q h3
  rw [hQ F x hxb] at h4
  exact (mul_eq_zero.1 h4).resolve_left (pow_ne_zero _ hxb)

theorem w544594 {k : Type} [Field k] [NumberField k] (V : w475708 k) {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    IntermediateField.adjoin ℚ (Set.range (w223371 V θ hb)) = ⊤ := by
  set L := IntermediateField.adjoin ℚ (Set.range (w223371 V θ hb))
  have mem : ∀ o, w223371 V θ hb o ∈ L := fun o => IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩
  have hk : ∀ a : k, algebraMap k V.v777681 a ∈ L := fun a => by
    have le : IntermediateField.adjoin ℚ {θ} ≤ L.comap (algebraMap k V.v777681).toRatAlgHom :=
      IntermediateField.adjoin_simple_le_iff.2 (mem none)
    exact le (hθ.ge IntermediateField.mem_top)
  let L' : IntermediateField k V.v777681 := L.toSubfield.toIntermediateField hk
  have hS : V.v777681 ≤ L'.map V.v777681.val := by
    change IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.v724479 i / V.v724479 j} ≤ _
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, j, hj, rfl⟩
    refine ⟨w223371 V θ hb (some i) / w223371 V θ hb (some j), L.div_mem (mem _) (mem _), ?_⟩
    have w055743 := w867504 V hb
    have hj0 := w867504 V hj
    simp only [map_div₀]
    change (V.v724479 i / V.v724479 b) / (V.v724479 j / V.v724479 b) = V.v724479 i / V.v724479 j
    field_simp
  rw [eq_top_iff]
  rintro y -
  obtain ⟨z, hz, hzy⟩ := hS y.2
  rwa [show z = y from Subtype.ext hzy] at hz

theorem w483581 {G : ℕ → ℕ} (h : w535252 G) {K ι : Type} [Field K] [CharZero K] {g M n : ℕ}
    (c : Fin (M + 1) ≃ ι) (w : ι → K) (T : Fin n → ι) (hM : M ≤ g) (one : w (c 0) = 1)
    (top : IntermediateField.adjoin ℚ (Set.range w) = ⊤) (ind : AlgebraicIndependent ℚ fun l => w (T l))
    (size : ∀ o, w854558 g (fun l => w (T l)) (w o)) (w225906 : w776944 ℚ K n)
    (F : Type) [Field F] [NumberField F] (y : ι → F) (hy : w440010 w y) :
    (w536890 (G g) fun l => y (T l)) ∨
      Height.logHeight (y ∘ c) ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  have hw : (w ∘ c) ∘ (c.symm ∘ T) = fun l => w (T l) := funext fun l => by simp
  have hy' : (y ∘ c) ∘ (c.symm ∘ T) = fun l => y (T l) := funext fun l => by simp
  obtain ⟨s, hs⟩ := w225906.1
  have basis : IsTranscendenceBasis ℚ ((w ∘ c) ∘ (c.symm ∘ T)) := by
    rw [hw]
    exact ind.isTranscendenceBasis_of_trdeg_le_of_finite hs.cardinalMk_eq_trdeg.ge
  have top' : IntermediateField.adjoin ℚ (Set.range (w ∘ c)) = ⊤ := by rwa [c.surjective.range_comp]
  have w521622 : ∀ i, w854558 g ((w ∘ c) ∘ (c.symm ∘ T)) ((w ∘ c) i) := fun i => by
    rw [hw]
    exact size _
  have sp : w440010 (w ∘ c) (y ∘ c) := fun f hf => by
    rw [← aeval_rename] at hf ⊢
    exact hy _ hf
  obtain ⟨D, hD⟩ := (w824234.w180213 w545722 w563051 _ _ _ basis).1
  rw [← hy']
  exact h g M ⟨_, _, w ∘ c, c.symm ∘ T, D, one, top', basis, hD⟩ hM w521622 w225906 F (y ∘ c) sp

end w161533

theorem w336790 {G : ℕ → ℕ} (h : w535252 G) : w937632 fun g => G (g + 1) := by
  classical
  intro g k _ _ θ V b hb n T w t hθ hg ht hw hgen F _ _ _ x hx
  by_cases hxb : x b = 0
  · exact .inl hxb
  let c : Fin (V.M + 1 + 1) ≃ Option (Fin (V.M + 1)) := (finSuccEquiv _).trans (Equiv.swap none (some b))
  have hc : c 0 = some b := by simp [c]
  have one : w (c 0) = 1 := by
    rw [hc]
    exact Subtype.ext (div_self (w161533.w867504 V hb))
  have size : ∀ o, w854558 (g + 1) t (w o) := fun o => by
    obtain ⟨H, H₀, H₁, H₂⟩ := hw o
    exact ⟨H, H₀, w847241.v074912.mono H₁ (Nat.le_succ g), H₂⟩
  refine .inr ((w161533.w483581 h c w (fun l => some (T l)) (Nat.succ_le_succ hg) one
    (w161533.w544594 V hθ hb) ht size (w161533.w718380 hgen) F _
    (w161533.w312409 V θ hb hx hxb)).imp id fun hC => le_trans ?_ (hC.trans_eq ?_))
  · refine le_trans (le_of_eq ?_) (Height.logHeight_comp_le (fun i => c.symm (some i)) _)
    rw [← Height.logHeight_smul_eq_logHeight x (inv_ne_zero hxb)]
    refine congrArg _ (funext fun i => ?_)
    simp [div_eq_inv_mul]
  · rw [Nat.succ_add]

theorem w943441 {G : ℕ → ℕ} (hG : Monotone G) (h : w937632 G) : w692478 G := by
  intro g k _ _ θ V b hb n T w t hθ hg ht hw hgen hn d D
  obtain ⟨H, Ψ, e, hH, hhom, hsize, w000881, w579418⟩ :=
    w847241.w077255 V.M n (G g) d (G (g + d) * (Nat.log 2 D + 2)) b T hn
  have hT : Function.Injective T := fun i j hij => ht.injective (congrArg (fun a => w (some a)) hij)
  have w715728 : n ≤ V.M + 1 := by simpa using Fintype.card_le_of_injective T hT
  refine ⟨Ψ, e + 1, hhom, hsize.mono (Nat.add_le_add_right (Nat.pow_le_pow_right two_pos
    (Nat.pow_le_pow_right (by omega) (by omega))) _), ?_, fun F _ _ _ hd hD x hx => ?_⟩
  · have hcb := w161533.w867504 V hb
    rw [w534333.w484235.v583550]
    exact w534333.w484235.w323265 V.v777681.val.toRingHom hcb ht (fun _ => rfl) hH
      ((w000881 V.w045115 V.v724479).2 hcb)
  · by_cases hxb : x b = 0
    · exact (w000881 F x).1 hxb
    rw [(w000881 F x).2 hxb]
    refine mul_eq_zero_of_right _ (w579418 F hd _ ?_)
    refine ((h g k θ V b hb n T hθ hg ht hw hgen F x hx).resolve_left hxb).imp id fun hC => ?_
    obtain ⟨h0, h1⟩ := w534333.w484235.w682944 hD
    refine (w534333.w484235.w838940 x _ b).trans (hC.trans ?_)
    rw [Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 (hG (Nat.add_le_add_left hd g))) h1 h0 (Nat.cast_nonneg _)

theorem w457810 : w937632 fun g => ack 19 (g + 6) := w336790 w225906

theorem w521295 : w692478 fun g => ack 19 (g + 6) :=
  w943441 (fun _ _ h => ack_mono_right 19 (Nat.add_le_add_right h 6)) w457810

end w439130.w680124
