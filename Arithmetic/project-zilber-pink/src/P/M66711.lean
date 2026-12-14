import P.M22192
import P.M84734

set_option autoImplicit false
noncomputable section
namespace w810138.w292825
open Matrix Complex w810138.w047994
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open w810138.w527224
open w810138.w250134 (v436134)

theorem v894845 {E L D : Type} [Field E] [Field L] [Algebra E L] [CharZero E] [IsAlgClosed L] [Fintype D]
    (K : IntermediateField E L) [FiniteDimensional E K] (P : (K →ₐ[E] L) → D → Prop) (h1 : ∀ ι, ∃ d, P ι d)
    (h2 : ∀ ι ι' d, P ι d → P ι' d → ι = ι') : Module.finrank E K ≤ Fintype.card D := by
  choose f hf using h1
  rw [← AlgHom.card E K L]
  exact Fintype.card_le_of_injective f fun a b e => h2 a b _ (hf a) (e ▸ hf b)
theorem w625226 (aut : F.w781405) {K : Type} [Field K] [Countable K] (a b : K →+* ℂ) :
    ∃ s : ℂ ≃+* ℂ, ∀ x, s (a x) = b x := by
  obtain ⟨s, hs⟩ := (aut a.fieldRange a.rangeRestrictFieldEquiv.symm.injective.countable).1
    (b.comp a.rangeRestrictFieldEquiv.symm.toRingHom)
  exact ⟨s, fun x => (hs (a.rangeRestrictFieldEquiv x)).trans
    (congrArg b (a.rangeRestrictFieldEquiv.symm_apply_apply x))⟩
theorem w582909 (t0 : w988198) {M l : ℕ} (w702372 : 0 < l) (c₀ : w529675 g M) (τ : w300491 g) {a b : v574918 g}
    (h : ∀ i, ((32 * l ^ 2 : ℕ) : ℤ) ∣ a i - b i) : v482476 l c₀ τ a = v482476 l c₀ τ b := by
  rw [v482476, v482476, w514522, w514522, w895295 t0 (by omega) fun i => Dvd.dvd.trans ⟨1, by push_cast; ring⟩ (h i)]
theorem w574779 {l : ℕ} (n : ℤ) : w977481 (2 * l) n = ex (1 / (32 * l ^ 2 : ℕ)) ^ n := by
  rw [w977481, ex, ex, ← exp_int_mul]
  congr 1; push_cast; ring
abbrev w063846 (g M l : ℕ) := Fin (8 * M ^ 2) × (w613553 g × w613553 g → Fin (32 * l ^ 2))
def w731930 {M l : ℕ} (c₀ : w529675 g M) (τ : w300491 g) (d : w063846 g M l) (a : v574918 g) : ℂ :=
  ex (1 / (8 * M ^ 2)) ^ d.1.1 * v482476 l c₀ τ ((Matrix.of fun i j => ((d.2 (i, j)).1 : ℤ)) *ᵥ a)
theorem w494647 (w606828 : w334258) (t0 : w988198) {M l : ℕ} (lv : v080436 g M) (w702372 : 0 < l) {c₀ : w529675 g M} {τ : w300491 g}
    (h : τ ∈ w499241 g) (n0 : w814753 M τ c₀ ≠ 0) {σ : ℂ ≃+* ℂ} (z : σ (ex (1 / (8 * M ^ 2))) = ex (1 / (8 * M ^ 2)))
    (r : ∀ c, σ (v455516 M c₀ τ c) = v455516 M c₀ τ c) : ∃ d : w063846 g M l, ∀ a, σ (v482476 l c₀ τ a) = w731930 c₀ τ d a := by
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  have w849435 : 0 < 8 * M ^ 2 := by positivity
  have w066048 : 0 < 32 * l ^ 2 := by positivity
  obtain ⟨u, -, -, k, hk⟩ := w606828 g M lv σ c₀ τ h τ h n0 z r
  have w617143 : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by exact_mod_cast (w922891 w849435).pow_eq_one
  replace hk := hk l _ w066048 dvd_rfl
  generalize u _ = A at hk
  have w277002 : ∀ x : ℤ, 0 ≤ x % (32 * l ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
  refine ⟨(⟨_, Nat.mod_lt k w849435⟩, fun p => ⟨(A p.1 p.2 % (32 * l ^ 2 : ℕ)).toNat,
    (Int.toNat_lt (w277002 _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩), fun a => ?_⟩
  rw [hk, w731930, ← pow_eq_pow_mod k w617143]
  refine congrArg _ (w582909 t0 w702372 _ _ (w907084 (fun i j => ?_) a))
  rw [Matrix.sub_apply, of_apply, Int.toNat_of_nonneg (w277002 _)]
  exact Int.dvd_self_sub_emod

theorem w350179 (w606828 : w334258) (aut : F.w781405) (t0 : w988198) : w969794 := by
  intro g M m n lv
  refine ⟨1 + (7 + ((8 * M ^ 2 + 7 * Fintype.card (w613553 g × w613553 g)) + (8 * M ^ 2 + 7 * Fintype.card (w613553 g × w613553 g)))), ?_⟩
  intro L _ _ _ I c₀ S X Z T ξ ev N l G w097175 w468464 w702372 ⟨⟨s1, s2, n1, w570428, w337609, w012213⟩, w022064, w419095⟩
  have w066048 : 0 < 32 * l ^ 2 := by positivity
  have : NeZero (32 * l ^ 2) := ⟨w066048.ne'⟩
  have pr := w922891 w066048
  have al : Algebra.IsAlgebraic (v436134 T) L := w097175.basis.isAlgebraic_field
  have w067778 : Countable (v436134 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have w809109 : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (v436134 T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  have f1 : (Set.range G.ζ).Finite := (Set.finite_range fun i : Fin (32 * l ^ 2) => G.ζ i.1).subset (by
    rintro _ ⟨k, rfl⟩
    obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := ex (1 / (32 * l ^ 2 : ℕ)) ^ k) (by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast, pr.pow_eq_one, _root_.one_zpow])
    exact ⟨⟨i, hi⟩, G.j.injective (by rw [w022064, w022064, w574779, w574779, zpow_natCast, e])⟩)
  have f2 : ∀ (U : v574918 g → L) τ, (∀ a, G.j (U a) = v482476 l c₀ τ a) → (Set.range U).Finite := fun U τ h =>
    w557246.w398329 U (N := (32 * l ^ 2 : ℕ)) (by positivity) fun a b => G.j.injective (by
      rw [h, h]; exact w582909 t0 w702372 _ _ fun i => ⟨b i, by simp⟩)
  have w207706 := ((f1.union (f2 _ _ fun a => (w419095 a).1)).union (f2 _ _ fun a => (w419095 a).2)).to_subtype
  let E := IntermediateField.adjoin (v436134 T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have e : G.K T ξ = K.restrictScalars (v436134 T) := by
    rw [IntermediateField.adjoin_adjoin_left, v893965.K, ← Set.union_assoc, ← Set.union_assoc]
  have w544493 : FiniteDimensional (v436134 T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have w635076 : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have sub := IntermediateField.subset_adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have rk := v894845 (D := Fin (32 * l ^ 2) × w063846 g M l × w063846 g M l) K (fun ι d =>
      (∀ k h, G.j (ι ⟨G.ζ k, h⟩) = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
      (∀ a h, G.j (ι ⟨G.U a, h⟩) = w731930 c₀ G.τ d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' a, h⟩) = w731930 c₀ G.τ' d.2.2 a)
    (fun ι => by
      obtain ⟨s, hs⟩ := w625226 aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      have fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i) := fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      obtain ⟨d, hd⟩ := w494647 w606828 t0 lv w702372 s1 n1 (σ := s) (w337609 ▸ fx _) fun c => (w012213 c).1 ▸ fx _
      obtain ⟨d', hd'⟩ := w494647 w606828 t0 lv w702372 s2 w570428 (σ := s) (w337609 ▸ fx _) fun c => (w012213 c).2 ▸ fx _
      obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
        rw [← map_pow, pr.pow_eq_one, map_one])
      exact ⟨(⟨i, hi⟩, d, d'), fun k h => by rw [hs, w022064, w574779, map_zpow₀, e],
        fun a h => by rw [hs, (w419095 a).1, hd], fun a h => by rw [hs, (w419095 a).2, hd']⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ ((⟨k, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      exacts [G.j.injective ((h.1 _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
        G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
  rw [e]
  refine ⟨FiniteDimensional.trans (v436134 T) E K, (Module.finrank_mul_finrank (v436134 T) E K).ge.trans ?_⟩
  have w747348 : 32 * l ^ 2 ≤ (X + l) ^ 7 := by
    rw [show (X + l) ^ 7 = (X + l) ^ 5 * (X + l) ^ 2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ X + l by omega) 5) (Nat.pow_le_pow_left (by omega) 2)
  have w583709 : Fintype.card (w063846 g M l) ≤ (X + l) ^ (8 * M ^ 2 + 7 * Fintype.card (w613553 g × w613553 g)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_add, pow_mul _ 7]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left w747348 _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
  rw [pow_add, pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (w097175.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul w747348 (Nat.mul_le_mul w583709 w583709)))

end w810138.w292825
