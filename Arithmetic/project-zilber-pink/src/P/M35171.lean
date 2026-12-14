import P.M81354

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w248003.w172155
open Matrix w581521.L w581521.E.w590302 Module Filter NumberField
open w692049 (w793557 w277309 w962158 v080436)
open E (w870640 v734540 w202300 w722121)
open w209888 hiding v921748 v893965 w565168
open w608183 (v921748 w943200)
open w926680 (w871141)
open A (w791763 w051035 w815327 w006465 w344644 w458773 w312257 w550453)
open B (w183225 w086941)
variable {l : ℕ} [Fact l.Prime] {D : w063846} {𝔱 V : w508236 D.n} {N d : ℕ} {z : w295602 D.n ℤ} {f : Polynomial ℤ}

theorem w873529 (h : ¬ l ∣ N) : ‖(N : ℚ_[l])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Fact.out : l.Prime).coprime_iff_not_dvd.2 h)
theorem w753228 (h : w255866 D 𝔱 N z f d) (n : ¬ l ∣ d) : w514675 D.L (w827376 (w684624 z) : w295602 D.n ℚ_[l]) := by
  refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simpa [w827376, w684624] using Padic.norm_int_le_one (z i), ?_, f, h.w455305.1, ?_, ?_⟩
  · rw [w227655 h]
    exact w942674 (S := (Algebra.adjoin ℚ_[l] {ad D.L ℚ_[l] (w827376 (w684624 z))}).toSubmodule.comap (w447472 D.L ℚ_[l])) fun x m => by
      show ad D.L ℚ_[l] (w827376 x) ∈ Algebra.adjoin _ _
      rw [w582676, w582676]; exact w248003.B.w437417 (Rat.castHom ℚ_[l]) ((h.ker x).2 m)
  · rw [show ad D.L ℚ_[l] (w827376 (w684624 z)) = (v930430 ℚ_[l]).toIntAlgHom (ad D.L ℤ z) from
      ((w600122 (Int.castRingHom ℚ_[l]) z).trans (congrArg _ (funext fun i => (Rat.cast_intCast _).symm))).symm,
      Polynomial.aeval_algHom_apply, h.w455305.2.2.2.1, map_zero]
  · obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.1 h.w566004.2.2
    refine ⟨Polynomial.C (d : ZMod l)⁻¹ * u.map (Int.castRingHom _), Polynomial.C (d : ZMod l)⁻¹ * v.map (Int.castRingHom _), ?_⟩
    rw [Polynomial.derivative_map, mul_assoc, mul_assoc, ← mul_add, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, e,
      Polynomial.map_natCast, ← Polynomial.C_eq_natCast, ← map_mul, inv_mul_cancel₀ (mt (ZMod.natCast_eq_zero_iff _ _).1 n), map_one]
theorem w295108 {x : w295602 D.n ℚ} (h : ∀ b ∈ V, ad D.L ℚ x *ᵥ b ∈ V) : w827376 x ∈ w831843 D.L (w076561 l V) := w344644.2 (w582676 (l := l) x ▸ w111245 h)
theorem v424999 (s : D.Sub V) (h : D.v699124 V N) (n : ¬ l ∣ N) : ∃ π, w071842 D.L π (w076561 l V) := by
  obtain ⟨P, p⟩ := w234091.w229290 h
  have w314287 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p.1.ne'
  obtain ⟨π, e⟩ : ∃ π, π = (N : ℚ)⁻¹ • w277309 P := ⟨_, rfl⟩
  have a : ∀ x, π *ᵥ x ∈ V ∧ x - π *ᵥ x ∈ w234091.w065835 D V := fun x => let ⟨u, v⟩ := (w234091.w571171.1 p).2 ((N : ℚ)⁻¹ • x)
    ⟨by rwa [e, smul_mulVec, ← mulVec_smul], by
      rwa [sub_mulVec, smul_mulVec, one_mulVec, smul_inv_smul₀ w314287, mulVec_smul, ← smul_mulVec, show _ • w234091.w277309 P = π from e.symm] at v⟩
  have b : ∀ x ∈ V, π *ᵥ x = x := fun x m => (sub_eq_zero.1 (w234091.w997667 p ⟨sub_mem m (a x).1, (a x).2⟩)).symm
  have c : ∀ x y, x ⬝ᵥ w825663 D.L ℚ *ᵥ π *ᵥ y = (π *ᵥ x) ⬝ᵥ w825663 D.L ℚ *ᵥ π *ᵥ y := fun x y => by
    have := w234091.w502014.1 (a x).2 _ (a y).1
    rwa [w234091.v027078, sub_dotProduct, sub_eq_zero] at this
  refine ⟨v083616 ℚ_[l] π, (w791763 zero_le_one).2 ?_, (map_mul _ _ _).symm.trans (congrArg _ (ext_iff_mulVec.2 fun x =>
    (mulVec_mulVec _ _ _).symm.trans (b _ (a x).1))), ?_, le_antisymm ?_ (w942674 fun x m => ⟨w827376 x, (w310217 π x).trans (congrArg _ (b x m))⟩),
    fun x m => w344644.1 (w942674 (fun x m => w295108 (s x m)) m)⟩
  · rw [e, w315169, norm_smul, Rat.cast_inv, Rat.cast_natCast, norm_inv, w873529 n, inv_one, one_mul]; exact w488112 P
  · rw [← w367697 (Rat.castHom ℚ_[l]), ← w680019, ← map_mul, ← map_mul]
    refine congrArg _ (w307637 fun x y => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, c, w198395, c, w198395]
  · rintro _ ⟨x, rfl⟩
    exact w453790.2 fun φ => (E7.w783970 φ π x).symm ▸ (a _).1
theorem w088861 (m : f.Monic) (S : Finset ℂ) (h : ∀ z ∈ S, Polynomial.aeval z f = 0) : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set ℂ)) ∧
    finrank ℚ (IntermediateField.adjoin ℚ (S : Set ℂ)) ≤ f.natDegree ^ S.card := by
  have i : ∀ z, Polynomial.aeval z f = 0 → IsIntegral ℚ (z : ℂ) := fun z p => IsIntegral.tower_top (R := ℤ) ⟨f, m, p⟩
  refine ⟨IntermediateField.finiteDimensional_adjoin fun z p => i z (h z p), ?_⟩
  induction S using Finset.cons_induction with
  | empty => rw [Finset.coe_empty, IntermediateField.adjoin_empty, IntermediateField.finrank_bot]; simp
  | cons z S n ih =>
    rw [Finset.coe_cons, Set.insert_eq, IntermediateField.adjoin_union, Finset.card_cons, pow_succ']
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ (ih fun x p => h x (by simp [p])))
    rw [IntermediateField.adjoin.finrank (i z (h z (by simp)))]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ z (m.map (algebraMap ℤ ℚ)) (by
      rw [Polynomial.aeval_map_algebraMap]; exact h z (by simp)))).trans Polynomial.natDegree_map_le
theorem w397363 (h : w255866 D 𝔱 N z f d) : let F := IntermediateField.adjoin ℚ (f.rootSet ℂ)
    FiniteDimensional ℚ F ∧ finrank ℚ F ≤ (D.n + 1) ^ (D.n + 1) ∧ (∀ σ : w509195, ∀ x ∈ f.rootSet ℂ, σ x ∈ f.rootSet ℂ) ∧ ∀ σ : w509195, ∀ x ∈ F, σ x ∈ F := by
  obtain ⟨a, b⟩ := w088861 h.w455305.1 (f.rootSet_finite ℂ).toFinset fun z p => Polynomial.aeval_eq_zero_of_mem_rootSet (by simpa using p)
  rw [Set.Finite.coe_toFinset] at a b
  have r : ∀ σ : w509195, ∀ x ∈ f.rootSet ℂ, σ x ∈ f.rootSet ℂ := fun σ x p => Polynomial.rootSet_mapsTo σ.toRingHom.toIntAlgHom p
  refine ⟨a, b.trans ((Nat.pow_le_pow_left h.w455305.2.1 _).trans (Nat.pow_le_pow_right (by omega) ?_)), r, fun σ =>
    (IntermediateField.adjoin_le_iff (T := .comap σ.toRingHom.toRatAlgHom (.adjoin ℚ (f.rootSet ℂ)))).2 fun x p =>
      show σ x ∈ IntermediateField.adjoin ℚ _ from IntermediateField.subset_adjoin ℚ _ (r σ x p)⟩
  exact (Set.ncard_eq_toFinset_card _ _).ge.trans ((f.ncard_rootSet_le ℂ).trans h.w455305.2.1)
theorem v574921 {C : D.v410370} {y t p} {v : w793557 p} {E x w δ₀} (st : w775030) (G : w997872 D y V t N) (h : w346609 C y V t v E x w 𝔱 δ₀) :
    𝔱 ⊔ v657442 D V = v657442 D V ⊔ w525304 D V t ∧ ∀ a ∈ 𝔱, ∀ b ∈ v657442 D V, ad D.L ℚ a *ᵥ b ∈ v657442 D V := by
  obtain ⟨-, _, _, _, _, _, -, k, u⟩ := h
  obtain ⟨s1, s2, -⟩ := st D V y G.w336717.1.1
  refine ⟨le_antisymm (sup_le u.2.1 le_sup_left) (sup_le le_sup_right (le_sup_of_le_left fun c m => (k.tor.2.1 c).2 fun a i => ?_)),
    fun a i b j => ?_⟩ <;> obtain ⟨s, p, c', q, rfl⟩ := Submodule.mem_sup.1 (u.2.1 i) <;> rw [w512220, add_mulVec]
  · rw [w860166.1 (s2.ge m.1) s p, G.w524655.2.2 c' q c m.2, add_zero]
  · rw [w605519 c', w860166.1 (s2.ge q.1) b j, neg_zero, add_zero]; exact s1.1.2.1 s p b j

end w581521.w248003.w172155
