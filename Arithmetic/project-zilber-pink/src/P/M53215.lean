import P.M17130
import P.M94213
import P.M88099
import P.M10022
import P.M20730
set_option autoImplicit false

noncomputable section
namespace w810138.w954241
open Matrix Complex w810138.w527224 w810138.w557246 w810138.w250134
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) {ζ : ℤ → L} {u : v574918 g → L}

theorem w091615 (l : ℕ) (hl : Odd l) (S : w911996 (2 * l) ζ u) (H : w070671 (2 * l) u) (w687516 : ∀ n : ℕ, n ≠ 0 → v n = 1) (P : v785893 l ζ)
    (G : w767388 v l u) {A : v460876 g ℤ} (hA : w217070 32 A 1) {κ : L} {n : ℕ} (n0 : n ≠ 0) (hκ : κ ^ n = 1)
    (e : ∀ a, v (κ * u (A *ᵥ a) - u a) < 1) (a : v574918 g) : κ * u (A *ᵥ a) = u a := by
  have h2 : v 2 = 1 := by simpa using w687516 2 two_ne_zero
  have w702372 : l ≠ 0 := hl.pos.ne'
  have c := w774972 v l hl S H h2 (w687516 l w702372) P G (w047994.w696348 32 1) hA (w725485 v n0 hκ).le fun a => by
    rw [one_mulVec, v.map_sub_swap]; exact e a
  have w073250 : IsCoprime ((32 : ℕ) : ℤ) (l : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_two_left.2 hl).pow_left 5)
  choose B hB using fun i j => w073250.mul_dvd (hA i j) (w047994.w828437 c i j)
  have b : (4 * (2 * l) * 4 : ℤ) • of B = A - 1 := Matrix.ext fun i j => by
    rw [hB, Matrix.smul_apply, of_apply, smul_eq_mul]; push_cast; ring
  have p : ∀ a, u (A *ᵥ a) = ζ (32 * l * v657442 (of B *ᵥ a) a) * u a := fun a => by
    have : A *ᵥ a = a + (4 * (2 * l) : ℤ) • (4 : ℤ) • of B *ᵥ a := by
      rw [smul_smul, ← smul_mulVec, b, sub_mulVec, one_mulVec]; abel
    rw [this, w911126 S, v657442, v657442, smul_dotProduct, smul_eq_mul]
    congr 2; ring
  obtain ⟨-, m, hm⟩ := w096066 v S H (Int.natCast_ne_zero.2 w702372) h2 G a
  have x := e (a + (2 * l : ℤ) • m)
  rw [p, ← mul_assoc, ← sub_one_mul, map_mul, hm, mul_one, w889756 S (b := 32 * l * v657442 (of B *ᵥ a) a)
    (2 * v657442 (of B *ᵥ a) m + 2 * v657442 (of B *ᵥ m) a + 4 * l * v657442 (of B *ᵥ m) m) (by
      simp only [v657442, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring)] at x
  rw [p, ← mul_assoc, w233758 v (w687516 (n * (8 * (2 * l : ℤ).natAbs ^ 2))
    (mul_ne_zero n0 (mul_ne_zero (by norm_num) (pow_ne_zero 2 (by omega)))))
    (by rw [mul_pow, pow_mul, hκ, one_pow, pow_mul', v064514 S, one_pow, one_mul]) x, one_mul]

theorem w780342 {a b : L} (ha : v a ≤ 1) (hb : v b ≤ 1) (h : v (a * b) = 1) : v a = 1 :=
  le_antisymm ha (h.ge.trans ((map_mul v a b).trans_le (mul_le_of_le_one_right' hb)))

theorem w684837 (w606828 : w334258) (sys : w777587) {M l : ℕ} (lv : v080436 g M) (hl : Odd l) (w687516 : ∀ n : ℕ, n ≠ 0 → v n = 1) (j : L →+* ℂ)
    {c₀ : w529675 g M} {τ : w300491 g} (hτ : τ ∈ w499241 g) (h0 : w814753 M τ c₀ ≠ 0) (hζ : ∀ k, j (ζ k) = w977481 (2 * l) k)
    (hu : ∀ a, j (u a) = v482476 l c₀ τ a) {x : w529675 g M → L} (hx : ∀ c, j (x c) = v455516 M c₀ τ c) {ω : L}
    (hω : j ω = ex (1 / (8 * M ^ 2))) {σ : L → L} {s : ℂ ≃+* ℂ} (hs : ∀ a, s (j a) = j (σ a)) (f1 : σ ω = ω)
    (f2 : ∀ c, σ (x c) = x c) (b : ∀ a, v (u a) ≤ 1) {T : Finset (w529675 g M)} (q : w590911 T) (t : ∀ c ∈ T, v (x c) = 1)
    (e : ∀ a, v (σ (u a) - u a) < 1) (a : v574918 g) : σ (u a) = u a := by
  have w702372 := hl.pos
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 w702372.ne'
  have w229605 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  obtain ⟨A, mk, c, k, hk⟩ := w606828 g M lv s c₀ τ hτ τ hτ h0 (by rw [← hω, hs, f1]) fun c => by rw [← hx, hs, f2]
  have w314287 : 0 < 32 * l ^ 2 * (2 * M) := by positivity
  have r : ∀ a, σ (u a) = ω ^ k * u (A (32 * l ^ 2 * (2 * M)) *ᵥ a) := fun a => j.injective (by
    rw [← hs, map_mul, map_pow, hu, hu, hω, hk l _ w314287 (dvd_mul_right _ _)])
  have S := sys g (2 * l) (by omega) τ hτ
  rw [Nat.cast_mul, Nat.cast_ofNat] at S
  simp only [r] at e ⊢
  refine w091615 (ζ := ζ) v l hl (w826934 j j.injective ?_) (fun a => (S.2 a).imp fun m h z => ?_) w687516 (fun n h => ?_)
    (fun c => ⟨b _, ?_⟩) (w047994.w628060 (mul_dvd_mul_left 2 lv.1)
      (w047994.w944662 (w047994.w828437 (mk.w555095 _ _ w314287 (dvd_mul_left _ _))) c)) (n := 8 * M ^ 2) (by positivity)
    (j.injective ?_) e a
  · simpa only [hζ, hu, v482476, div_eq_inv_mul] using w457717 S.1 (w814753 M τ c₀)⁻¹
  · exact div_ne_zero h h0 ((hu _).symm.trans ((congrArg j z).trans j.map_zero))
  · obtain ⟨r, hr⟩ := w994896.w126440 ((hζ _).symm.trans ((congrArg j h).trans j.map_one))
    refine ⟨r, Int.cast_injective (α := ℂ) (mul_left_cancel₀ lc ?_)⟩
    push_cast at hr ⊢
    rw [div_eq_iff (by simpa using lc)] at hr
    linear_combination hr / 32
  · obtain ⟨c', h, cl⟩ := q.2 c
    choose m hm using cl
    refine ⟨m, (congrArg v (j.injective ?_)).trans (t c' h)⟩
    rw [hu, hx, v482476, v455516, w259060, w814753]
    congr 2
    funext i
    have := congrArg (Int.cast : ℤ → ℚ) (hm i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at this ⊢
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(l : ℚ)) * this
  · rw [← pow_mul, map_pow, hω, map_one, ← zpow_natCast, ← w994896.w228187]
    exact (congrArg ex (by push_cast; field_simp)).trans (w994896.w158689 k)
end

theorem w632302 (w606828 : w334258) (sys : w777587) (w905690 : w805687) (aut : F.w781405) : w120049 := by
  intro g M m n lv L _ _ _ I c₀ t τ τ' S X Z T ξ ev N Y J 𝒮 Γ ρ l G D C _ hl ok O w802905 w538570 w179563 ι ι' ne
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  obtain ⟨c, w905690⟩ := w905690 g M m n lv.1 M0
  obtain ⟨w617143, w020316, -⟩ := w905690 L I c₀ S X Z T ξ ev N l G D.mod D.two hl ok
  have al : Algebra.IsAlgebraic (v436134 T) L := D.mod.basis.isAlgebraic_field
  have : IsAlgClosure (v436134 T) L := ⟨inferInstance, al⟩
  have ext : ∀ ι : G.K T ξ →ₐ[v436134 T] L, ∃ σ : L ≃ₐ[v436134 T] L, ∀ b : G.K T ξ, σ b = ι b := fun ι =>
    ⟨.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _), ι.liftNormal_commutes L⟩
  obtain ⟨σ₁, h1⟩ := ext ι
  obtain ⟨σ₂, h2⟩ := ext ι'
  have w377402 : ∀ i, T i ∈ v436134 T := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have fx : ∀ σ : L ≃ₐ[v436134 T] L, ∀ a ∈ v436134 T, σ a = a := fun σ a h => σ.commutes ⟨a, h⟩
  have w246276 : ∀ σ : L ≃ₐ[v436134 T] L, ∀ a ∈ w377109 T, σ a ∈ w377109 T := fun σ a => w132351 (σ : L →+* L) fun i => fx σ _ (w377402 i)
  obtain ⟨v, w573381⟩ : ∃ v : Valuation L O.ValueGroup, ∀ a, v a = O.valuation (σ₂ a) := ⟨O.valuation.comap (σ₂ : L →+* L), fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : L ≃ₐ[v436134 T] L, ∀ a, σ₂ (σ a) = σ₁ a := ⟨σ₁.trans σ₂.symm, fun a => σ₂.apply_symm_apply _⟩
  have le : ∀ a ∈ w377109 T, v a ≤ 1 := fun a h => (w573381 a).trans_le ((O.valuation_le_one_iff _).2 (w160371.1 (w246276 σ₂ a h) O w802905 w538570))
  have w269440 : ∀ (k : ℕ) (a : L), k ≠ 0 → k * a ∈ w455416 T → a ∈ w377109 T := fun k a w450000 h => by
    have := mul_mem (w058158 T (k : ℚ)⁻¹) (w727165 h)
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 w450000)] at this
  have w687516 : ∀ k : ℕ, k ≠ 0 → v k = 1 := fun k w450000 => w780342 v (w628849 v k) (le _ (w058158 T (k : ℚ)⁻¹)) (by
    rw [Rat.cast_inv, Rat.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.2 w450000), map_one])
  have w397484 : ∀ i, ξ i ∈ w377109 T := fun i => w269440 N _ D.mod.pos.ne' (D.mod.hs i).1
  have w450000 : 2 ^ g * N ≠ 0 := mul_ne_zero (by positivity) D.mod.pos.ne'
  have w714672 : ∀ a, G.U a ∈ w377109 T ∧ G.U' a ∈ w377109 T := fun a =>
    ⟨w269440 _ _ w450000 (by push_cast; exact (w020316 a).1), w269440 _ _ w450000 (by push_cast; exact (w020316 a).2)⟩
  have w : v (T 0 * w059768 T J) = 1 := (w573381 _).trans ((congrArg _ (fx _ _ (mul_mem (w377402 0) (w713358 (v436134 T) w377402 J)))).trans w179563)
  by_contra! H
  have lt : ∀ a ∈ Set.range ξ ∪ Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U', a ∈ w377109 T → v (σ a - a) < 1 := fun a h b =>
    (le _ (sub_mem (w246276 σ a b) b)).lt_of_ne fun e => H ⟨a, IntermediateField.subset_adjoin _ _ h⟩ b (by
      rw [← h1, ← h2, ← hσ, ← map_sub, ← w573381]; exact e)
  have w798017 : ∀ i, σ (ξ i) = ξ i := fun i => by_contra fun e => by
    obtain ⟨b, w747348, k, w583709⟩ := C.sep σ i e
    have x := lt _ (.inl (.inl (.inl ⟨i, rfl⟩))) (w397484 i)
    exact x.ne (w780342 v x.le (le b w747348) (by rw [w583709, map_pow, w, one_pow]))
  have w067778 : Countable (v436134 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have w809109 : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (v436134 T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨s, hs⟩ := (aut G.j.fieldRange G.j.rangeRestrictFieldEquiv.symm.injective.countable).1
    (G.j.comp ((σ : L →+* L).comp G.j.rangeRestrictFieldEquiv.symm.toRingHom))
  replace hs : ∀ a, s (G.j a) = G.j (σ a) := fun a => (hs (G.j.rangeRestrictFieldEquiv a)).trans
    (congrArg (fun x => G.j (σ x)) (G.j.rangeRestrictFieldEquiv.symm_apply_apply a))
  obtain ⟨Q, q, u1, w780697⟩ : ∃ Q, w590911 Q ∧ (∀ c ∈ Q, v (ξ (I.u c)) = 1) ∧ ∀ c ∈ Q, v (ξ (I.u' c)) = 1 := by
    classical
    have ty := D.ty
    rcases t with ⟨Q, c₁⟩ | ⟨W, a, c₁⟩
    · have : ∀ (χ : Fin m) (y : w529675 g M → Fin m), ξ χ * ∏ c ∈ Q, ξ (y c) = 1 → ∀ c ∈ Q, v (ξ (y c)) = 1 := fun χ y e c h =>
        w780342 v (le _ (w397484 _)) (le _ (mul_mem (w397484 χ) (prod_mem (t := Q.erase c) fun c _ => w397484 (y c)))) (by
          rw [mul_left_comm, Finset.mul_prod_erase Q (fun c => ξ (y c)) h, e, map_one])
      exact ⟨Q, ty.1, this _ _ ty.2.1, this _ _ ty.2.2.1⟩
    · obtain ⟨-, a0, -, -, e, -, r, ⟨Q, q, d⟩, -⟩ := ty
      obtain ⟨P, -, hP⟩ := D.div
      have z : v (ξ I.z) = 1 := w780342 v (le _ (w397484 _)) (le _ (w713358 (w377109 T) w397484 P))
        (hP ▸ w780342 v (le _ (w113124 T 0)) (le _ (w713358 (w377109 T) (w113124 T) J)) w)
      have : ∀ c ∈ Q, v (ξ (I.u c)) = 1 := fun c h => (pow_eq_one_iff_of_nonneg zero_le' a0.ne').1 (by
        have r := r c (Finset.disjoint_left.1 d h)
        rw [← map_pow, r.1, map_mul, map_pow, z, one_pow, one_mul]
        exact w780342 v (le _ (w397484 _)) (le _ (w397484 _)) ((congrArg v r.2).trans v.map_one))
      exact ⟨Q, q, this, fun c h => (congrArg v (e c)).trans (this c h)⟩
  obtain ⟨a1, a2, a3, w560602, w531508, w142267⟩ := ok.loc
  refine ne (IntermediateField.adjoin_algHom_ext _ fun a h => (h1 _).symm.trans (((hσ a).symm.trans (congrArg σ₂ ?_)).trans (h2 _)))
  rcases h with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact w798017 i
  · have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.pos.ne'
    have n0 : 32 * l ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hl.pos.ne')
    have r : G.ζ k ^ (32 * l ^ 2) = 1 := G.j.injective (by
      rw [map_pow, ok.root, map_one, w977481, ← zpow_natCast, ← w994896.w228187, ← w994896.w158689 k]
      congr 1; push_cast; field_simp; ring)
    have r1 := w725485 v n0 r
    have w575353 : G.ζ k ≠ 0 := fun e => by simp [e] at r1
    refine (div_eq_one_iff_eq w575353).1 (w233758 v (w687516 _ n0) (by rw [div_pow, ← map_pow, r, map_one, div_one]) ?_)
    rw [div_sub_one w575353, map_div₀, r1, div_one]
    exact lt _ (.inl (.inl (.inr ⟨k, rfl⟩))) (w727165 (w617143 k))
  · exact w684837 v w606828 sys lv hl w687516 G.j a1 a3 ok.root (fun a => (ok.sys a).1) (fun c => (w142267 c).1) w531508 hs (w798017 _) (fun _ => w798017 _)
      (fun a => le _ (w714672 a).1) q u1 (fun a => lt _ (.inl (.inr ⟨a, rfl⟩)) (w714672 a).1) a
  · exact w684837 v w606828 sys lv hl w687516 G.j a2 w560602 ok.root (fun a => (ok.sys a).2) (fun c => (w142267 c).2) w531508 hs (w798017 _) (fun _ => w798017 _)
      (fun a => le _ (w714672 a).2) q w780697 (fun a => lt _ (.inr ⟨a, rfl⟩) (w714672 a).2) a

end w810138.w954241
