import P.M73631
import P.M32929

set_option autoImplicit false
noncomputable section
namespace w581521
open Matrix Complex MvPolynomial
open w810138 (w478944 w143928 w890648 w536605 ex)
namespace v286093
open w581521.L
variable {n : ℕ} {D : w063846} {U U' : w508236 D.n} {x y : w295602 D.n ℝ} {γ : w473129 D.n}

theorem w963817 (γ δ : w473129 n) (v : w295602 n ℝ) : v089970 (γ * δ) v = v089970 γ (v089970 δ v) := by
  change w656176 ℝ (γ * δ) *ᵥ v = w656176 ℝ γ *ᵥ w656176 ℝ δ *ᵥ v
  rw [w283727, mulVec_mulVec]
theorem v834731 (v : w295602 n ℝ) : v089970 1 v = v := by
  change w656176 ℝ 1 *ᵥ v = v
  rw [w533388, one_mulVec]
theorem w555126 (γ : w473129 n) : (w343542 (w430843 γ)).mulVec = v089970 γ := by
  have : w343542 (w430843 γ) = w656176 ℝ γ := by ext i j; simp [w343542, w430843]
  rw [this]; rfl
theorem w828154 (Γ : Subgroup (w473129 n)) (S : Set (w295602 n ℝ)) : S ⊆ w059429 Γ S := fun v h => ⟨1, Γ.one_mem, v, h, (v834731 v).symm⟩
theorem w688049 (h : w323984 D.L D.y₀ γ) (hx : x ∈ D.X) : v089970 γ x ∈ D.X := h.2.subset ⟨x, hx, rfl⟩
theorem w409743 (hx : x ∈ D.X) : x ∈ w715738 D.L := connectedComponentIn_subset _ _ hx
theorem w149188 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (a : w295602 n ℚ) : w729349 (A *ᵥ a) = w343542 A *ᵥ w729349 a := by
  funext i; simp [w729349, w343542, mulVec, dotProduct]
theorem w680328 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (a : w295602 n ℤ) : w684624 (A *ᵥ a) = A.map (Int.cast : ℤ → ℚ) *ᵥ w684624 a := by
  funext i; simp [w684624, mulVec, dotProduct]
theorem w691207 (a : w295602 D.n ℚ) : ad D.L ℝ (w729349 a) = w343542 (ad D.L ℚ a) := by
  ext p q; simp [ad, w729349, w343542, Matrix.sum_apply]
theorem w330584 (a b : w295602 D.n ℚ) : w729349 a ⬝ᵥ w825663 D.L ℝ *ᵥ w729349 b = ((a ⬝ᵥ w825663 D.L ℚ *ᵥ b : ℚ) : ℝ) := by
  simp [w729349, w825663, mulVec, dotProduct]
theorem w990276 {V : w508236 n} {a : w295602 n ℚ} (h : a ∈ V) : w729349 a ∈ w398963 V := Submodule.subset_span ⟨a, h, rfl⟩
theorem w627527 {V V' : w508236 n} (h : V ≤ V') : w398963 V ≤ w398963 V' := Submodule.span_mono (Set.image_mono h)
theorem w211200 {V : w508236 n} {E : Type} [AddCommGroup E] [Module ℝ E] (f : w295602 n ℝ →ₗ[ℝ] E) (W : Submodule ℝ E)
    (h : ∀ a ∈ V, f (w729349 a) ∈ W) {v : w295602 n ℝ} (w573381 : v ∈ w398963 V) : f v ∈ W :=
  (Submodule.span_le (p := W.comap f)).2 (by rintro _ ⟨a, ha, rfl⟩; exact h a ha) w573381
theorem w807714 (h : D.w496948 U y) {v : w295602 D.n ℝ} (w573381 : v ∈ w398963 U) : ad D.L ℝ y *ᵥ v ∈ w398963 U :=
  w211200 (ad D.L ℝ y).mulVecLin _ h.2.2 w573381
theorem w443828 (h : D.w496948 U y) {v : w295602 D.n ℝ} (w573381 : v ∈ w398963 U) : w178655 D.L y *ᵥ v ∈ w398963 U := by
  rw [w178655, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact add_mem w573381 (Submodule.smul_mem _ _ (w807714 h (w807714 h w573381)))
theorem w115923 (h : D.w668408 U y) : D.w496948 U y := ⟨h.1, h.2.1, fun a ha => by
  rw [w605519]
  exact neg_mem (w211200 (ad D.L ℝ (w729349 a)).mulVecLin _ (fun b hb => by
    rw [mulVecLin_apply, w691207, ← w149188]; exact w990276 (h.2.1 a ha b hb)) h.2.2)⟩
theorem w536226 (h : y ∈ D.X) : D.w496948 ⊥ y :=
  ⟨h, fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _, fun a ha => by
    rw [(Submodule.mem_bot ℚ).1 ha, show w729349 (0 : w295602 D.n ℚ) = 0 by funext i; simp [w729349], mulVec_zero]; exact zero_mem _⟩
theorem w529582 (h : y ∈ D.X) : y ∈ D.v460018 U y := ⟨h, by rw [sub_self]; exact zero_mem _⟩
theorem w898133 (h : x - y ∈ w398963 U) : D.v460018 U x = D.v460018 U y := Set.ext fun v => and_congr_right fun _ =>
  ⟨fun a => by simpa using add_mem a h, fun a => by simpa using sub_mem a h⟩
theorem w588293 (h : IsClosed D.X) : IsClosed (D.v460018 U y) :=
  h.inter ((w398963 U).closed_of_finiteDimensional.preimage (continuous_id.sub continuous_const))
theorem w928618 (u v : w295602 D.n ℝ) : u ⬝ᵥ D.w569409 y *ᵥ v = -(u ⬝ᵥ w825663 D.L ℝ *ᵥ w178655 D.L y *ᵥ v) := by
  rw [w063846.w569409, neg_mulVec, dotProduct_neg, mulVec_mulVec]; rfl
theorem w716345 (h : y ∈ D.X) : (D.w569409 y).PosDef := (w409743 h).2
theorem w458269 (h : D.w496948 U y) {w : w295602 D.n ℚ} (hw : w ∈ U) (o : ∀ a ∈ U, w ⬝ᵥ w825663 D.L ℚ *ᵥ a = 0) : w = 0 := by
  by_contra ne
  have p := (w716345 h.1).dotProduct_mulVec_pos (x := w729349 w) fun e => ne (funext fun i => by simpa [w729349] using congrFun e i)
  have z := w211200 (Matrix.toLinearMap₂' ℝ (w825663 D.L ℝ) (w729349 w)) ⊥ (fun a ha => by
    rw [Matrix.toLinearMap₂'_apply', w330584, o a ha]; simp) (w443828 h (w990276 hw))
  rw [Matrix.toLinearMap₂'_apply', Submodule.mem_bot] at z
  rw [star_trivial, w928618, z, neg_zero] at p
  exact p.false
theorem w497516 (h : w323984 D.L D.y₀ γ) {N : ℕ} (d : D.v699124 U N) : D.v699124 (U.map (w430843 γ).mulVecLin) N := by
  refine ⟨d.1, fun a => ?_⟩
  obtain ⟨b, hb, o⟩ := d.2 (γ⁻¹.1 *ᵥ a)
  refine ⟨γ.1 *ᵥ b, ⟨_, hb, (w680328 _ _).symm⟩, ?_⟩
  rintro _ ⟨v, w573381, rfl⟩
  have e : (N : ℚ) • w684624 a - w684624 (γ.1 *ᵥ b) = w656176 ℚ γ *ᵥ ((N : ℚ) • w684624 (γ⁻¹.1 *ᵥ a) - w684624 b) := by
    rw [mulVec_sub, mulVec_smul, w680328, w680328, mulVec_mulVec, (w619373 γ).1, one_mulVec]
  rw [e, ← o v w573381, ← vecMul_transpose, ← dotProduct_mulVec]
  change _ ⬝ᵥ _ *ᵥ _ *ᵥ w656176 ℚ γ *ᵥ v = _
  rw [mulVec_mulVec, mulVec_mulVec, w924887 h]
theorem v159054 (lv : F.w249175) (w599009 : F.w997614) (h : w323984 D.L D.y₀ γ) (o : D.w496948 U y) :
    D.w496948 (U.map (w430843 γ).mulVecLin) (v089970 γ y) ∧ v089970 γ '' D.v460018 U y = D.v460018 (U.map (w430843 γ).mulVecLin) (v089970 γ y) ∧
      D.w457948 (U.map (w430843 γ).mulVecLin) (v089970 γ y) = D.w457948 U y := by
  obtain ⟨a, b, c, -⟩ := w599009 D D _ U y ((lv D 1).2 γ h) o
  rw [w555126] at a b c
  exact ⟨a, b, c⟩
theorem w035153 {v : w295602 D.n ℝ} (w573381 : v ∈ w398963 U) : v089970 γ v ∈ w398963 (U.map (w430843 γ).mulVecLin) := by
  rw [← w555126]
  exact w211200 (w343542 (w430843 γ)).mulVecLin _ (fun a ha => by rw [mulVecLin_apply, ← w149188]; exact w990276 ⟨a, ha, rfl⟩) w573381

theorem w410494 (lv : F.w249175) (w924829 : F.w311857) (w497427 : F.w973823) (w599009 : F.w997614) (alg : w655437) : F.w321718 := by
  rintro D _ κ _ θ 𝒯 m0 w894543 b rfl
  have w080424 : ∀ U y, D.w668408 U y → v232593 D.L D.y₀ U = D.v460018 U y := fun U y a => Set.ext fun v => and_congr_right fun _ =>
    ⟨fun h => sub_mem h a.2.2, fun h => by have := add_mem h a.2.2; rwa [sub_add_cancel] at this⟩
  have sp : ∀ S, D.w060384 S ↔ ∃ U y, D.w668408 U y ∧ S = w059429 (D.w499190 3) (D.v460018 U y) := fun S =>
    ⟨fun ⟨U, s, ⟨y, hy⟩, e⟩ => ⟨U, y, ⟨hy.1, s, hy.2⟩, by rw [← w080424 U y ⟨hy.1, s, hy.2⟩]; exact e⟩,
      fun ⟨U, y, a, e⟩ => ⟨U, a.2.1, ⟨y, a.1, a.2.2⟩, by rw [w080424 U y a]; exact e⟩⟩
  refine ⟨sp, fun p hp => ?_⟩
  have am := (w924829 D ⊥ p (w536226 hp)).2.2.2.2.1
  have le : ∀ U, D.w668408 U p → D.v460018 (D.v804134 p) p ⊆ D.v460018 U p := fun U a v h => ⟨h.1, w627527 (V := D.v804134 p) (sInf_le a.2) h.2⟩
  have mv : ∀ U y, D.w668408 U y → p ∈ w059429 (D.w499190 3) (D.v460018 U y) → ∃ γ ∈ D.w499190 3, D.w668408 (U.map (w430843 γ).mulVecLin) p ∧
      v089970 γ '' D.v460018 U y = D.v460018 (U.map (w430843 γ).mulVecLin) p ∧ D.w457948 (U.map (w430843 γ).mulVecLin) p = D.w457948 U y := by
    rintro U y a ⟨γ, hγ, v, w573381, rfl⟩
    obtain ⟨o, e⟩ := (w497427 D U y (w115923 a)).1 v w573381
    obtain ⟨c, d, f⟩ := v159054 lv w599009 (((lv D 3).1 γ).1 hγ).1 o
    exact ⟨γ, hγ, ⟨hp, c.2.1, w035153 (by simpa using add_mem w573381.2 a.2.2)⟩, by rw [← d, w898133 w573381.2], f.trans e⟩
  have w293545 := fun U y (a : D.w668408 U y) => (alg D 3 κ θ 𝒯 m0 w894543 b U y (w115923 a)).2
  have w470490 : p ∈ D.w245002 p := w828154 _ _ (w529582 hp)
  refine ⟨⟨⟨(sp _).2 ⟨_, _, am, rfl⟩, w470490⟩, fun S h => ?_⟩, w293545 _ _ am, fun N => ⟨?_, ?_⟩⟩
  · obtain ⟨U, y, a, rfl⟩ := (sp S).1 h.1
    obtain ⟨γ, hγ, c, d, -⟩ := mv U y a h.2
    rintro _ ⟨δ, hδ, v, w573381, rfl⟩
    obtain ⟨w, hw, rfl⟩ := d.symm.subset (le _ c w573381)
    exact ⟨δ * γ, mul_mem hδ hγ, w, hw, (w963817 _ _ _).symm⟩
  · rintro ⟨U, y, a, d, e⟩
    obtain ⟨γ, hγ, c, -, f⟩ := mv U y a (e ▸ w470490)
    exact ⟨_, c, f.trans ((w293545 U y a).symm.trans ((congrArg _ e.symm).trans (w293545 _ _ am))),
      w497516 (((lv D 3).1 γ).1 hγ).1 d⟩
  · rintro ⟨U, a, e, d⟩
    exact ⟨U, p, a, d, congrArg (w059429 (D.w499190 3)) (((w497427 D _ p (w115923 am)).2.1 U (w115923 a) (le U a)).2 e.le)⟩
end v286093

end w581521
