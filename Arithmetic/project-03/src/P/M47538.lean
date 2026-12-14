import P.M17088
import P.M30299
import P.M00987
import P.M41904

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module
noncomputable section
namespace w357067.w664428

variable {K M : w870640} {A B C : w589644 K} {e : w340002 →+* ℂ} {ε : ℚ → w340002} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : w811617 (Fin g) →+ v790910.w207321 A}
variable {T : w811617 (w634662 (Fin g)) ≃ₗ[ℚ] w811617 (w634662 (Fin g))} {l : ℕ}

theorem w430761.lift (h : w269095 A X π) (z : w430761 π.ker T l) {γ : v419327 K} (f : w409063 A ε γ) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin g)), c ∣ N →
      (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
        ∀ b, π (N • b) = 0 → γ.1 (ε (w419095 a b)) = ε (w419095 (U a) (U b))) →
      ∀ a, 8 • a ∈ w123946.w829584 _ → T.symm (w259928 (fun _ : Fin 8 => U) (T a)) - a ∈ w123946.w829584 _ := by
  obtain ⟨k₁, m, m0, k₂⟩ := h.ker
  have t := X.w691979.w178655 2 le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = m * (m * 8) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by rw [hc]; positivity
  refine ⟨c, c0, fun N U ⟨d, hd⟩ u a ha => ?_⟩
  have lv : ∀ {j : ℕ} {a}, j ∣ c → π (j • a) = 0 → π (N • a) = 0 := fun ⟨i, p⟩ q => by
    rw [hd, p, mul_assoc, mul_comm, mul_smul, map_nsmul, q, smul_zero]
  have l1 : ∀ {a}, π a = 0 → π (N • a) = 0 := fun q => by rw [map_nsmul, q, smul_zero]
  have u1 : ∀ {a}, π a = 0 → π (U a) = 0 := fun q => by rw [← (u _ (l1 q)).1, q, smul_zero]
  have w355283 : ∀ a, π (8 • a) = 0 → π (U a - a) = 0 := fun a q => by
    rw [map_sub, ← (u _ (lv ⟨m * m, by rw [hc]; ring⟩ q)).1, f.1 _ (map_nsmul π 8 a ▸ q), sub_self]
  obtain ⟨y, hy⟩ : ∃ y : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin g), ∀ a, y (8 • a) = U a - a :=
    ⟨(8 : ℚ)⁻¹ • (U - LinearMap.id), fun a => by
      rw [map_nsmul, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num⟩
  convert z.keep y (fun x q => ?_) (fun x q b hb => ?_) _ ha using 1
  · refine T.injective (w953828 fun i => ?_)
    rw [map_sub, T.apply_symm_apply, T.apply_symm_apply, map_sub, w592463, w592463, map_nsmul T,
      map_nsmul (w314679 i), hy]
  · obtain ⟨x, rfl⟩ := w547089 (m := 8) (by decide) x
    exact hy x ▸ w355283 x q
  obtain ⟨x, rfl⟩ := w547089 (m := 8) (by decide) x
  have x1 : π (c • x) = 0 := by
    rw [hc, mul_smul, mul_smul]
    exact k₂ _ (w255456 fun w p => by
      simpa only [w475927, map_nsmul, LinearMap.smul_apply, smul_comm m 8] using q _ (k₂ w p))
  obtain ⟨b, rfl⟩ := w547089 c0 b
  have w747348 : c • γ⁻¹ • π b = 0 := by rw [← smul_comm, ← map_nsmul, hb, smul_zero]
  obtain ⟨s, hs⟩ := h.w069986 _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨c, Nat.pos_of_ne_zero c0, w747348⟩)
  rw [← hs, ← map_nsmul] at w747348
  have w247127 : π (b - U s) = 0 := by
    rw [map_sub, ← (u _ (lv dvd_rfl w747348)).1, hs, smul_inv_smul, sub_self]
  obtain ⟨v, w573381⟩ := w547089 (m := 8) (by decide) (c • s)
  obtain ⟨z₁, e₁⟩ := w938414.w622947 (k₁ (u1 x1)) (k₁ w247127)
  obtain ⟨z₂, e₂⟩ := w938414.w622947 (k₁ x1) (k₁ w247127)
  obtain ⟨z₃, e₃⟩ := q _ (w355283 v (w573381 ▸ w747348))
  obtain ⟨w094868, e₄⟩ := q _ w747348
  have e₅ := (u x (lv dvd_rfl x1)).2 _ (l1 w747348)
  have e₆ : w419095 x (c • s) = w094868 * (1 / 8) := by
    rw [← e₄, w475927 (8 • x), map_nsmul (w435612 _), LinearMap.smul_apply, nsmul_eq_mul, w475927]
    ring
  rw [e₆, (w938414.w662204 t _ _).1, map_zpow₀, f.2, ← (w938414.w662204 t _ _).1, ← e₆] at e₅
  have e₇ : ε (w419095 (U x) (U (c • s)) - w419095 x (c • s)) = 1 := mul_right_cancel₀ (w938414.w662204 t 0 _).2
    (by rw [← t.add, sub_add_cancel, one_mul, e₅])
  obtain ⟨w158059, e₈⟩ := (w367101 _).1 ((X.w457948.ex _).symm.trans (by
    rw [two_mul, t.add, e₇, one_mul, map_one]))
  have w437849 := congrArg (fun w => w419095 x (U w - w)) w573381
  refine ⟨z₁ - z₂ - z₃ + w158059, ?_⟩
  simp only [hy]
  simp only [w475927, map_sub, map_nsmul, LinearMap.sub_apply, LinearMap.smul_apply] at e₁ e₂ e₃ e₈ w437849 ⊢
  simp only [nsmul_eq_mul] at e₁ e₂ e₃ e₈ w437849 ⊢
  push_cast at *
  linear_combination e₁ - e₂ - e₃ + e₈ - w437849

end w357067.w664428

end
