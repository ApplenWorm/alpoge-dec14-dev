import P.M82119
import P.M51775

namespace w595962.v240081.w695760

open w242173.K w123946 Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {e : V (Fin g) →ₗ[ℝ] V (Fin g)}

theorem w581171 {z : V (Fin g)} (h : ∀ y, sym y z = 0) : z = 0 := by
  have e := h (z.2, -z.1)
  simp only [sym, neg_dotProduct, sub_neg_eq_add] at e
  have h₁ : 0 ≤ z.1 ⬝ᵥ z.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h₂ : 0 ≤ z.2 ⬝ᵥ z.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))

theorem v639987 (he : w780547 Ω e) {x : V (Fin g)} (h : ∀ y, sym (e y) x = 0) : e x = 0 :=
  w581171 fun y => by rw [← he.adjoint]; exact h y

theorem w465734 {v : w811617 (Fin g)} (w573381 : v ≠ 0) : ∃ s : ℚ, s • v ∉ w829584 (Fin g) := by
  by_contra! h
  apply w573381
  have w755921 : ∀ q : ℚ, (∀ s : ℚ, s * q ∈ AddSubgroup.zmultiples (1 : ℚ)) → q = 0 := fun q hq => by
    by_contra q₀
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 (hq (2 * q)⁻¹)
    rw [zsmul_eq_mul, mul_one] at hz
    have : (z : ℚ) * 2 = 1 := by rw [hz]; field_simp
    have : z * 2 = 1 := by exact_mod_cast this
    omega
  ext i
  · exact w755921 _ fun s => (h s).1 i trivial
  · exact w755921 _ fun s => (h s).2 i trivial

theorem w175901 (he : w780547 Ω e) {U : Submodule ℚ (w811617 (Fin g))} (top : U ≠ ⊤)
    (hU : ∀ x, e x = x ↔ x ∈ Submodule.span ℝ (v382633 '' U)) :
    (∃ δ : ℕ, δ ≠ 0 ∧ ∀ l, ∃ l', δ • e (w502884 l) = w502884 l') ∧ ∃ u : w811617 (Fin g), u ∉ w829584 (Fin g) ∧ e (v382633 u) = 0 := by
  classical
  have w526719 : ∀ u ∈ U, e (v382633 u) = v382633 u := fun u hu => (hU _).2 (Submodule.subset_span ⟨u, hu, rfl⟩)
  have w775305 : ∀ x, (∀ u ∈ U, sym (v382633 u) x = 0) → ∀ w ∈ Submodule.span ℝ (v382633 '' U), sym w x = 0 := by
    intro x hx w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, rfl⟩ := hw
      exact hx u hu
    | zero => simp [sym]
    | add a b _ _ ha hb => rw [w561525.w728276, ha, hb, add_zero]
    | smul t a _ ha => rw [w561525.w370283, ha, mul_zero]
  have kill : ∀ x, (∀ u ∈ U, sym (v382633 u) x = 0) → e x = 0 := fun x hx =>
    v639987 he fun y => w775305 x hx _ ((hU _).1 (he.idempotent y))
  let B : LinearMap.BilinForm ℚ (w811617 (Fin g)) := LinearMap.mk₂ ℚ w419095 w349123
    (fun c a b => by rw [w476317, smul_eq_mul]) w713554 (fun c a b => by rw [w295747, smul_eq_mul])
  have hB : ∀ a b, B a b = w419095 a b := fun _ _ => rfl
  have refl : B.IsRefl := fun a b hab => by rw [hB] at hab ⊢; rw [w944183, hab, neg_zero]
  have zero : ∀ v : w811617 (Fin g), (∀ u ∈ U, w419095 u v = 0) → e (v382633 v) = 0 := fun v w573381 =>
    kill _ fun u hu => by rw [w591926, w573381 u hu, Rat.cast_zero]
  have hc : IsCompl U (B.orthogonal U) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate refl
      (LinearMap.BilinForm.Nondegenerate.ofSeparatingRight fun x hx => Subtype.ext (w225778 (by
        show v382633 (x : w811617 (Fin g)) = v382633 0
        rw [w487470, ← w526719 _ x.2]
        exact zero _ fun u hu => (hx ⟨u, hu⟩ : w419095 u x = 0))))
  have dec : ∀ a, ∃ b, e (v382633 a) = v382633 b := fun a => by
    obtain ⟨u, hu, v, w573381, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top : a ∈ U ⊔ B.orthogonal U)
    exact ⟨u, by rw [w519803, map_add, w526719 u hu, zero v fun w hw =>
      (LinearMap.BilinForm.mem_orthogonal_iff.1 w573381) w hw, add_zero]⟩
  have ne : B.orthogonal U ≠ ⊥ := fun h => top (by simpa [h] using hc.sup_eq_top)
  obtain ⟨v, w573381, v₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨s, hs⟩ := w465734 v₀
  refine ⟨?_, s • v, hs, by rw [w610950, map_smul, zero v fun w hw =>
    (LinearMap.BilinForm.mem_orthogonal_iff.1 w573381) w hw, smul_zero]⟩
  have w038678 : ∀ l, ∃ n : ℕ, n ≠ 0 ∧ ∃ l', n • e (w502884 l) = w502884 l' := fun l => by
    obtain ⟨b, hb⟩ := dec (w647555 l)
    obtain ⟨n, n₀, hn⟩ := w044336 b
    obtain ⟨l', hl'⟩ := w441890.1 hn
    exact ⟨n, n₀, l', by rw [← w135044, hb, ← Nat.cast_smul_eq_nsmul ℝ, ← w882731, hl', w135044]⟩
  choose n hn m hm using w038678
  obtain ⟨S, gen⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  refine ⟨∏ l ∈ S, n l, Finset.prod_ne_zero_iff.2 fun l _ => hn l, fun l => ?_⟩
  induction (gen ▸ Submodule.mem_top : l ∈ Submodule.span ℤ (S : Set _)) using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n hl
    exact ⟨(k : ℤ) • m l, by rw [hk, mul_nsmul, hm, w561525.w586524, Int.cast_natCast, Nat.cast_smul_eq_nsmul]⟩
  | zero => exact ⟨0, by simp [w561525.w488219]⟩
  | add l l' _ _ a a' =>
    obtain ⟨k, hk⟩ := a
    obtain ⟨k', hk'⟩ := a'
    exact ⟨k + k', by rw [w561525.w240570, w561525.w240570, map_add, smul_add, hk, hk']⟩
  | smul z l _ a =>
    obtain ⟨k, hk⟩ := a
    exact ⟨z • k, by rw [w561525.w586524, w561525.w586524, map_smul, smul_comm, hk]⟩

end w595962.v240081.w695760
