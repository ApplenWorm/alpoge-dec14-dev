import P.M80026
import P.M60840

open Module Matrix w242173.K w123946 w892023
open w217432 hiding w340002
open w268597 (w340002)
open scoped InnerProductSpace
noncomputable section
namespace w357067

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : w870640} [NumberField M] {e : w340002 →+* ℂ} {ε : ℚ → w340002}

theorem w430424.low {Φ : v419327 M →* AddMonoid.End (w811617 n ⧸ w829584 n)} {l : ℕ} {L : AddSubgroup (w811617 n)}
    (h : w430424 Φ l L) {a : w811617 n} (ha : a ∈ w829584 n) : l • a ∈ L := (h.dual _).2 fun b hb => by
  obtain ⟨z, hz⟩ := w165144 ha (h.le b hb)
  refine ⟨z, hz ▸ ?_⟩
  change w869785 n _ _ = w869785 n _ _
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply]

theorem w430424.v469795 {Φ : v419327 M →* AddMonoid.End (w811617 n ⧸ w829584 n)} {l : ℕ} {L : AddSubgroup (w811617 n)}
    (h : w430424 Φ l L) : ∃ T : w811617 n ≃ₗ[ℚ] w811617 n,
      (∀ a b, w419095 (T a) (T b) = w419095 a b) ∧ ∀ a, T a ∈ L ↔ a ∈ w829584 n := by
  have hl := h.ne
  have w702372 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have m : ∀ a ∈ w829584 n, l • a ∈ L := fun _ => h.low
  obtain ⟨κ, _, _, u, v, G, hG⟩ := w089910 (β := w869785 n) (Λ := L) w990808 (fun x hx =>
    w964231 (w518462 n) fun i => by
      have := hx _ (m _ (w901565 i))
      rw [map_nsmul, w990808] at this
      exact neg_eq_zero.1 ((nsmul_eq_zero_iff.1 this).resolve_right hl)) h.dual
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range (Sum.elim u v)) := by
    rw [← (w518462 n).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ w702372, Nat.cast_smul_eq_nsmul,
      sub_eq_zero.1 (hG _ (m _ (w901565 i)))]
    exact sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩))
  let B := Module.Basis.mk (G.v777704 w990808) sp
  have c := Fintype.card_congr ((w518462 n).indexEquiv B)
  simp only [Fintype.card_sum] at c
  let σ : n ≃ κ := Fintype.equivOfCardEq (by omega)
  let T := (w518462 n).equiv B (σ.sumCongr σ)
  have t1 : ∀ i, T (w518462 n (.inl i)) = u (σ i) := fun i => by simp [T, B]
  have t2 : ∀ i, T (w518462 n (.inr i)) = v (σ i) := fun i => by simp [T, B]
  have k : (w869785 n).comp T T = w869785 n := LinearMap.BilinForm.ext_basis (w518462 n) (by
    rintro (i | i) (j | j) <;> rw [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe]
    · rw [t1, t1, G.w916375]
      simp [w869785, w518462, w419095]
    · rw [t1, t2, G.w606797]
      simp [w869785, w518462, w419095, Pi.single_apply, eq_comm]
    · rw [t2, t1, w990808, G.w606797]
      simp [w869785, w518462, w419095, Pi.single_apply, eq_comm]
    · rw [t2, t2, G.w340883]
      simp [w869785, w518462, w419095])
  replace k : ∀ a b, w419095 (T a) (T b) = w419095 a b := fun a b => LinearMap.congr_fun₂ k a b
  refine ⟨T, k, fun a => ⟨fun ha => w904698.2 ?_, fun ha => ?_⟩⟩
  · rintro (i | i)
    · rw [w260909, Sum.elim_inl, ← (w658549 a i).1, ← k, t2]
      exact (h.dual _).1 ha _ (G.mem _).2
    · obtain ⟨z, hz⟩ := (h.dual _).1 ha _ (G.mem (σ i)).1
      rw [← t1, k, (w658549 a i).2] at hz
      exact ⟨-z, by rw [w260909, Sum.elim_inr, Int.cast_neg, ← hz, neg_neg]⟩
  · rw [← (w518462 n).sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨z, hz⟩ := w904698.1 ha i
    rw [hz, map_smul, Int.cast_smul_eq_zsmul]
    refine zsmul_mem ?_ z
    rcases i with i | i
    exacts [t1 i ▸ (G.mem _).1, t2 i ▸ (G.mem _).2]

end w357067

end
