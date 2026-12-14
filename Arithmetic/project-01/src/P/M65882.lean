import P.M65028
import P.M23041
import P.M62736

noncomputable section
namespace w439130.w078010.w044297
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w906888
open w439130.V.v748001 (w714333)
open w357961.w080701 (w702044)

namespace v999155
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : v999155 p α β κ)

private theorem w425929 {r w : D.Field} (hr : r ∈ D.v064536)
    (hw : w ∈ D.v814383 D.w184295) :
    ∃ Q : w007973 (w702044 p) D.n α,
      algebraMap _ D.Field Q = algebraMap _ D.Field D.w691975 ^ D.w657352 * (r * w) ∧
      D.w799342 Q ∈ (D.w767405 0 ⊔ D.w175660) * w271546 p _ (w702044 p) 1 (D.c ^ 2 : ℕ) := by
  have h4 : (D.n * D.N + 1) * D.w184295 ≤ D.c := by
    have e1 : (D.n * D.N + 1) * D.w184295 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.w184295 := by
      calc (D.n * D.N + 1) * D.w184295 = 1 * ((D.n * D.N + 1) * D.w184295) := (one_mul _).symm
        _ ≤ 4 * (D.n + 1) * ((D.n * D.N + 1) * D.w184295) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have e2 : 4 * (D.n + 1) * (D.n * D.N + 1) * D.w184295 ≤
        (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.w184295 + D.n * D.N + D.N + 1) :=
      calc _ ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.w184295 + D.n * D.N + D.N + 1 := by omega
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
    exact e1.trans (e2.trans D.w853265)
  have w058584 : D.k ≤ D.k' := by
    have h1 : D.k ≤ D.w184295 := by
      have hw : D.k ≤ D.v225305 := by
        unfold v225305
        calc D.k ≤ D.k + 1 := Nat.le_succ _
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
      unfold w184295
      calc D.k ≤ D.v225305 := hw
        _ ≤ 2 * D.v225305 := by omega
        _ ≤ 2 * D.v225305 * (D.H + 2) ^ (2 * D.len) := Nat.le_mul_of_pos_right _ h2
    have h2 : D.w184295 ≤ (D.n * D.N + 1) * D.w184295 := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : D.c ≤ D.c ^ 3 := Nat.le_self_pow (by norm_num) _
    exact h1.trans (h2.trans (h4.trans (h3.trans D.w724485)))
  obtain ⟨Z, -, w509380, w512847⟩ := D.w131308 hr w058584
  obtain ⟨O, hO, w455965⟩ := D.w125096 hw
  refine ⟨Z * O, ?_, ?_⟩
  · rw [map_mul, w509380, w455965, w657352]; ring
  rw [map_mul]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_right w512847) ?_
  have w494166 : D.w799342 O ∈ w271546 p _ (w702044 p) 1 ((D.n * D.N + 1) * D.w184295 : ℕ) :=
    ((D.w572395 (fun a : α => ((Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)))
      (Sum.inl_injective.comp Sum.inl_injective)).1 1 _ O hO)
  refine w439130.V.v801307.w338814.w282860 w494166 ?_
  have h5 : D.c ≤ D.c ^ 2 := Nat.le_self_pow (by norm_num) _
  exact_mod_cast h4.trans h5

theorem w115460 (𝒞 : ℕ → Submodule (w702044 p) D.Field) (h𝒞 : D.w779231 𝒞) : D.w576900 𝒞 0 := by
  intro y hy Q hQ
  rw [pow_zero, pow_one, h𝒞.1, bot_sup_eq] at hy
  have hle : D.v814383 (D.w810337 0) ≤ D.v814383 D.w184295 :=
    D.v199028 (by
      exact_mod_cast Nat.le_of_add_right_le (D.w825157 (Nat.zero_le _)))
  obtain ⟨Q', hQ', hmem⟩ : ∃ Q' : w007973 (w702044 p) D.n α,
      algebraMap _ D.Field Q' = algebraMap _ D.Field D.w691975 ^ D.w657352 * y ∧
      D.w799342 Q' ∈ (D.w767405 0 ⊔ D.w175660) * w271546 p _ (w702044 p) 1 (D.c ^ 2 : ℕ) := by
    refine Submodule.mul_induction_on hy (fun r hr w hw => D.w425929 hr (hle hw)) ?_
    rintro x z ⟨w430436, hx, hQx⟩ ⟨w196408, hz, hQz⟩
    exact ⟨w430436 + w196408, by rw [map_add, hx, hz, mul_add], by rw [map_add]; exact add_mem hQx hQz⟩
  have : Q = Q' := IsFractionRing.injective (w007973 (w702044 p) D.n α) D.Field (hQ.trans hQ'.symm)
  subst this
  simpa using hmem

end v999155
end w439130.w078010.w044297
