import P.M13966

noncomputable section
namespace w439130.w078010
open NumberField Matrix

namespace w761962

variable {F : Type} [Field F] [NumberField F]

theorem w393526 {α : Type} (v : FinitePlace F) (s : Finset α) (f : α → F)
    (h : ∀ a ∈ s, v (f a) ≤ 1) : v (∑ a ∈ s, f a) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem w130576 {ι κ : Type} [Fintype κ] (v : FinitePlace F) (A : Matrix ι κ F) (a : κ → F)
    (hA : ∀ i k, v (A i k) ≤ 1) (ha : ∀ k, v (a k) ≤ 1) (l : ι) : v ((A *ᵥ a) l) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine w393526 v _ _ fun k _ => ?_
  rw [MulHomClass.map_mul v]
  exact (mul_le_mul (hA l k) (ha k) (apply_nonneg v _) zero_le_one).trans_eq (one_mul 1)

theorem w794822 (v : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 F, (y : F) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F _ y

theorem w403689 {x : F} (h : ∀ v : FinitePlace F, v x ≤ 1) : IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 F) F x fun v => by
      have w573381 := h (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at w573381
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 (by exact_mod_cast w573381)
  exact RingOfIntegers.isIntegral_coe y

end w761962

open scoped Classical in
open w761962 in
theorem w463056 : w761962 := by
  intro F ι _ _ _ _ n M Φ T w G₁ G₂ G₃ hw hΦ h₁ h₂ h₃ hfin
  have m₁ : ∀ a, a ∈ G₁ ↔ a ∈ w124352 M Φ T := fun a => by rw [← SetLike.mem_coe, h₁]
  have m₂ : ∀ a, a ∈ G₂ ↔ a ∈ w124352 M Φ {w} := fun a => by rw [← SetLike.mem_coe, h₂]
  have m₃ : ∀ a, a ∈ G₃ ↔ a ∈ w124352 M Φ (insert w T) := fun a => by
    rw [← SetLike.mem_coe, h₃]
  have w738511 : ∀ v ∈ T, v ≠ w := fun v w573381 h => hw (h ▸ w573381)
  have w769486 := hΦ w (Finset.mem_insert_self w T)
  have w538297 : ∀ v ∈ T, ∀ i l, v ((Φ v * M) i l) ≤ 1 := fun v w573381 =>
    hΦ v (Finset.mem_insert_of_mem w573381)
  have hint : ∀ a ∈ w599833 F n, ∀ (v : FinitePlace F) k, v (a k) ≤ 1 := fun a ha v k =>
    w794822 v (ha k)
  have hA₁ : w599833 F n ≤ G₁ := fun a ha => (m₁ a).2
    ⟨fun v w573381 l => w130576 v _ a (w538297 v w573381) (hint a ha v) l, fun v _ k => hint a ha v k⟩
  have hA₂ : w599833 F n ≤ G₂ := fun a ha => (m₂ a).2
    ⟨fun v w573381 l => by
      rw [Finset.mem_singleton.1 w573381]
      exact w130576 w _ a w769486 (hint a ha w) l, fun v _ k => hint a ha v k⟩
  have h13 : G₁ ≤ G₃ := fun a ha => by
    obtain ⟨w660186, hout⟩ := (m₁ a).1 ha
    refine (m₃ a).2 ⟨fun v w573381 l => ?_, fun v w573381 k => hout v (fun h => w573381
      (Finset.mem_insert_of_mem h)) k⟩
    rcases Finset.mem_insert.1 w573381 with rfl | w573381
    · exact w130576 v _ a w769486 (hout v hw) l
    · exact w660186 v w573381 l
  have h23 : G₂ ≤ G₃ := fun a ha => by
    obtain ⟨w660186, hout⟩ := (m₂ a).1 ha
    refine (m₃ a).2 ⟨fun v w573381 l => ?_, fun v w573381 k => hout v (fun h => w573381
      (Finset.mem_singleton.1 h ▸ Finset.mem_insert_self w T)) k⟩
    rcases Finset.mem_insert.1 w573381 with rfl | w573381
    · exact w660186 v (Finset.mem_singleton_self v) l
    · exact w130576 v _ a (w538297 v w573381)
        (hout v fun h => w738511 v w573381 (Finset.mem_singleton.1 h)) l
  have hinf : G₂ ⊓ G₁ = w599833 F n := by
    refine le_antisymm (fun a ha k => w403689 fun v => ?_) (le_inf hA₂ hA₁)
    obtain ⟨-, w070749⟩ := (m₂ a).1 ha.1
    obtain ⟨-, w047739⟩ := (m₁ a).1 ha.2
    by_cases w573381 : v ∈ T
    · exact w070749 v (fun h => w738511 v w573381 (Finset.mem_singleton.1 h)) k
    · exact w047739 v w573381 k
  change (w599833 F n).relIndex G₁ * (w599833 F n).relIndex G₂ ≤
    (w599833 F n).relIndex G₃
  have e₁ : (w599833 F n).relIndex G₁ = G₂.relIndex (G₁ ⊔ G₂) := by
    rw [AddSubgroup.relIndex_sup_right, ← AddSubgroup.inf_relIndex_right G₂ G₁, hinf]
  calc (w599833 F n).relIndex G₁ * (w599833 F n).relIndex G₂
      = (w599833 F n).relIndex (G₁ ⊔ G₂) := by
        rw [e₁, mul_comm, AddSubgroup.relIndex_mul_relIndex _ _ _ hA₂ le_sup_right]
    _ ≤ (w599833 F n).relIndex G₃ :=
        AddSubgroup.relIndex_le_of_le_right (sup_le h13 h23) hfin

end w439130.w078010
