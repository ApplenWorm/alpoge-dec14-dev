import P.M20782
import P.M50345
import P.M22024

set_option autoImplicit false
namespace w675311
open w341306.w438664 MvPolynomial

theorem w844368 : w566127 → w341306.w805434 → w352120 → w115538 := by
  intro w537204 gb lb s N n d a b p c θ k E _ _ _ _ F₀ hθ hF
  obtain ⟨T, fin, hT⟩ := w537204.w780749 N n d a b E _ _ hF
  obtain ⟨ε, -, w525304⟩ := (w537204.w553143 s N d).1
  have w685942 := fun (A : Type) [CommRing A] [Algebra k A] (F : w572068 s N A) D => ((w537204.w547636 s N A F).2.2.2.2.2.2.2.2.2 k D).1
  refine ⟨(Set.range fun α => F₀.coeff α) ∪ T, (w052614 _).union fin, ?_⟩
  rintro A' A e D δ M F ⟨fg, eA, e0, hA, hD⟩ le hi w653367 hM
  have mem : ∀ t, e * t ∈ A' → t ∈ w080348.v108557 A' eA := fun t h => ⟨1, by rwa [pow_one]⟩
  obtain ⟨G, hG⟩ := v105279 (w080348.v108557 A' eA) F₀ fun α => mem _ (hA _ (Or.inl ⟨α, rfl⟩))
  have cG : ∀ α, F₀.coeff α = ((G.coeff α : w080348.v108557 A' eA) : E) := fun α => by rw [← hG, coeff_map]; rfl
  have cF : ∀ α, F₀.coeff α = ((F.coeff α : A) : E) := fun α => by rw [← w653367, coeff_map]; rfl
  have w002935 := hT _ (w080348.v108557 A' eA).val.toRingHom (w553143 d G) Subtype.val_injective (fun t ht => ⟨⟨t, mem _ (hA _ (Or.inr ht))⟩, rfl⟩)
    (_root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [w910061, coeff_map, w525304, w525304, cG]; rfl)
  obtain ⟨q, y, w253539, hy⟩ := w083519 A' fg
  let _ := (Subalgebra.inclusion (w080348.le A' eA)).toRingHom.toAlgebra
  have : IsScalarTower k A' (w080348.v108557 A' eA) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := w080348.v807956 A' eA e0
  choose m B hB using fun j => lb s N n d a b c θ k A' (w080348.v108557 A' eA) _ y ⟨e, eA⟩ ⟨_, (hD j).2⟩ (v163401 A' (D j) (hD j).1)
    (v163401 _ (D j) (w080348.w050415 A' eA e0 _ (hD j).1 (hD j).2)) G hθ hy (Subtype.ext (mul_div_cancel₀ (D j e) e0).symm) (fun _ => rfl) w002935
  refine ⟨q + 1, fun i => Subalgebra.inclusion le (y i ^ ((∑ j, m j) * p)), p.factorial * (∑ j, |B j|) ^ (2 * p),
    fun i => (y i ^ ((∑ j, m j) * p)).2, fun φ => ?_⟩
  have le' := w080348.v494659 A' eA le e0 hi
  have h1 : w910061 (φ.comp (Subalgebra.inclusion le') : w080348.v108557 A' eA →+* ℂ) (w553143 d G) = w910061 (φ : A →+* ℂ) (w553143 d F) :=
    _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [w910061, w910061, coeff_map, coeff_map, w525304, w525304]
      exact congrArg φ (Subtype.ext ((cG _).symm.trans (cF _)))
  have h2 : ∀ j, w910061 (φ.comp (Subalgebra.inclusion le') : w080348.v108557 A' eA →+* ℂ) (w553143 d (w814801 (v163401 _ (D j) (w080348.w050415 A' eA e0 _ (hD j).1 (hD j).2)) G)) =
      ∑ i, φ (M j i) • w910061 (φ : A →+* ℂ) (w553143 d (w814801 (δ i) F)) := fun j => _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
    have h3 : ((∑ i, φ (M j i) • w910061 (φ : A →+* ℂ) (w553143 d (w814801 (δ i) F))) β).coeff α = φ (∑ i, M j i * δ i (F.coeff (ε β α))) := by
      rw [Finset.sum_apply, coeff_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, coeff_smul, w910061, coeff_map, w525304, w685942, map_mul, smul_eq_mul]
      rfl
    have h4 : ((∑ i, M j i * δ i (F.coeff (ε β α)) : A) : E) = D j (F.coeff (ε β α) : A) := by
      rw [hM j]; push_cast; rfl
    rw [h3, w910061, coeff_map, w525304, w685942]
    exact congrArg φ (Subtype.ext ((congrArg (D j) ((cG _).symm.trans (cF _))).trans h4.symm))
  have h5 := (gb p _ fun i => w526106 d θ F φ (δ i)).2.2.1 (M.map φ)
  have w911673 : φ M.det = (M.map φ).det := φ.map_det M
  rw [v034202, mul_comm, w911673, ← h5]
  have h7 := bound m B (fun i => φ.comp (Subalgebra.inclusion le) (y i)) (by rw [w253539, map_one]) _ _
    (fun R hR hy j => hB j (φ.comp (Subalgebra.inclusion le')) R hR hy) (gb p _ _).2.2.2
  simp only [← map_pow] at h7
  refine le_trans (le_of_eq (congrArg w341306.w923969 (_root_.funext fun j => ?_))) h7
  simp only [w526106]
  rw [h1, h2, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm

end w675311
