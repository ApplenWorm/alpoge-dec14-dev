import P.M86899
import P.M77763

set_option autoImplicit false
namespace w258468.w058555
open MvPolynomial
theorem v706521 {K L : Type} [Field K] [Field L] (φ : K →+* L) {m C N s r : ℕ} {κ : Fin C → K} {ξ : Fin N → K} {η : Fin s ⊕ Fin r → K} {f : Option (Fin r) → K} (h : w947202 m κ ξ η f) :
    w947202 m (φ ∘ κ) (φ ∘ ξ) (φ ∘ η) (φ ∘ f) := ⟨h.1, h.2.1, (map_ne_zero φ).2 h.2.2.1, fun o => ⟨(Sum.comp_elim φ κ (η ∘ .inr)).subst (motive := fun y => w341306.w618655.w851393 C y (φ (η o))) (v784864 φ (h.2.2.2.1 o).1),
      (Sum.comp_elim φ κ ξ).subst (motive := fun y => w341306.w618655.w787591 C y (φ (η o))) (w972899 φ (h.2.2.2.1 o).2)⟩, fun o => (Sum.comp_elim φ κ η).subst (motive := fun y => w341306.w618655.w787591 C y (φ (f o))) (w972899 φ (h.2.2.2.2 o))⟩
theorem snd (w248606 : w258468.w693866) (w573453 : w258468.w865545) (lq : w258468.w805600) (w130539 : w258468.w928547) (w142557 : w258468.w332352) (w185353 : w258468.w811810) : w258468.w849985 := fun qs => by
  obtain ⟨E, w879939, lq⟩ := lq
  obtain ⟨R, kl⟩ := w248606 E w879939
  refine (qs E R kl).imp fun c h => ⟨h.1, fun σ k _ _ _ K L _ _ _ _ j m C N s r κ ξ η f ⟨φ⟩ l w015032 Ω _ _ ρ e p g => ?_⟩
  let χ : K →+* ℂ := φ.comp j
  let ψ : k →+* ℂ := χ.comp (algebraMap k K)
  have w208323 : ψ = φ.comp (algebraMap k L) := RingHom.ext fun a => congrArg φ (j.commutes a)
  have H : w947202 m (ψ ∘ κ) (φ ∘ ξ) (χ ∘ η) (χ ∘ f) := by
    rw [w208323]
    exact v706521 φ w015032.2.2.2.1
  obtain ⟨n, ln, o⟩ := h.2 σ m C N s r _ (ψ ∘ ρ ∘ e) _ _ _ H l
  have w445233 : Sum.elim (ψ ∘ κ) (pre (ψ ∘ ρ ∘ e) n) = ψ ∘ Sum.elim κ (pre (ρ ∘ e) n) := (Sum.comp_elim ψ κ (pre (ρ ∘ e) n)).symm
  have f670928 : ∀ i, v749107 N (ψ ∘ κ) (ψ ∘ ρ ∘ e) i = ψ ∘ v749107 N κ (ρ ∘ e) i := fun i => funext fun _ => by simp only [v749107, Function.comp, map_sum, map_mul]
  have cf := (w142557 k K χ _ (Sum.elim κ (pre (ρ ∘ e) n))).2
  have e0 := fun x Q => w733208 (ι := Fin N) ψ (ψ := ψ) (RingHom.comp_id ψ).symm x Q
  simp only [v426013, w445233, f670928] at o
  obtain ⟨A, a, b, o⟩ | ⟨u, o⟩ | ⟨P, b, o⟩ | ⟨b, -, a, o⟩ := o
  · obtain ⟨Q, -, rfl⟩ := (cf _).1 n A b
    refine (a ?_).elim
    rw [w015032.2.2.1.eq_zero_of_aeval_eq_zero Q ((w733208 χ rfl _ Q).1 ((congrArg (eval · _) (funext fun i => map_div₀ χ _ _)).trans o)), map_zero]
  · exact (w015032.2.2.2.2 u (w185353 k K χ _ _ s r η n m (f u) w015032.1 w015032.2.1 o)).elim
  · obtain ⟨Q, d, rfl⟩ := (cf _).1 n P b
    obtain ⟨a, i, -, o⟩ | ⟨a, o⟩ := o
    · exact (o ((e0 _ Q).2 (g i ((w733208 φ w208323 ξ Q).1 a)))).elim
    · exact ⟨n, ln, Q, fun z => a ((w733208 φ w208323 ξ Q).2 z), d, fun i w => (e0 _ Q).1 (o i w)⟩
  · rw [((kl.2 b).1 n).resolve_left a] at o
    exact ((w130539 E Ω ℂ (ψ.comp ρ) e).1 b n o (w573453 E Ω ℚ (fun S => (p S).map fun f => f.toRingHom.toRatAlgHom) lq)).elim
end w258468.w058555
