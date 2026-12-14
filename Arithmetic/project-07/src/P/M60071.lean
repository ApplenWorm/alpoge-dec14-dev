module
public import P.M66704

@[expose] public section

namespace w439130.v262029.w374723.Field.v386368
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.w618655.Field
open Fintype (card)

namespace w371261

theorem w586498 {g g' : ℕ} {α : Type} {P : MvPolynomial α ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w903527 {g : ℕ} {α β : Type} {f : α → β} (hf : Function.Injective f) {P : MvPolynomial α ℤ}
    (hP : v992012 g P) : v992012 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem w013045 {g : ℕ} {τ τ' K : Type} [CommRing K] {y : τ → K} {y' : τ' → K} {x : K}
    (e : τ' ≃ τ) (hy : ∀ p, y' p = y (e p)) (hx : w854558 g y x) : w854558 g y' x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  have hinj : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, ?_, w903527 hinj hb, ?_⟩
  · exact fun h => hH (rename_injective _ hinj (by rw [h, map_zero]))
  · rw [aeval_rename]
    convert hz using 3
    funext o
    cases o with
    | none => rfl
    | some t => simp [hy]

def w118663 {σ : Type} (ν : Type) (S : v750023 σ) : S.U ⊕ S.T → w622015 ν S :=
  Sum.elim (fun u => ⟨.inl u, Finset.inl_mem_disjSum.2 u.2⟩)
    fun t => ⟨.inr (.inl t), Finset.inr_mem_disjSum.2 (Finset.mem_map_of_mem _ t.2)⟩

theorem w462950 {σ : Type} (ν : Type) (S : v750023 σ) : Function.Bijective (w118663 ν S) := by
  constructor
  · refine Function.Injective.of_comp (f := Subtype.val) ?_
    have w107972 : Subtype.val ∘ w118663 ν S = Sum.map Subtype.val (Sum.inl ∘ Subtype.val) := by
      funext p
      rcases p with p | p <;> rfl
    rw [w107972]
    exact Sum.map_injective.2 ⟨Subtype.val_injective, Sum.inl_injective.comp Subtype.val_injective⟩
  · rintro ⟨x, hx⟩
    rcases Finset.mem_disjSum.1 hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨.inl ⟨a, ha⟩, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hb
      exact ⟨.inr ⟨t, ht⟩, rfl⟩

theorem w909788 {g : ℕ} {σ ν : Type} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {S : v750023 σ}
    (hρ : ∀ i, v992012 g (ρ i)) (hS : S.v074912 g) (i : S.γ ⊕ (σ ⊕ ν)) : v992012 g (w929308 ρ S i) := by
  rcases i with j | i | k
  · exact w903527 Sum.inl_injective (hS.2.1 j)
  · refine w903527 ?_ (hS.2.2 i)
    rintro (a | a) (b | b) h <;> simp_all
  · exact w903527 Sum.inr_injective (hρ k)

end w371261

open w371261 in
theorem w737958 : w812021 := by
  intro G hG g σ ν K _ _ _ _ _ _ ρ S w hcard hρ hS w950536 w169195
  refine ⟨fun j => ?_, fun l => ?_⟩
  · exact hG (2 * g) S.γ K S.U S.H (w ∘ .inl) (by have := hS.1; omega)
      (fun j _ => w586498 (by omega) (hS.2.1 j)) w169195 j
  · have hsize := hG (2 * g) (S.γ ⊕ (σ ⊕ ν)) K (w622015 ν S) (w929308 ρ S) w
      (by rw [Fintype.card_sum]; have := hS.1; omega)
      (fun i _ => w586498 (by omega) (w909788 hρ hS i)) w950536 l
    refine w013045 (Equiv.ofBijective _ (w462950 ν S)) ?_ hsize
    rintro (p | p) <;> rfl

end w439130.v262029.w374723.Field.v386368
