import P.M97374

set_option autoImplicit false
noncomputable section
open w630365 CategoryTheory MonObj Matrix Multiplicative MulAction

namespace w872523.P.w518261

section
variable {w400965 β : Type} [Group w400965] [Fintype β] [DecidableEq β]

def ev (n : ℕ+) : w872523.w603599 →+* ZMod n := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp w872523.w603599.subtype

theorem w191849 {κ : Type} (n : ℕ+) (u : Matrix κ β w872523.w603599) : w872523.w293067 n u = u.map (ev n) := rfl

def v481252 (L : w872523.w911996 w400965 β) (n : ℕ+) : MulAction w400965 (β → ZMod n) where
  smul s p := w872523.w293067 n (L.ρ s) *ᵥ p
  one_smul p := by
    change w872523.w293067 n (L.ρ 1) *ᵥ p = p
    rw [map_one, w191849, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  mul_smul s t p := by
    change w872523.w293067 n (L.ρ (s * t)) *ᵥ p = w872523.w293067 n (L.ρ s) *ᵥ (w872523.w293067 n (L.ρ t) *ᵥ p)
    rw [map_mul, w191849, w191849, w191849, Matrix.map_mul, mulVec_mulVec]

def pm (L : w872523.w911996 w400965 β) (n : ℕ+) : w400965 →* Equiv.Perm (β → ZMod n) :=
  letI := v481252 L n
  { toFun := MulAction.toPerm
    map_one' := Equiv.ext (one_smul w400965)
    map_mul' := fun s t => Equiv.ext (mul_smul s t) }

theorem w174453 (L : w872523.w911996 w400965 β) (n : ℕ+) (s : w400965) (p : β → ZMod n) :
    pm L n s p = w872523.w293067 n (L.ρ s) *ᵥ p := rfl
end

theorem w332157 {β : Type} [Fintype β] [DecidableEq β] (n : ℕ+) [Fact (n : ℕ).Prime]
    (hβ : Fintype.card β ≠ 0) (S : Subgroup (Equiv.Perm (β → ZMod n))) (hS : IsPGroup (n : ℕ) S)
    (h0 : ∀ x ∈ S, x 0 = 0) : ((n : ℕ) : ℕ∞) ≤ (fixedPoints S (β → ZMod n)).encard := by
  have w672845 : (n : ℕ) ∣ Nat.card (β → ZMod n) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
    exact dvd_pow_self _ hβ
  have h1 : Nat.card (β → ZMod n) % n = Nat.card (fixedPoints S (β → ZMod n)) % n :=
    hS.card_modEq_card_fixedPoints _
  have w418463 : (n : ℕ) ∣ Nat.card (fixedPoints S (β → ZMod n)) :=
    Nat.dvd_of_mod_eq_zero (by rw [← h1]; exact Nat.mod_eq_zero_of_dvd w672845)
  have w713276 : (fixedPoints S (β → ZMod n)).Nonempty := ⟨0, fun x => h0 x.1 x.2⟩
  have hfin : (fixedPoints S (β → ZMod n)).Finite := Set.toFinite _
  haveI := w713276.to_subtype
  rw [← hfin.cast_ncard_eq, ← Nat.card_coe_set_eq]
  exact_mod_cast Nat.le_of_dvd Nat.card_pos w418463

theorem v062926 {K : w186652} {A : w864268 K} {g : ℕ} (Φ : w872523.w196953 A g) (n : ℕ+) (s : w872523.v419327 K)
    (h : ∀ P : w872523.w207321 A, P ^ (n : ℕ) = 1 → w872523.v089970 s P = P) (p : w810138.w613553 g → ZMod n) :
    pm Φ.L n s p = p := by
  have e := Φ.law s n p
  rw [h (Φ.t n (ofAdd p)) (((Φ.w560527 n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩))] at e
  rw [w174453]
  exact (ofAdd.injective ((Φ.w560527 n).1 e)).symm

theorem v233583 {K : w186652} {A : w864268 K} {g : ℕ} (Φ : w872523.w196953 A g) (hg : g ≠ 0) (n : ℕ+)
    (hn : (n : ℕ).Prime) (H : Subgroup (w872523.v419327 K))
    (hs : ∀ s ∈ H, ∃ k : ℕ, ∀ P : w872523.w207321 A, P ^ (n : ℕ) = 1 → w872523.v089970 (s ^ (n : ℕ) ^ k) P = P) :
    ((n : ℕ) : ℕ∞) ≤ {P : w872523.w207321 A | IsOfFinOrder P ∧ ∀ s ∈ H, w872523.v089970 s P = P}.encard := by
  haveI := Fact.mk hn
  have hG : IsPGroup (n : ℕ) (H.map (pm Φ.L n)) := by
    rintro ⟨x, hx⟩
    obtain ⟨s, w944985, rfl⟩ := Subgroup.mem_map.1 hx
    obtain ⟨k, hk⟩ := hs s w944985
    refine ⟨k, Subtype.ext ?_⟩
    have e : pm Φ.L n (s ^ (n : ℕ) ^ k) = 1 := Equiv.ext (v062926 Φ n _ hk)
    rw [map_pow] at e
    simpa using e
  have hc : Fintype.card (w810138.w613553 g) ≠ 0 := by
    simp only [w810138.w613553, Fintype.card_sum, Fintype.card_fin]; omega
  have hinj : Set.InjOn (fun p : w810138.w613553 g → ZMod n => Φ.t n (ofAdd p))
      (fixedPoints (H.map (pm Φ.L n)) (w810138.w613553 g → ZMod n)) :=
    fun p _ q _ h => ofAdd.injective ((Φ.w560527 n).1 h)
  refine (w332157 n hc _ hG ?_).trans (hinj.encard_image.symm.le.trans (Set.encard_mono ?_))
  · intro x hx
    obtain ⟨s, -, rfl⟩ := Subgroup.mem_map.1 hx
    rw [w174453, mulVec_zero]
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨(n : ℕ), n.pos,
      ((Φ.w560527 n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)⟩, fun s w944985 => ?_⟩
    have e : pm Φ.L n s p = p := hp ⟨pm Φ.L n s, Subgroup.mem_map_of_mem _ w944985⟩
    rw [w174453] at e
    show w872523.v089970 s (Φ.t n (ofAdd p)) = Φ.t n (ofAdd p)
    rw [Φ.law, e]

end w872523.P.w518261

open w630365 in
theorem w872523.P.w720009 (hW : w872523.w731238) : w872523.w518261 := by
  intro K _ A _ Φ X hT hd l hl hs
  have h := w872523.P.w518261.v233583 Φ hd ⟨l, hl.pos⟩ hl (fixingSubgroup (w872523.v419327 K) {ζ : v864631 | IsOfFinOrder ζ})
    (fun s w944985 => hs s fun ζ hζ => (mem_fixingSubgroup_iff _).1 w944985 ζ hζ)
  have h' : (l : ℕ∞) ≤ _ := h
  have hsub : {P : w872523.w207321 A | IsOfFinOrder P ∧
        ∀ s ∈ fixingSubgroup (w872523.v419327 K) {ζ : v864631 | IsOfFinOrder ζ}, w872523.v089970 s P = P} ⊆
      {P : w872523.w207321 A | IsOfFinOrder P ∧
        ∀ s : v864631 ≃ₐ[K] v864631, (∀ x, w872523.w974330 x → s x = x) → w872523.v089970 s P = P} :=
    fun P hP => ⟨hP.1, fun s hs' => hP.2 s ((mem_fixingSubgroup_iff _).2 fun ζ hζ => hs' ζ (hW.1 ζ hζ))⟩
  exact_mod_cast h'.trans ((Set.encard_mono hsub).trans hT.1)
