import P.M12900

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.w892023
open Matrix Complex w581521.L w581521.w418758 W Ab PadicInt IntermediateField
open w245920.M hiding w600122 w101144
open w245920 (w509195 w704268 v729306)
open E (w870640)

theorem gen (l1 : w810138.v804937) (w079641 : w810138.v972529) (base : w810138.w006228) (a1 : w810138.w496287) (w271599 : w810138.w645496.w514288) (c2 : w230523.w817818) (f1 : w230523.w459039) (w924829 : F.w311857)
    (w485162 : F.w814132) (w753228 : w234091.w706953) (hk : w234091.w678707) (w603763 : w234091.w418758) (sk : w234091.w334258) (fin : w851932.w383877) (S : w911996) : w028999 S := by
  intro _ _ fx w553964 pl w592866 re sp _ s0 ht rk w691979 w085426 D y k l hl P i U 𝔢 d
  have w085608 : ∀ c : ℂ, (∀ σ : w509195, σ c = c) → ∃ q : ℚ, (q : ℂ) = c := fun c h => by
    obtain ⟨k', _, -, r, m⟩ := f1 ⊥ Unit (fun _ => c) {fun _ => c} fun σ _ => Finset.mem_singleton.2 (funext fun _ => h σ)
    rw [IntermediateField.finrank_bot, Finset.card_singleton] at r
    exact IntermediateField.mem_bot.1 ((IntermediateField.finrank_eq_one_iff.1 (r.antisymm Module.finrank_pos)).le (m ()))
  obtain ⟨-, m, -, kl⟩ := (w592866 D).choose_spec y i.1
  obtain ⟨g₀, -, ρ₀, τ₀, i₀, r, u₀, c₀⟩ := (re D).choose_spec y U 𝔢 d
  obtain ⟨c, w691979⟩ := w691979 D g₀
  obtain ⟨g, -, ρ, τ, j, k₁, h, le, f₁, -, int, w691979⟩ := w691979 y k U _ ρ₀ τ₀ i₀ r i u₀ c₀ (w924829 D U y d.2.1.1).1.choose_spec
  refine v569708 fx w085608 d m (kl _ _ d).1 (kl _ _ d).2.1 h (w085426 D y k l P i).2.1 (w085426 D y k l P i).1.1 (fun x p =>
    Set.mem_of_eq_of_mem (w993863 P.j x).symm (w439201 P w553964 (rk D y k 𝔢 i d.1 l x p))) (w846707 P w553964 pl fin ht i)
    (fun N B n1 w570428 w074350 w809400 w888237 => ?_) _ rfl
  have mk : ∀ σ ∈ w239167 k₁, ∃ (a : w427199 D.n ℤ_[l]), ∃ u v, w704268 (S.C D) σ y y a ∧ (S.C D).w180751 σ y y u ∧ w810138.w180751 σ τ τ v ∧
      w810138.w217070 3 (v 3) 1 ∧ v942538 U ρ u v := fun σ s => by
    obtain ⟨a, u, p⟩ := w892288 (p := l) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z m => s z (le m)
    obtain ⟨v, q⟩ := w691979 σ u s p.1
    exact ⟨a, u, v, ⟨u, p⟩, p.1, q⟩
  obtain ⟨D', ρ', π, s⟩ := s0 g
  have := adjoin.finiteDimensional ((S.C D').base 3 three_pos dvd_rfl).2.isIntegral
  have w209388 : (S.C D').ζ 3 ∈ k₁ ⊔ ℚ⟮(S.C D').ζ 3⟯ := le_sup_right (a := k₁) (mem_adjoin_simple_self _ _)
  obtain ⟨k₃, f₃, w514597, -, r₃⟩ := f1 (k₁ ⊔ ℚ⟮(S.C D').ζ 3⟯) (_ × _) (fun p => (S.C D').θ 3 (π τ) p.1 / (S.C D').θ 3 (π τ) p.2) {_}
    fun σ p => Finset.mem_singleton.2 (funext fun q => by
      obtain ⟨-, -, v, -, -, v1, v2, -⟩ := mk σ fun a m => p a (le_sup_left (a := k₁) m)
      obtain ⟨-, ⟨w, m, -⟩, -⟩ := w826825 P s (C := S.C D') hk w603763 sk (p _ w209388) v1 v2 (w354424 v1).choose_spec
      exact (map_div₀ σ _ _).trans (w234091.w566471.w772619 (((S.C D').ex 3 σ three_pos dvd_rfl (p _ w209388)).2 _ _ w m
        ((S.C D').wf _ _ _ _ m).2.2.1).2.2 q.1 q.2).symm)
  have i' : (S.C D').w231743 k₃ (π τ) := ⟨s.2.2.2.2.1.1 h.re.2.1, f₃, w514597 w209388, fun a b => r₃ (a, b)⟩
  obtain ⟨E, w864189, dp⟩ := deep l fin i
  obtain ⟨E', w767909, w793470⟩ := deep l fin i'
  obtain ⟨k₄, f₄, op⟩ := w241230 l1 w079641 base a1 w271599 c2 f1 (k := k₁) (τ := τ) ⟨f₁, fun σ p => let ⟨_, _, v, q⟩ := mk σ p; ⟨v, q.2.2.1⟩⟩
    (v424999 (p := l) (j := 2))
  have w733344 : ∀ {k k' : w870640}, k ≤ k' → w239167 k' ≤ w239167 k := fun e _ p a m => p a (e m)
  obtain ⟨t, -, st⟩ := (sp g).choose_spec (k₃ ⊔ k₄ ⊔ (E ⊔ E')) τ (v825352 h.re) ⟨inferInstance, fun σ p =>
    (op σ (w733344 (le_sup_right.trans le_sup_left) p)).imp fun _ => And.left⟩ (w824467 l1 h.re) (w614586 w924829 h ((w485162 D U y).2 d.2.1).2.1
      ((le_sup_right.trans d.2.2.1.le).trans (le_sup_right.trans m.ge)))
  have k := w395834 P l1 w079641 (U := U) (ρ := ρ) st (W := B.toSubmodule.restrictScalars P.O) fun σ p _ _ => by
    have p₃ := w733344 (le_sup_left.trans le_sup_left) p
    have p₁ := w733344 (le_sup_left.trans w514597) p₃
    obtain ⟨v, v1, v2, v3⟩ := op σ (w733344 (le_sup_right.trans le_sup_left) p)
    obtain ⟨b, hb⟩ := w354424 (l := l) v1
    obtain ⟨e, he⟩ := w342903 ((hb 2).trans ((w810138.w645496.w205267.1 v3).trans ((map_one _).trans (map_one _).symm)))
    obtain ⟨Λ, lb⟩ := (w553964 l _ P.j).1 (b.map Coe.ringHom) fun a a' => by
      rw [← map_one (Coe.ringHom (p := l)).mapMatrix, ← RingHom.mapMatrix_apply, ← map_sub, he]
      change ‖(l : ℤ_[l]) ^ 2 * e a a'‖ ≤ _
      rw [norm_mul, norm_pow, PadicInt.norm_p, inv_pow]
      exact mul_le_of_le_one_right (by positivity) (norm_le_one _)
    obtain ⟨w747348, -, w583709⟩ := (w553964 l _ P.j).2.1 _ _ lb
    obtain ⟨a, u, w, w845128, mu, w247127, w187560, w412269⟩ := mk σ p₁
    obtain ⟨x, x1, -, w838305⟩ := w177749 P w553964 w845128 (w733344 le p₁) (dp σ (w733344 (le_sup_left.trans le_sup_right) p) a w845128)
    obtain ⟨a', ma', w731930⟩ := w826825 P s (C := S.C D') hk w603763 sk (p₃ _ i'.2.2.1) v1 v2 hb
    obtain ⟨x', w223984, -, y2⟩ := w177749 P w553964 ma' p₃ (w793470 σ (w733344 (le_sup_right.trans le_sup_right) p) a' ma')
    refine ⟨b, ⟨v, v1, v2, hb⟩, w437417 (B := B) (s := {Λ}) P.j (fun _ e => e ▸ w888237 _ (w637266 s w085608 v1.src n1 w570428 w074350 w809400 ((w085426 D' _ k₃ l P i').1.1 y2)
      (w534697 P w223984 w583709 fun z _ => ⟨w101330.2 fun _ => trivial, w731930 z⟩)) _ w838305 (w534697 P x1 w583709 fun z q => ⟨v959090 P w753228 d.2.1 w845128 q,
        w458558 P w753228 d.2.1 c.factorial_ne_zero int w845128 mu (w138995 l1 w079641 ⟨v, v1, v2, hb⟩ w247127 w187560) w412269 z q⟩))
      (w747348 ▸ Algebra.self_mem_adjoin_singleton _ _)⟩
  refine (w023700 (W := B.toSubmodule.comap (w541791 ρ ℂ))).2 fun a p => ?_
  obtain ⟨A, e⟩ := int a p
  have q := w023700.1 le_rfl a p
  have := k _ (Submodule.smul_mem _ (c.factorial : ℂ) q) fun u v => by
    rw [map_smul, ← w016148, w572096, w356792]
    exact Set.mem_of_eq_of_mem (by simpa [w810138.v886128] using (congrArg (fun M => (M u v : ℂ)) e).symm) (intCast_mem P.O (A u v))
  rw [map_smul, smul_smul] at this
  exact (B.toSubmodule.smul_mem_iff (mul_ne_zero (Nat.cast_ne_zero.2 st.1.1.ne') (Nat.cast_ne_zero.2 c.factorial_ne_zero))).1 this

end w581521.w260135.w892023
