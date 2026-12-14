import P.M83926
import P.M81188
import P.M02019
import P.M84293

set_option autoImplicit false
noncomputable section
namespace w399838.w651187.w404568
open w581521 Matrix w399838.K w399838.w693945 IntermediateField
open Z.w404568 (v749107 w153357 v527400 v780494 v560712)
open Module (finrank)
theorem w284959 : w796165 := fun κ κ' _ _ R G p q k η B n n' g h c s => w400815 (j := 1) (k := 2) ▸ v783589.v818239 κ κ' _ p q k η (w641148 B) (v381367 n) (v381367 n') s
  ((v783589.w180934 (κ → ℂ) (κ' → ℂ) R B (by simpa [v811181, v405338.ι] using n) (by simpa [v811181, v405338.ι] using n') _ g () p q h).2 c).1
theorem v597811 {R r r' : ℕ} (B : w524132 R) (h : r ≤ R) (h' : r' ≤ R) {G : (Fin r → ℂ) × (Fin r' → ℂ) → Prop} (g : w671894 R G) (j) :
    w671894 (A 1 R) fun u => G u ∧ u.2 j = 1 := by
  have : w219439 (w407511 B) r 0 := ⟨h⟩
  have : w219439 (w407511 B) r' 0 := ⟨h'⟩
  have := w673381.v376620 (s := w407511 B) g
  exact w078961 B
theorem w826329 : w299024 := by
  rintro D D' C C' α z R B r r' ⟨P, P0, d, -, e⟩ mem g y k η ⟨hy, w331580, -, -⟩ ⟨h0, s, s0, hs⟩
  have hζ := (C'.base 3 three_pos dvd_rfl).2
  have := adjoin.finiteDimensional hζ.isIntegral
  have : Countable (w427199 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (w473129 D.n) := Units.val_injective.countable
  have w833574 : finrank ℚ ℚ⟮C'.ζ 3⟯ ≤ R := (adjoin.finrank hζ.isIntegral).trans_le ((Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ _
    ((Polynomial.aeval_map_algebraMap ℚ _ P).trans e)) ((Polynomial.map_ne_zero_iff Int.cast_injective).2 P0)).trans (Polynomial.natDegree_map_le.trans d))
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C'.base 3 three_pos dvd_rfl).1.model.ne _ (mem y hy))
  obtain ⟨k', w747348, w462446, w583709, h1, t, t0, w810668⟩ := w284959 _ _ _ _ (s • C.θ 3 y) _ (ℚ⟮C'.ζ 3⟯ ⊔ k) η (w641148 B) (v381367 (by simpa)) (v381367 (by simpa)) (v597811 B r r' g j)
    ⟨⟨y, hy, s, _, s0, inv_ne_zero n, rfl⟩, inv_mul_cancel₀ n⟩ ((Set.countable_range fun γ i => C'.θ 3 (w343542 α *ᵥ v089970 γ y + z) i /
      C'.θ 3 (w343542 α *ᵥ v089970 γ y + z) j).mono fun q ⟨⟨x, hx, a, b, a0, w277002, u⟩, v⟩ => by
        obtain ⟨γ, -, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ hy _ hx).1 (v749107 ⟨s, s0, rfl⟩ ⟨a, a0, congrArg Prod.fst u⟩)
        exact ⟨γ, (v527400 ⟨b, w277002, congrArg Prod.snd u⟩ v).2⟩) ⟨inferInstance, h0, 1, one_ne_zero, Option.forall.2 ⟨⟨by simp, by simpa using isIntegral_one,
      by simpa⟩, fun i => (one_mul (s * C.θ 3 y i)).symm ▸ ⟨le_sup_right (b := k) (hs i).1, (hs i).2⟩⟩⟩
  rw [w400815] at w462446 w810668
  replace w810668 := fun i => (mul_assoc t (C'.θ 3 (w343542 α *ᵥ y + z) j)⁻¹ (C'.θ 3 (w343542 α *ᵥ y + z) i)).symm ▸ w810668 (some i)
  have s1 := mul_ne_zero t0 (inv_ne_zero n)
  have h2 := add_nonneg h0 zero_le_one
  refine ⟨k', le_sup_right.trans w747348, w462446.trans ((Nat.mul_le_mul_left _ (finrank_sup_le _ _)).trans ((mul_assoc _ _ _).ge.trans
    (Nat.mul_le_mul_right _ (up (v665522 B le_rfl (v381367 w833574)))))), ⟨mem y hy, w583709, w747348 (le_sup_left (b := k) (mem_adjoin_simple_self _ _)), fun i l => ?_⟩,
      mul_nonneg (Nat.cast_nonneg _) h2, _, s1, fun i => ⟨(w810668 i).1, (w810668 i).2.1, fun σ => ((w810668 i).2.2 σ).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (w743159 (by omega))) h2))⟩⟩
  rw [← mul_div_mul_left _ _ s1]
  exact div_mem (w810668 i).1 (w810668 l).1
theorem w727932 (w001567 : w660895) : w796564 := fun D C R B r g c => by
  have im := (C.base 3 three_pos dvd_rfl).1.model.image
  have := ((w001567 Unit _ (A 1 R) (fun u => ∃ v, w547025 D.X (C.θ 3) (C.θ 3) (v, u.2) ∧ u.2 c = 1) () (w641148 B) (P.v224196 (w641148 B) (k := 0)) (v381367 (by simpa)) (by
    generalize w547025 D.X (C.θ 3) (C.θ 3) = G at g
    have : w219439 (w407511 B) (C.r 3) 0 := ⟨r⟩
    have := (w673381.v376620 (s := w407511 B) g).comp
    exact w078961 B)).2 _ (Set.mem_insert _ _)).2 (·.elim)
  refine ⟨{f ∈ MvPolynomial.vanishingIdeal ℂ {u | ∃ v, w547025 D.X (C.θ 3) (C.θ 3) (v, u) ∧ u c = 1} | v071449 (A 9 (A 1 R)) f}, fun P h => w060607.w172116 h.2 (w400815.trans_le (w743159 (by omega))), fun u ⟨T, t, o⟩ => ⟨fun h => ?_, fun ⟨x, m, n, e⟩ P h => ?_⟩⟩
  · replace h := this.le.trans ((Ideal.span_le (I := RingHom.ker (MvPolynomial.eval u))).2 h)
    have e : u c = 1 := by simpa [sub_eq_zero] using h (show .X c - 1 ∈ _ from fun v ⟨_, _, e⟩ => by simpa [sub_eq_zero] using e)
    obtain ⟨x, m, q⟩ := im u (fun z => by simp [z] at e) ⟨T, t, o⟩ fun d P a b => h (show P ∈ _ from
      MvPolynomial.mem_vanishingIdeal_iff.2 fun v ⟨_, ⟨x, m, _, s, _, _, q⟩, _⟩ => by
        obtain rfl : v = s • C.θ 3 x := congrArg Prod.snd q
        rw [MvPolynomial.aeval_eq_eval, w240050.K.w615984 a, b x m, mul_zero])
    exact ⟨x, m, v527400 q e⟩
  · obtain ⟨s, s0, q⟩ := w153357 n
    exact h.1 u ⟨_, ⟨x, m, s, s, s0, s0, Prod.ext rfl (e.symm.trans q)⟩, e ▸ div_self n⟩
end w399838.w651187.w404568
