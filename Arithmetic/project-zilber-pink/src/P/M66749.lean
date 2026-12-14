import P.M89191
import P.M52667

set_option autoImplicit false
noncomputable section
namespace w399838.F
open w581521 w581521.v568754 Matrix MvPolynomial
open w810138.F (w357546)
open w299695 (w981314 w042895)
open w299695.w747705.K (w409063)

open w299695.w619051 w299695.w035694 w299695.w747705.K in
theorem w674483 (f : w409063) (lv : w581521.F.w249175) (w599009 : w581521.F.w997614) (w959335 : w288750) (w899098 : w950072) (ho : w444342) (w603763 : w812411) (fr : w846000) (w557745 : w559914) : w909238.w441581 := by
  intro D M κ _ θ 𝒯 M0 w654583 B ζ b C w276667 w217862 w996675 hX hb hm Γ l g V hV
  classical
  have w245098 := B.model
  have hno := (f.w602140 _ _ _ _ _ w245098).1
  have c := w511153 lv w899098 ho w603763 M0 hno (w959335 D M κ θ 𝒯 M0 w654583 B) l g
  have e : v556251 D.L D.y₀ Γ = w810138.F.v556251 D.X (w296653 D Γ) := funext fun W => propext (fr D Γ g W)
  have w459056 : w989219 D.L D.y₀ Γ = w810138.F.w989219 D.X (w296653 D Γ) := by unfold w989219; rw [e]; rfl
  have w228463 : w061664 D.L D.y₀ Γ = w810138.F.w061664 D.X (w296653 D Γ) (w733592 D.L D.y₀ Γ) := by
    unfold w061664 w316019 dim v043199; rw [w459056]; rfl
  rw [e] at hV
  rw [w228463]
  refine ⟨?_, fun δ d e K he hK hζ w469651 => ?_⟩
  · obtain ⟨δ, d, K, k, 𝒢, a, h⟩ := w299695.w836453 hno ((c.cl V).1 hV).1
    exact ⟨δ, 𝒢, fun P u => ⟨(a P u).1, fun _ => trivial⟩, h⟩
  have hK' : w299695.w747705.w280918 d K.toSubfield := by
    obtain ⟨r, t, K₀, a1, a2, a3, rfl⟩ := hK
    exact ⟨r, t, a1, fun i => K₀.algebraMap_mem ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, K₀, a2, a3, subset_rfl⟩
  obtain ⟨u, -, w780697, w991243, u4, w801816, w287050⟩ := v027228 (M := 1) hb (by omega) hm
  have w055743 : 0 < b := by omega
  have hnum := fun e (he : 0 < e) => w992543 (C := b * C (δ + 1) (2 * (8 * e * b)) * b) (c := C (δ + 1) (16 * b * e) + 1) w055743 he hK'.v585129
    one_pos (Nat.succ_pos _) (by
      rw [show 2 * (8 * e * b) = 16 * b * e by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul w780697 w780697) (Nat.le_succ _)) (by omega) u4 w801816
  have hO := fun e (he : 0 < e) => w557745 D M κ θ 𝒯 M0 w654583 B b C (δ + 1) (8 * e * b) w996675 (by positivity)
  obtain ⟨d₀, n₀, a1, -, a3, w560602, w531508⟩ := hnum e he
  obtain ⟨d₁, -, -, w583709, w462446, -⟩ := hnum 1 one_pos
  have w810971 := w064531 f w245098 w217862 one_pos hζ hK' w469651 w055743 hX (hO e he) a3 a1 w560602
  have hfin : {W | w810138.F.w061664 D.X (w357546 θ) (w979849 D M) V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) + 1)
    have := w810971 s fun W hW => h1 hW
    omega
  have hq := fun W' => w085200 (W' := W') c.cl f.w398042 hno c.act c.w590779 (w060384 := w979849 D M) (w203621 := w733592 D.L D.y₀ Γ) (by
      rintro _ ⟨U, a, b, rfl⟩ γ -
      obtain ⟨U', a', e⟩ := w459572 lv (g γ.2) a
      exact ⟨U', a', e ▸ b.image _, (w992061 (w225675 lv) (g γ.2) _).trans (congrArg _ e)⟩)
    (fun S => by simpa only [w415444] using w927567 l S) (f.w913482 _ _ _ _ _ _ _ _ _ w245098 w217862).1 hV
  have hsub : {W | w810138.F.w061664 D.X (w296653 D Γ) (w733592 D.L D.y₀ Γ) V W} ⊆ _ '' {W | w810138.F.w061664 D.X (w357546 θ) (w979849 D M) V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, _, w868403 he (w531508.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (w191868 w287050 (Nat.succ_pos _)) _))), ?_, fun W' hW' => ⟨?_, ?_⟩⟩
  · refine ((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans ?_
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (w810971 _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · obtain ⟨s, hs⟩ : ∃ s : Finset (Set (w295602 D.n ℝ)), ∀ W, W ∈ s ↔ w810138.F.w061664 D.X (w357546 θ) (w979849 D M) V W ∧
        w810138.F.dim D.X (w357546 θ) W = w810138.F.dim D.X (w296653 D Γ) W' :=
      ⟨hfin.toFinset.filter _, fun W => Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
    choose Q w087246 w105579 w358612 using fun j : Fin (w810138.F.dim D.X (w296653 D Γ) W' + 2) → κ => show ∃ Q, Q ≠ 0 ∧ w042895 K.toSubfield
        (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) * ((Fintype.card κ + 1) * (1 * d₀) + 1)) Q ∧ ∀ τ ∈ W', eval (θ τ ∘ j) Q = 0 by
      choose! P p1 p2 w042049 using fun W hW => (w970654 f w245098 w217862 one_pos hζ hK' w469651 w055743 hX (hO e he) a3 ((hs W).1 hW).1 ((hs W).1 hW).2).1 j
      choose! k w456038 w475049 using fun W hW => (p2 W hW).1
      refine ⟨∏ W ∈ s, P W, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, (Finset.sum_le_card_nsmul _ _ _ w456038).trans (Nat.mul_le_mul_right _
        (w810971 s fun W hW => ((hs W).1 hW).1)), IsHomogeneous.prod s P k w475049⟩,
        w299695.v286093.w788659 (K := K.toSubfield) s P fun W hW => (p2 W hW).2⟩, fun τ hτ => ?_⟩
      obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
      rw [map_prod]
      exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (w042049 W ((hs W).2 ⟨h1, h3⟩) τ h2)
    refine ⟨_, ?_, w253824 hW'.1.1, fun j => ⟨Q j, w087246 j, w105579 j, w358612 j⟩, fun Z w617143 w020316 => ?_⟩
    · obtain ⟨τ, hτ⟩ := hW'.1.2.1
      obtain ⟨W, h1, -, h3⟩ := (hq W' hW').2 τ hτ
      refine h3.ge.trans (w610785 f w245098 h1.1 fun j => ?_)
      obtain ⟨i, i', n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by rw [Fintype.card_fin]; omega)
      exact ⟨MvPolynomial.X i - MvPolynomial.X i', 1, sub_ne_zero.2 fun z => n (X_injective z),
        (isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ i'), fun τ _ => by simp [e]⟩
    rw [v005280, w459056]
    refine ⟨⟨hW'.1, w617143⟩, fun Y' ⟨w223984, y2⟩ le => by_contra fun z => ?_⟩
    have := w487861 c.cl f.w398042 hno c.act c.w590779 hW'.1 w223984 ⟨le, z⟩
    obtain ⟨Y, y, rfl⟩ := w338638 c.cl f.w398042 hno c.act c.w590779 w223984
    have d1 := w221617 c.cl f.w398042 hno c.act c.w590779 ((c.cl W').1 hW'.1.1).2.le
    have w582664 : Y ⊆ w810138.F.v609327 (fun γ : Γ => v089970 γ.1) ⊤ Y := fun τ h => ⟨1, trivial, τ, h, (v286093.v834731 τ).symm⟩
    have d2 := w152397 c.cl f.w398042 hno c.act c.w590779 y
    rw [w810138.F.dim, w221617 c.cl f.w398042 hno c.act c.w590779 ((c.cl _).1 w223984.1).2.le] at d2
    obtain ⟨ω', w209388⟩ := w020316 Y (w582664.trans y2) y
    exact ((congrArg sSup d1).trans_lt (this.trans_eq d2)).not_ge (w610785 (w := w810138.F.dim D.X (w296653 D Γ) W') f w245098 y fun j =>
      let ⟨P, p0, ⟨⟨k, _, h⟩, _⟩, p⟩ := w209388 j; ⟨P, k, p0, h, p⟩)
  · obtain ⟨W, h1, -, h3⟩ := (hq W' hW').1
    obtain ⟨p, -, h4, N, h5, w911673⟩ := (w970654 f w245098 w217862 one_pos hζ hK' w469651 w055743 hX (hO 1 one_pos) w462446 h1 rfl).2
    obtain ⟨-, PP, c, -, re, w222901⟩ := w996675
    refine ⟨_, w415444 Γ _ ▸ h3 _ h4, w873203 lv w599009 l re (fun P h => (w222901 P h).1) w911673 ?_⟩
    exact_mod_cast (w409990 w055743 hK'.v585129 (Nat.succ_pos _) w780697 (by omega) w583709 h5).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (w191868 w287050 (Nat.succ_pos _))) _)

end w399838.F
