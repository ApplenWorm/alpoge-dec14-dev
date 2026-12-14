import P.M03222
import P.M37821
import P.M99357
import P.M57893

set_option autoImplicit false
noncomputable section
namespace w581521.w245920.G
open Matrix Complex Polynomial Finset w581521.L w581521.w851932
open w692049 (w793557 w277309 Eqv)
open w380013 (w871026 w036862)
open w933418 (v083616)
open Top (w559729)

def w862748 (S : w911996) : Prop := ∀ D, Top.w976102 D → ∀ 𝔱 x, w871026 D 𝔱 x → ∃ (k : w559729) (N : ℕ), FiniteDimensional ℚ k ∧ 0 < N ∧
  ∀ (p : ℕ) [Fact p.Prime] (u : w938593 p), ¬ p ∣ N → One u.v k → ∀ σ ∈ u.G ∅, ∀ (z : ℤ_[p]ˣ) (a : w427199 D.n ℤ_[p]), w855840 σ z →
    w704268 (S.C D) σ x x a → (v729306 a).map u.j = 1 + ((u.j z.1.1)⁻¹ - 1) • D.v132842 x + (u.j z.1.1 - 1) • D.pm x

variable {n : ℕ} {δ : w427199 n ℚ} {b : ℂ} {z : w295602 n ℂ}
theorem w256158 (P : ℚ[X]) : v083616 (aeval δ P) = aeval (v083616 δ) (P.map (algebraMap ℚ ℂ)) :=
  ((aeval_map_algebraMap ℂ _ _).trans (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ P)).symm
theorem ev (h : v083616 δ *ᵥ z = b • z) (P : ℚ[X]) : v083616 (aeval δ P) *ᵥ z = aeval b P • z := by rw [w256158, w344270 h, eval_map_algebraMap]
theorem w260936 : v083616 (0 : w427199 n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem w451539 : b ∈ w022064 δ ↔ ∃ z ≠ 0, v083616 δ *ᵥ z = b • z := ⟨fun h => by
  obtain ⟨z, z0, e⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly (v083616 δ) b).symm.trans
    ((congrArg (Polynomial.eval b) (charpoly_map δ (algebraMap ℚ ℂ))).trans ((eval_map_algebraMap _ b).trans
      (aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly_dvd_charpoly δ) (mem_rootSet.1 h).2))))
  exact ⟨z, z0, by rw [sub_mulVec, sub_eq_zero] at e; rw [← e]; exact _root_.funext fun i => by simp [mulVec_diagonal]⟩,
  fun ⟨z, z0, e⟩ => mem_rootSet.2 ⟨minpoly.ne_zero_of_finite ℚ δ, (smul_eq_zero.1 ((ev e _).symm.trans (by
    rw [minpoly.aeval, w260936, zero_mulVec]))).resolve_right z0⟩⟩
theorem w741491 {p : ℕ} {v : w793557 p} {A : w427199 n ℂ} {r s : ℝ} (h : ∀ i j, v.ν (A i j) ≤ r) (k : ∀ i, v.ν (z i) ≤ s) (i : Fin n) :
    v.ν ((A *ᵥ z) i) ≤ r * s :=
  have w575353 := (v.ν.nonneg _).trans (h i i)
  sum_induction (s := univ) _ (fun x => v.ν x ≤ r * s) (fun _ _ a b => (v.w173738 _ _).trans (max_le a b))
    (v.ν.map_zero.trans_le (mul_nonneg w575353 ((v.ν.nonneg _).trans (k i)))) fun c _ =>
      (map_mul _ _ _).trans_le (mul_le_mul (h i c) (k c) (v.ν.nonneg _) w575353)

theorem w040152 (w748634 : w234091.w276988) (sep : w973852) (w109143 : w851079) (fin : w383877) (good : w101002) (S : w911996) (ord : w453838 S) : w862748 S :=
    fun D w996693 𝔱 x mt => by
  obtain ⟨k₁, _, ord⟩ := ord D w996693
  obtain ⟨δ, sp, w455305, P, hP⟩ := sep D 𝔱 x mt
  obtain ⟨N, w314287, ord⟩ := ord 𝔱 x δ mt sp
  have le : D.v804134 x ≤ 𝔱 := sInf_le mt.1.2
  obtain ⟨k₀, h₀, -⟩ := (good D (S.C D)).2 x ⟨mt.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact (mt.2 b).1 (le hb) a (le ha))⟩
  have := h₀.2.1
  have := (w937951 δ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := w022064 δ) fun b h => IsAlgebraic.isIntegral ⟨_, mem_rootSet.1 h⟩
  obtain ⟨k, _, w660186, l⟩ : ∃ k : w559729, FiniteDimensional ℚ k ∧ (S.C D).w231743 k x ∧ k₁ ⊔ IntermediateField.adjoin ℚ (w022064 δ) ≤ k :=
    ⟨k₀ ⊔ _, inferInstance, ⟨h₀.1, inferInstance, le_sup_left (a := k₀) h₀.2.2.1, fun i j => le_sup_left (a := k₀) (h₀.2.2.2 i j)⟩,
      le_sup_right⟩
  choose! u mk using (w748634 D _ k x w660186).2.1
  have nm : ∀ ψ, w036862 D 𝔱 ψ → ∀ b ∈ w022064 ψ, ‖b‖ = 1 := fun ψ h => (w109143 D x mt.1.1 ψ h.1.1 h.2.1 (w934931 (W := LinearMap.eqLocus
    (w343542 ψ).mulVecLin LinearMap.id).2 (fun a m => (w506176 ψ a).trans (congrArg w729349 (h.2.2 a m))) mt.1.2.2)).2.2.1
  have eA : ∀ {z b}, v083616 δ *ᵥ z = b • z → D.w046811 x *ᵥ z = P.eval b • z := fun h => hP ▸ w344270 h P
  have : ∀ b, ∃ w : ℤ, (w = 0 ∨ w = 1 ∨ w = -1) ∧ (b ∈ w022064 δ → P.eval b = -I * w) := fun b => by
    by_cases m : b ∈ w022064 δ; swap
    · exact ⟨0, .inl rfl, fun x => (m x).elim⟩
    obtain ⟨z, z0, e⟩ := w451539.1 m
    have c := congrArg (· *ᵥ z) (show D.w046811 x ^ 3 = -D.w046811 x from w178239 (v286093.w409743 mt.1.1))
    simp only [pow_three, ← mulVec_mulVec, eA e, mulVec_smul, neg_mulVec, smul_smul, ← neg_smul] at c
    replace c := smul_left_injective ℂ z0 c
    rcases mul_eq_zero.1 (show P.eval b * ((P.eval b + I) * (P.eval b - I)) = 0 by
      linear_combination c - P.eval b * I_mul_I) with h | h
    · exact ⟨0, .inl rfl, fun _ => by simp [h]⟩
    rcases mul_eq_zero.1 h with h | h
    · exact ⟨1, .inr (.inl rfl), fun _ => by simp [eq_neg_of_add_eq_zero_left h]⟩
    · exact ⟨-1, .inr (.inr rfl), fun _ => by simp [sub_eq_zero.1 h]⟩
  choose wt w850106 hw using this
  have cg := fun M m => (fin D _ k x w660186 M m).1
  have mu : ∀ M, 0 < M → ∀ σ σ', v050344 k σ → v050344 k σ' → w217210 M (u (σ * σ') M) (u σ M * u σ' M) := fun M m σ σ' h h' =>
    cg M m _ _ _ (mk _ ((v817048 k).mul_mem h h')) ((S.C D).mul _ _ _ _ _ _ _ (mk _ h') (mk _ h))
  obtain ⟨N', w966260, H⟩ := w821665 (δ := δ) (wt := wt) (k := k) (u := u) w314287 (fun b m => ⟨l (le_sup_right (a := k₁)
      (IntermediateField.subset_adjoin _ _ m)), nm δ sp.1 b m, by
      obtain ⟨z, z0, e⟩ := w451539.1 m
      have st : ∀ (A : w427199 D.n ℝ) (c : ℂ), A.map ofReal *ᵥ z = c • z → A.map ofReal *ᵥ star z = star c • star z := fun A c h => by
        rw [← star_smul, ← h]; exact _root_.funext fun i => by simp [mulVec, dotProduct]
      have e1 := (eA (st (w343542 δ) b e)).symm.trans ((congrArg (· *ᵥ star z) (w108612 x)).trans (st _ _ ((congrArg (· *ᵥ z) (w108612 x)).symm.trans (eA e))))
      replace e1 := smul_left_injective ℂ (star_ne_zero.2 z0) e1
      rw [show star b = b⁻¹ from (Complex.inv_eq_conj (nm δ sp.1 b m)).symm, hw b m, hw _ (w261230 (P := 0) m (nm δ sp.1 b m)).1] at e1
      exact Int.cast_injective (α := ℂ) (mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) (e1.trans (by simp)))⟩)
    (fun σ h => ((S.C D).wf _ _ _ _ (mk σ h)).2.2.1) (fun M m => ⟨mu M m, (fin D _ k x w660186 M m).2.imp fun E h =>
      ⟨h.1, fun σ a b => h.2 σ _ b (mk σ a)⟩⟩) fun q w nd o => by
      obtain ⟨ψ, i, e, s⟩ := ord q w _ nd (o.mono l) (mk _ o.v062926)
      obtain ⟨Q, rfl⟩ := w455305 ψ i
      refine ⟨Q, fun b m => ?_, e⟩
      obtain ⟨z, z0, h⟩ := w451539.1 m
      exact ⟨nm _ i _ (w451539.2 ⟨z, z0, ev h Q⟩), s z _ _ z0 (by
        rw [w758509, smul_mulVec, show ad D.L ℂ (v337716 x) *ᵥ z = _ from eA h, hw b m, smul_smul, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]) (ev h Q)⟩
  refine ⟨k, N', ‹_›, w966260, fun p _ U nd o σ g ζ a ch ⟨w, w383109, ha⟩ => ?_⟩
  obtain ⟨l, H⟩ := H p U.v nd o
  have w324714 : v050344 k σ := fun c m => A.w223935 U.v g.1 (o.2 c m)
  refine w056256 sp.2.2.1.map ((w256158 _).symm.trans (by rw [minpoly.aeval, w260936])) fun b z h _ => ?_
  rcases eq_or_ne z 0 with rfl | z0
  · rw [mulVec_zero, mulVec_zero]
  have m := w451539.2 ⟨z, z0, h⟩
  refine Eq.trans (b := U.j ζ.1.1 ^ wt b • z) ?_ (by
    have e := eA h
    simp only [w063846.v132842, w063846.pm, add_mulVec, sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, e, mulVec_smul,
      hw b m, smul_smul]
    rcases w850106 b with t | t | t <;> simp only [t, zpow_zero, zpow_one, _root_.zpow_neg, Int.cast_zero, Int.cast_one, Int.cast_neg,
      mul_neg, neg_mul, mul_one, mul_zero, neg_neg, I_mul_I] <;> module)
  obtain ⟨c, i, c1, w617143⟩ := v418731 U.v z0
  refine smul_right_injective _ (left_ne_zero_of_mul_eq_one c1) ?_
  replace h : v083616 δ *ᵥ (c • z) = b • c • z := by rw [mulVec_smul, h, smul_comm]
  simp only [← mulVec_smul, smul_comm c]
  generalize c • z = z at h w617143
  refine _root_.funext fun i => sub_eq_zero.1 (U.v.ν.eq_zero.1 ((U.v.ν.nonneg _).eq_of_not_lt' fun t => ?_))
  obtain ⟨J, w513829⟩ := exists_pow_lt_of_lt_one t (v176317 U.v)
  refine w513829.not_ge (le_trans ?_ (pow_le_pow_of_le_one (U.v.ν.nonneg _) (v176317 U.v).le J.le_succ))
  have M0 := pow_pos U.v.hp.1.pos (J + 1)
  have r1 : U.v.ν p ^ (J + 1) < 1 := pow_lt_one₀ (U.v.ν.nonneg _) (v176317 _) J.succ_ne_zero
  let κ := U.j.comp PadicInt.Coe.ringHom
  have w269440 : ∀ {y : ℤ_[p]}, (p : ℤ_[p]) ^ (J + 1) ∣ y → U.v.ν (κ y) ≤ U.v.ν p ^ (J + 1) := by
    rintro _ ⟨y, rfl⟩
    rw [map_mul, map_pow, map_natCast, map_mul, map_pow]
    exact mul_le_of_le_one_right (by positivity) ((U.hj _).2.trans_le y.2)
  have w833574 : ∀ {A B : w427199 D.n ℤ}, w217210 (p ^ (J + 1)) A B → ∀ i j, U.v.ν ((A.map Int.cast - B.map Int.cast : w427199 D.n ℂ) i j) ≤ U.v.ν p ^ (J + 1) :=
    fun {A B} h i j => by simpa using w269440 (y := ((A - B) i j : ℤ)) (by simpa using map_dvd (Int.castRingHom ℤ_[p]) (h i j))
  have ap : ∀ y : ℤ_[p]ˣ, U.v.ν (κ y ^ wt b) = 1 ∧ U.v.ν ((y.1.appr (J + 1) : ℂ) ^ wt b / κ y ^ wt b - 1) ≤ U.v.ν p ^ (J + 1) := fun y => by
    have w223984 : U.v.ν (κ y) = 1 := (U.hj _).2.trans (PadicInt.norm_units y)
    refine ⟨by rw [map_zpow₀, w223984, _root_.one_zpow], div_zpow _ (κ y) _ ▸ w386347 r1 ?_ _⟩
    rw [div_sub_one (U.v.ν.ne_zero_iff.1 (w223984.trans_ne one_ne_zero)), map_div₀, w223984, div_one, U.v.ν.map_sub, ← map_natCast κ, ← map_sub]
    exact w269440 (Ideal.mem_span_singleton.1 (PadicInt.appr_spec _ _))
  obtain ⟨l1, H1⟩ := H U.v.σ J _ o.v062926 ⟨one_pos, fun y _ h => (pow_one p).symm ▸ (U.v.fr y).2 h⟩ (A.w603272 _ _) b m
  obtain ⟨-, H2⟩ := H (σ * U.v.σ) J (ζ.1.appr (J + 1) * (A.w344779 p U.v.σ).1.appr (J + 1)) ((v817048 k).mul_mem w324714 o.v062926)
    ⟨one_pos, fun y _ h => by
      obtain ⟨c, m, e⟩ := U.w420516.2 _ ((U.v.fr y).1.trans_le h)
      have := Top.w959494.w042047 U.v.w173738 (Top.w959494.w175868 U.v.w173738 ((g.1 _).trans_lt e) e) ((U.v.fr y).2 h)
      rwa [map_sub σ, g.2.1 c m, sub_sub_sub_cancel_right, sub_add_sub_cancel, ← congrArg (y ^ ·) (pow_one p)] at this⟩
    (fun y h => (congrArg σ (A.w603272 _ _ y h)).trans (by rw [map_pow, ch _ y h, pow_mul])) b m
  obtain ⟨a1, a2⟩ := ap (A.w344779 p U.v.σ)
  obtain ⟨w747348, w583709⟩ := ap ζ
  replace a2 := Top.w959494.v547905 U.v.w173738 (a2.trans_lt r1)
  rw [add_sub_cancel, map_div₀, a1, div_one] at a2
  rw [div_sub_one (U.v.ν.ne_zero_iff.1 (w747348.trans_ne one_ne_zero)), map_div₀, w747348, div_one] at w583709
  have un : ∀ y, U.v.ν (l b * ((A.w344779 p U.v.σ).1.appr (J + 1) : ℂ) ^ wt b * y) = U.v.ν y := fun y => by
    rw [map_mul, map_mul, l1, a2, one_mul, one_mul]
  have ad : ∀ {y y'}, U.v.ν y ≤ U.v.ν p ^ (J + 1) → U.v.ν y' ≤ U.v.ν p ^ (J + 1) → U.v.ν (y + y') ≤ U.v.ν p ^ (J + 1) :=
    fun a b => (U.v.w173738 _ _).trans (max_le a b)
  have s1 := (un _).trans_le ((w741491 (A := (v729306 a).map U.j - (w _).map Int.cast) (fun i j => (congrArg U.v.ν ((map_sub κ _ _).trans
    (congrArg (_ - ·) (map_intCast κ _)))).symm.trans_le (w269440 (ha _ i j))) w617143 i).trans_eq (mul_one _))
  have s2 := (un _).trans_le ((w741491 (w833574 (cg _ M0 _ _ _ w383109 (mk σ w324714))) w617143 i).trans_eq (mul_one _))
  have w624511 := (w741491 (A := (u σ (p ^ (J + 1))).map Int.cast) (fun _ _ => Top.w959494.w033074 U.v.w173738 _) (H1 z h w617143) i).trans_eq (one_mul _)
  have w886459 := (w741491 (w833574 (mu _ M0 _ _ w324714 o.v062926)) w617143 i).trans_eq (mul_one _)
  have w407511 := (un _).trans_le (((map_mul _ _ (z i)).trans_le (mul_le_of_le_one_right (U.v.ν.nonneg _) (w617143 i))).trans w583709)
  refine (un _).symm.trans_le ((congrArg U.v.ν ?_).trans_le (ad (ad (Top.w959494.v568535 U.v.w173738 (Top.w959494.v568535 U.v.w173738 (ad s1 s2) w624511) w886459)
    (H2 z h w617143 i)) w407511))
  rw [show (u σ _ * u U.v.σ _).map (Int.cast : ℤ → ℂ) = _ * _ from Matrix.map_mul (f := Int.castRingHom ℂ)]
  simp only [sub_mulVec, mulVec_sub, mulVec_smul, ← mulVec_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, mul_zpow,
    Int.coe_castRingHom]
  change _ * (_ - κ ζ ^ wt b * _) = _
  ring

end w581521.w245920.G
