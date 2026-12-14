import P.M35993
import P.M86607
import P.M23623
import P.M91968
import P.M73960
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846
section
variable {n l : ℕ} {H : w692049.w555103 n l} {Λ : w476069.v574918 l} {μ : Fin l → ℤ} {R : Type} [CommRing R] {g g' : w427199 n R}
end
section
variable {p : ℕ} {e : Loc p} {Λ : w476069.v574918 e.l} {b h h' : w427199 e.s.N e.K}
end
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D C p}
omit [Fact p.Prime] in
theorem w221393 (good : w887725) (grp : w843167) (red : w450873) (w042884 : w030203) (w165869 : w507043) (w739387 : w649049) (w371900 : w700937) (w822040 : w591548) : w771690 :=
    fun D C g w996693 => by
  obtain ⟨cG, hG, good⟩ := good g.tow681938
  obtain ⟨c1, -, grp⟩ := grp D C g w996693
  obtain ⟨c2, -, red⟩ := red D C g w996693
  obtain ⟨w915672, -, w042884⟩ := w042884 D C g w996693
  obtain ⟨w905775, -, w165869⟩ := w165869 D C g w996693
  obtain ⟨w383179, -, w739387⟩ := w739387 D C g w996693
  obtain ⟨w550517, -, w371900⟩ := w371900 D C g w996693
  obtain ⟨w548892, -, w822040⟩ := w822040 D C g w996693
  obtain ⟨w450000, w532320⟩ : ∃ w450000, w450000 = c1 + c2 + w915672 + w905775 + w383179 + w550517 + w548892 + cG + 3 := ⟨_, rfl⟩
  have := w399838.Y.w588642.w309973 w532320.le
  have hk : 0 < cG * w450000 := Nat.mul_pos hG (by omega)
  have le : w450000 ≤ cG * (cG * w450000) := (Nat.le_mul_of_pos_left _ hG).trans (Nat.le_mul_of_pos_left _ hG)
  refine ⟨cG * (cG * w450000), Nat.mul_pos hG hk,
    fun p hp e eg hc c₀ Y w045498 Λ P b γ ϱ B ⟨_, ⟨h₀, hW, _, _, m0⟩, σb, w513058, w391106, _⟩ w698452 t1 t2 hB => ?_⟩
  have w396367 := w472612 (p := p) (c := cG) hk
  generalize cG * (cG * w450000) = c at *
  have gi := (grp p e eg (by omega)).1 _ (.inl (.inr rfl))
  obtain ⟨-, -, w080042⟩ := red p e eg (by omega)
  obtain ⟨n1, w570428⟩ := w042884 p e eg (by omega)
  replace w165869 := w165869 p e eg (by omega)
  have σ := e.hH.1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  obtain ⟨h₁, x1, sz, fx, ⟨f, w085608, f1, f2, w207706⟩, w055576, w942977⟩ := good p e.toLoc (congrArg w837581.tow681938 eg) (by omega) Λ b ϱ B w698452 t1 t2 hB
  have hb : b ∈ w476069.G e.H Λ ⊤ := by
    obtain ⟨-, k, a, k', a', d⟩ := w698452
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at d
    exact d ▸ mul_mem (mul_mem (w665324 le_rfl le_top a) (w476069.w202949 (w476069.w553200 _ trivial trivial))) (w665324 le_rfl le_top a')
  obtain ⟨Q, y⟩ := w045498.ex (c * (B + 1)) P h₀ b h₁ m0 (let ⟨a, k, c, k', c', d⟩ := x1
    ⟨w665324 le_top le_rfl a, k, w665324 le_top le_rfl c, k', w665324 le_top le_rfl c', d⟩) fun i j => by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul_right (B + 1) (show cG ≤ c by omega))
      rw [hr, pow_add, Matrix.mul_apply, Finset.mul_sum]
      exact sum_mem fun k _ => by
        rw [mul_comm (h₀⁻¹ i k), mul_mul_mul_comm]
        exact mul_mem (sz k j) (mul_mem (pow_mem (natCast_mem _ p) r) (w476069.w740360 (e.v224196 (by omega)) (w790433 σ hW).1 i k))
  obtain ⟨h'', w246276, s1⟩ := w045498.mk' _ _ _ _ _ _ m0 y
  obtain ⟨h, hΛ, s2, k, w535527, w568829⟩ := w274544 (w381248 hb σb x1 (c * (B + 1)))
  obtain ⟨Δ, rfl⟩ := w739387 p e eg (by omega) Λ Q h'' b h w246276 (s1.symm.trans s2) hΛ ⟨k, w535527, w568829⟩
  obtain ⟨w, hw, w942977⟩ := w942977 (c * (B + 1))
  obtain ⟨z, w652651, w007793, w001209⟩ := w942977 _ hΛ s2 ⟨k, w665324 le_top le_rfl w535527, w568829⟩
  have w586492 : (0 : ℝ) < cG := Nat.cast_pos.2 hG
  obtain ⟨Z, ev, g', w959505, w770535, on, fg⟩ := w371900 p e eg (by omega) Λ Q Δ z (p ^ (-1 / cG : ℝ)) w652651 (fun i =>
    le_of_pow_le_pow_left₀ hG.ne' (by positivity) (by
      rw [← Real.rpow_natCast (p ^ _), ← Real.rpow_mul p.cast_nonneg, div_mul_cancel₀ _ w586492.ne', Real.rpow_neg_one]; exact w007793 i))
    (by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le p1.le (by rw [le_div_iff₀ w586492]; linarith [(Nat.one_le_cast (α := ℝ)).2 hG]))
    (by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul p.cast_nonneg]
      refine Real.rpow_lt_rpow_of_exponent_lt p1 ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ w586492]
      linarith [(Nat.cast_lt (α := ℝ)).2 (show cG < p - 1 by omega)])
  have az := on.2.2.2.2.2
  have w251394 := w493476 σ t1.1
  have w924294 := w493476 σ on.2.2.2.2.1
  have w347106 := ((w493476 σ hΛ).map e.K.subtype.mapMatrix).mul (w713754 w652651)
  have w042989 : w801853 e.H e.μ (ϱ * w) (g' * Δ.k.map fun f => (ev f).1) :=
    ((w801853.v376620 (w251394.mul (w493476 σ hw.1)) w347106 (by rw [← Matrix.mul_assoc]; exact w001209)).trans (w801853.v376620 w924294 w347106 fg).symm).trans
      ⟨w924294, _, Δ.iso.1.1.map (e.w.V.subtype.comp ev).mapMatrix, Δ.iso.2.1.map (e.w.V.subtype.comp ev), rfl⟩
  have w459039 : ∀ η ∈ e.w611110, ∀ c x h, w588642 (Z.v475459 η) c x h → w801853 e.H e.μ h (ϱ * w) := fun η m c x h a =>
    let ⟨k, a, b, d⟩ := (w080042 _ _ _ _ az).2.2.2.2 η m c x h a
    w801853.trans ⟨isUnit_of_mul_isUnit_left (d ▸ w042989.u), k, w493476 σ a, b, d⟩ w042989.symm
  have w539961 : ∀ n : ℕ, γ ^ n ∈ e.w611110 ∧ γ ^ n ∈ w784683 D p 3 := fun n => by
    have : γ ^ n ∈ w784683 D p 3 := Nat.rec (pow_zero γ ▸ K.w932978) (fun n ih => pow_succ γ n ▸ K.w459576 ih w513058) n
    exact ⟨w892388 this, this⟩
  have it : ∀ n : ℕ, ∃ Q', w773707 (e.v.σ ^ n) Q Q' ∧ Y (c * (B + 1)) (P.v475459 (γ ^ n)) (h₁.map (e.σ ^ n : e.K ≃+* e.K)) Q' := fun n => by
    induction n with
    | zero =>
      obtain ⟨-, _, _, a, -⟩ := w246276
      exact ⟨Q, w801728 a, by rw [pow_zero, w560685]; exact y⟩
    | succ n ih =>
      obtain ⟨Q', a, a'⟩ := ih
      obtain ⟨_, _, _, _, -, a2, -⟩ := id a
      have w456038 := w165869 1
      rw [pow_one] at w456038
      obtain ⟨Q'', a3⟩ := (w456038 Q').1 _ _ _ a2
      refine ⟨Q'', ((w165869 n Q).2 _ a).2.2.2.1 _ a3, ?_⟩
      rw [pow_succ', pow_succ', ← w734951]
      exact w045498.w391106 _ _ _ _ _ _ a' (((w456038 P).2 _ w391106).2.1 _ (w539961 n).1) a3
  refine ⟨f * cG, h₁, Q, Z, Δ, ⟨y, x1⟩, ⟨w959505, ev, g', on.1, on.2.1, fun i => (on.2.2.1 i).trans (Real.rpow_le_rpow_of_exponent_le p1.le ?_),
    Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos neg_one_lt_zero (Nat.cast_pos.2 (by omega))), on.2.2.2.2⟩,
    ⟨_, _, _, az, w042989.u, L.w954675.mul ((w951185 σ ℂ).w667625 on.2.2.2.2.1).2 (w883293 Δ.iso.1.2 (e.w.V.subtype.comp ev))⟩, fun η j pp w210497 => ?_, Nat.mul_pos w085608 hG, ?_, (mul_dvd_mul f2 (dvd_mul_right _ _)).trans w396367, fun i => ?_⟩
  · rw [neg_div, neg_div]
    exact neg_le_neg (one_div_le_one_div_of_le w586492 (Nat.cast_le.2 (by omega)))
  · have h1 := w045498.uniq _ _ _ _ _ _ _ (w045498.hk _ _ _ _ η pp.1.1 y) (w045498.fr _ _ _ _ j pp.1.2.1 y) pp.1.2.2 (fx j w210497 (w271229 w251394 w210497 pp.2.2))
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ w770535).2.2.1 η pp.1.1)).1).2.1 _ (.inl h1))).2.1 _ (.inl ((n1 _ _ w770535).2.2.2.1 j))
    obtain ⟨c', x', h', a'⟩ := (w080042 _ _ _ _ az).1 η pp.1.1
    have h3 := (w570282 (μ := e.μ) σ hw w210497.2 (RingHom.id ℂ)).left w251394
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (w393052 w251394).1, Matrix.one_mul, Matrix.mul_assoc] at h3
    have h4 := ((w459039 η pp.1.1 _ _ _ a').trans h3).trans (w042989.left ((w493476 σ pp.1.2.1).map e.K.subtype.mapMatrix))
    exact (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a' (az.v099498 j) h4.1 h4.f
  · exact (Nat.mul_le_mul f1 (show cG ≤ p by omega)).trans (pow_succ p cG ▸ Nat.pow_le_pow_right hp.out.pos (by omega))
  · have w624511 := w207706.v480059 (cG * i)
    have w823203 := w582638 w251394 w055576 (f * i)
    rw [← pow_mul, mul_left_comm, ← mul_assoc f] at w823203
    rw [← mul_assoc] at w624511
    generalize f * cG * i = n at *
    obtain ⟨Q', a, a'⟩ := it n
    have h1 := w045498.uniq _ _ _ _ _ _ _ (w045498.hk _ _ _ _ _ (w539961 n).1 y) a' ((n1 _ _ (w570428 _ _ _ m0).1).2.2.1 _ (w539961 n).1) w624511
    obtain ⟨Z', w617143⟩ := (w165869 n Z).1 _ _ _ az
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ w770535).2.2.1 _ (w539961 n).1)).1).2.1 _ (.inl h1))).2.1 _
      (.inl ((((w165869 n Q).2 _ a).1 _ _ w617143).2.2 w770535))
    obtain ⟨c', x', h', a1⟩ := (w080042 _ _ _ _ az).1 _ (w539961 n).1
    obtain ⟨c₂, x₂, x₃, h₂, a2, a3, -, y', u, u', E, m, w573261, d₂, cd₂, α₂, k₂, e1, e2, -⟩ := w617143
    have h3 := (w570282 (μ := e.μ) σ hw w823203 (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).left w251394
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (w393052 w251394).1, Matrix.one_mul] at h3
    have h5 := ((w459039 1 gi.1 _ _ _ (by rw [w560685]; exact a2)).map (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).symm
    rw [Matrix.map_mul] at h5
    have h4 := ((w459039 _ (w539961 n).1 _ _ _ a1).trans h3).trans h5
    obtain ⟨d₁, cd₁, α₁, k₁, w694113, w033666, -⟩ := (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a1 a3 h4.1 h4.f
    have w042049 : 3 < p := by omega
    obtain ⟨u'', w198964, w831371⟩ := w822040 p e eg (by omega) n _ _ _ m
    obtain rfl : u' = u'' := w773678 hp.out w042049 fun M l => w206640.2 fun q =>
      (w206640.1 (w573261 M l.1 l.2.2) q).symm.trans (w206640.1 (w831371 M l.1 l.2.2) q)
    have w574061 : w342685 p (α₁⁻¹ * α₂) * (u' * Z.a) = Z.a * γ ^ n := by
      rw [w439922, Matrix.mul_assoc, ← show Z'.a = w342685 p α₂ * (u' * Z.a) from e2, w033666, ← Matrix.mul_assoc, K.w753809 k₁, Matrix.one_mul]
      rfl
    have w986091 := K.w459576 w198964 w959505
    obtain ⟨γ₀, w702372, w727708⟩ := K.w728312 (K.w138600 (K.w991288 k₁) k₂) (cd₁.mul_left cd₂) three_pos (K.w915672 w042049) (by
      rw [← Matrix.mul_one (w342685 p _), ← K.w282462 w042049 w986091.1, ← Matrix.mul_assoc, w574061]
      exact K.w459576 (K.w459576 w959505 (w539961 n).2) (K.w520097 w042049 w986091))
    have w586233 : Z.y = v089970 γ₀ y' := by
      rw [← K.w149260, ← w727708, w354353, ← show Z'.y = w933418.v159054 α₂ y' from e1, w694113, ← w354353, K.w840396 k₁, w221738]
      rfl
    refine ⟨fun N => γ₀.1 * u N, w342685 p (w430843 γ₀) * u', C.mul _ (RingEquiv.refl ℂ) _ _ _ _ (fun _ => γ₀.1) m
      ((C.one _ (C.wf _ _ _ _ m).2.1 _ _).2 ⟨γ₀, w702372, w586233, fun _ _ i j => by simp⟩), fun M a a' => w206640.2 fun q => ?_,
      by rw [← w727708, Matrix.mul_assoc, w574061]⟩
    rw [show w933418.w277309 (γ₀.1 * u M) = w430843 γ₀ * w933418.w277309 (u M) from w418333 _ _, w439922]
    exact (w238908 (norm_nonneg _)).w040872 (w206640.1 (w573261 M a a') q) (norm_nonneg _) (K.w719297 _) w573261.int
end w581521.w380013
