import P.M03694
import P.M89826

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w243304.w175992
open Matrix w581521.L w581521.w397618 w581521.w397618.w534253
open w581521.w243304.Q (w773418 w555095 w336578 w722621 w246875 w657491 w221738)
open w581521.LT.A (B w532108 v930430 w977481 w099627)
open w581521.w933418.w959494 (w121806)
open w581521.w234091 (w892880 w277309 w680328 w143237 w106430 w776185 w964141 w825642 w125699 w917721 w983224)
open w581521.w234091.v747052 (w418333)
open w581521.w933418 (v921748 w940399 Eqv w932892 v261831 w014786 w524132 v083616 w015331 w605271 w581013)
open w581521.Top.w782741 (w947256 w544209 w287734 w891840 w352397)

variable {N M p : ℕ} {D D' : w063846} {C : D.v410370} {T : w534253} {o : w057085 T D} {m : T.w558391} {V : ValuationSubring ℂ} {x : T.X}
theorem w442419 {ζ : ℂ} (h : IsAlgebraic ℚ ζ) :
    w119390 fun _ v => ζ ∈ v.V ∧ ∀ σ : ℂ ≃+* ℂ, v.V.valuation (σ ζ - ζ) < 1 → σ ζ = ζ := by
  obtain ⟨f, w085608, e⟩ := id h
  refine w675419 (w288929 h) (w423463 (w376479 fun a : f.rootSet ℂ => w288929 ((IsAlgebraic.sub ⟨f, Polynomial.mem_rootSet.1 a.2⟩ h).inv))
    fun p v _ k σ l => ((v974137.T.v599491 v.V).1 l).elim sub_eq_zero.1 fun n => (n (k ⟨σ ζ, Polynomial.mem_rootSet.2 ⟨w085608, ?_⟩⟩)).elim)
  exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom ζ f).trans (by rw [e, map_zero])
theorem w719260 (w845117 : w930257) (C : D.v410370) : ∃ (T : w534253) (o : w057085 T D) (m : T.w558391), Is o 1 C 3 m :=
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  let ⟨T, o, h⟩ := w845117 D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => 3) one_pos fun _ =>
    ⟨Q.w169814 h h (one_mul _) (one_mul _), three_pos, dvd_rfl⟩
  ⟨T, o, h 0⟩
theorem w873009 {k : w559729} (r : m.v542217 k x) (f : T.R) : IsAlgebraic k (T.ev x f) :=
  IsIntegral.isAlgebraic (v974137.T.w566315 fun O h => m.w082776 (T.ev x : T.R →+* ℂ) O
    (m.w349825 (S := O.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c _ => ((T.ev x).commutes c).symm.subst (motive := (· ∈ O))
      (v974137.T.w090660 ((mem_algebraicClosure_iff.1 c.2).tower_top k).isIntegral O h)) fun i => h ⟨_, r i⟩) (m.w159352 f))
theorem w741062 (h : m.w300491 V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := by
  classical
  obtain ⟨c, k, u⟩ := h.2
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.w872670.1.ne (by simpa using m.w872670.2 _ k))
  have le := fun i => (V.valuation_le_one_iff _).2 (h.1 i)
  simp only [w558391.v454453, Finsupp.prod, map_prod, map_pow] at u
  rw [← Finset.mul_prod_erase _ _ r] at u
  exact ⟨i, (pow_eq_one_iff.1 (eq_one_of_one_le_mul_left (pow_le_one' (le i) _)
    (Finset.prod_le_one' fun j _ => pow_le_one' (le j) _) u.ge)).resolve_right (Finsupp.mem_support_iff.1 r)⟩
theorem w782745 (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
section
variable (is : Is o 1 C 3 m) (h : m.w300491 V x)
include is h
theorem w640040 : ∃ x', m.w300491 V x' ∧ o.pr x' = o.pr x ∧ ∀ S : Subfield ℂ,
    (∀ i j, C.θ 3 (o.pr x) i / C.θ 3 (o.pr x) j ∈ S) → ∀ i, T.ev x' (m.z i) ∈ S := by
  obtain ⟨i, u⟩ := w741062 h
  have n : T.ev x (m.z i) ≠ 0 := fun z => by simp [z] at u
  have u' : V.valuation ((Units.mk0 _ n)⁻¹ : ℂˣ).1 = 1 := by simp [u]
  refine ⟨(Units.mk0 _ n)⁻¹ • x, ⟨fun l => (m.w617143 l _ x).symm.subst (motive := (· ∈ V))
    (mul_mem (pow_mem ((V.valuation_le_one_iff _).1 u'.le) 1) (h.1 l)), h.2.imp fun c k => ⟨k.1, (congrArg _ (m.w037928 c _ x)).trans
      (by rw [map_mul, map_pow, u', one_pow, one_mul, k.2])⟩⟩, w782745 _ _, fun S r l => ?_⟩
  obtain ⟨_, ε, w644741, -⟩ := is.w644741
  obtain ⟨s, w644741⟩ := w644741 x
  rw [show T.ev _ (m.z l) = T.ev x (m.z l) / T.ev x (m.z i) from (m.w617143 l _ x).trans (by simp [div_eq_inv_mul]), w644741, w644741,
    mul_div_mul_left _ _ fun z => by simp [w644741, z] at u, ← Finset.prod_div_distrib, w221738]
  exact prod_mem fun _ _ => r _ _
theorem w445484 (S : Subfield ℂ) (r : ∀ i, T.ev x (m.z i) ∈ S) (i j) : C.θ 3 (o.pr x) i / C.θ 3 (o.pr x) j ∈ S := by
  obtain ⟨l, u⟩ := w741062 h
  obtain ⟨_, ε, w644741, -⟩ := is.w644741
  obtain ⟨s, w644741⟩ := w644741 x
  by_cases z : C.θ 3 (o.pr x) j = 0
  · simp [z]
  have := div_mem (r (ε.symm (Fin.cons i fun _ => j))) (r (ε.symm fun _ => j))
  rw [w644741, w644741, mul_div_mul_left _ _ fun z => by simp [w644741, z] at u, w221738] at this
  simpa [Fin.prod_univ_succ, pow_succ', mul_div_mul_right _ _ (pow_ne_zero _ z)] using this
end

theorem triv (w924829 : F.w311857) (w130284 : w234091.w825489) (pc : w234091.w516496) (sp : w234091.w792789) {α z} (l : Top.w925012 D D' α z) : ∃ d, 0 < d ∧
    ∀ (C : D.v410370) (C' : D'.v410370) σ y u u' M, C.w180751 σ y y u → C'.w180751 σ (w343542 α *ᵥ y + z) (w343542 α *ᵥ y + z) u' → 0 < M →
      w217210 (M * d) (u' (M * d)) 1 → w217210 M (u M) 1 := by
  obtain ⟨⟨U, w912599, ce, w109547⟩, -⟩ := sp D
  obtain ⟨g, hg⟩ := (α.mulVecLin ∘ₗ U.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x e =>
    Subtype.ext (Submodule.disjoint_def.1 w912599.disjoint _ x.2 ((ce _).2 (l.ker _ e))))
  obtain ⟨d, B, -, d0, hB, -⟩ := w106430 (LinearMap.toMatrix' (U.subtype ∘ₗ g)) 0
  have q : ∀ a A, w684624 a ∈ U → w684624 A = α *ᵥ w684624 a → B *ᵥ A = (d : ℤ) • a := fun a A u e => w143237 (by
    rw [w680328, hB, smul_mulVec, e, w896538, LinearMap.toMatrix'_mulVec]
    exact congrArg _ (congrArg Subtype.val (LinearMap.congr_fun hg ⟨_, u⟩)))
  choose x x1 w w247127 e using fun i => Submodule.mem_sup.1 (w912599.sup_eq_top.ge (Submodule.mem_top (x := w684624 (Pi.single i 1))))
  choose n a A n0 a1 a2 using fun i => w234091.w404253 (x i) (α *ᵥ x i)
  have n1 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => n0 i
  refine ⟨d * ∏ i, n i, mul_pos d0 n1, fun C C' σ y u u' M m m' M0 c => ?_⟩
  have w314287 := mul_pos M0 (mul_pos d0 n1)
  refine w917721 (w555095 m M _ w314287 (Dvd.intro _ rfl)) fun i j => ?_
  have w714672 : w684624 (a j) ∈ U := a1 j ▸ U.smul_mem _ (x1 j)
  have w435247 : w684624 (A j) = α *ᵥ w684624 (a j) := by rw [a1, a2, mulVec_smul]
  obtain ⟨b, A', w747348, w583709, w462446, w810668⟩ := v473848 w924829 w130284 (pc D D' C C') (w535553 l (w109547 y (C.wf _ _ _ _ m).1).1) m m' w314287 w714672 w435247
  have w456038 := (((C.wf _ _ _ _ m).2.2.2.2 _ w314287 ((n j : ℤ) • Pi.single j 1 - a j)).2 ((ce _).1 (by
    rw [show w684624 (_ - a j) = w684624 _ - w684624 (a j) from funext fun _ => Int.cast_sub _ _, w896538, a1, ← e, Int.cast_natCast, ← smul_sub,
      add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (w247127 j))) i)
  have w475049 : ((M * (d * ∏ i, n i) : ℕ) : ℤ) ∣ (B *ᵥ (A j - A')) i := w837436 B (fun s => by
    simpa using dvd_sub (w810668 s) (w983224 c (A j) s)) i
  rw [mulVec_sub, q _ _ w714672 w435247, q _ _ w747348 w583709] at w475049
  have w303567 := (Int.natCast_dvd_natCast.2 (mul_dvd_mul_left M (mul_dvd_mul_left d (Finset.dvd_prod_of_mem n (Finset.mem_univ j))))).trans
    (dvd_sub ((dvd_add w456038 (w462446 i)).mul_left d) w475049)
  refine Int.dvd_of_mul_dvd_mul_right (a := (d * n j : ℕ)) (Nat.cast_ne_zero.2 (mul_pos d0 (n0 j)).ne') ?_
  convert w303567 using 1
  · push_cast; ring
  · simp only [mulVec_sub, mulVec_smul, mulVec_single_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply, col_apply,
      one_apply, Pi.single_apply]
    push_cast; ring

theorem w178477 : w217439 := by
  classical
  rintro ⟨-, -, -, -, -, -, -, -, -, -, pc, -, -, sp, -⟩ w924829 w130284 w845117 w282052 w883369 w785716 w160708 w774495 lm un S al D D' α z c 𝔱 l b
  obtain ⟨d, d0, w514042⟩ := triv w924829 w130284 pc sp l
  obtain ⟨T, o, m, is⟩ := w719260 w845117 (S.C D')
  obtain ⟨T₁, o₁, m₁, w692829⟩ := w719260 w845117 (S.C D)
  obtain ⟨T', m', e, L, can, pl, -⟩ := lm D' _ 3 T o m three_pos dvd_rfl is D _ 3 T₁ o₁ m₁ three_pos dvd_rfl w692829 α z l
  have z0 := ((S.C D).base 3 three_pos dvd_rfl).2
  have w617143 := ((S.C D').base 3 three_pos dvd_rfl).2
  obtain ⟨N₀, w314287, h⟩ := w423463 (R' := fun p v => ∀ M ∈ w015331 D'.n p, w581013 v (S.C D) M 0) (w675419 (w675419 (w675419 (w442419 z0) (w442419 w617143))
    (w675419 (w774495 D' _ 3 T o m three_pos dvd_rfl is).2 (w774495 D _ 3 T₁ o₁ m₁ three_pos dvd_rfl w692829).2)) (w675419 (w675419
      (w675419 (w736680 (w282052 T' m' can)) (w736680 (w883369 T T' m m' L).1)) (w736680 (w785716 T' m' (Finset.univ.image₂ (fun a i => L.lam a (m.z i)) .univ))))
        (w675419 (un S al D' c 𝔱 b).1 (w736680 (w336578 D'.n d0)))))
    fun p v hp ⟨⟨⟨w085608, f1⟩, g, g₁⟩, ⟨⟨G', sl⟩, w785716⟩, un, ad⟩ M w243174 k σ y u w022064 w711549 w583643 mk => by
      refine ⟨?_, fun x r _ i => ⟨_, (w382937 v.V).w215611 (fun i j => ?_) r i, ((congrArg (· * _) (pow_zero _)).trans (one_mul _)).symm⟩⟩
      swap
      · rw [w642257, w634649, w501138]; exact sub_mem (intCast_mem _ _) (w838845 _ i j)
      obtain ⟨x, rfl⟩ := o₁.im.1.ge ((S.C D).wf _ _ _ _ mk).1
      obtain ⟨t, pt⟩ := (g₁.2.1 x).1 w583643
      obtain ⟨x', w189535, q, r⟩ := w640040 w692829 pt
      rw [w782745] at q r
      obtain ⟨w, rfl⟩ := e.x.surjective x'
      have ev : ∀ i, T'.ev w (m'.z i) = T₁.ev (e.x w) (m₁.z (e.κ i)) := fun i => by rw [e.w457948.1, (e.act w).2.2]
      have w857491 := ((w160708 T₁ T' m₁ m' e v.V p g₁.1 G').1 w).2 w189535
      have rk : m'.v542217 k w := fun i => ev i ▸ r k.toSubfield w022064 _
      have fx := w785716 w k σ w857491 rk w711549 fun i => ev i ▸ r (RingHom.eqLocusField σ.toRingHom (RingHom.id ℂ)) (w246875 three_pos dvd_rfl
        (w085608.2 σ (w711549 _ w085608.1 (z0.tower_top k))) mk ((S.C D).wf _ _ _ _ mk).2.2.1) _
      obtain ⟨a, s, s1, s2⟩ := sl.2 w w857491
      have w337609 : ∀ i, T.ev (s • L.l w) (m.z i) = T'.ev w (L.lam a (m.z i)) := fun i =>
        (m.w617143 i s _).trans (by rw [(L.ev.2 a 1 _ (m.w617143 i)).2, s1])
      have w978985 : o.pr (s • L.l w) = w343542 α *ᵥ o₁.pr x + z := by rw [w782745, pl, q]
      obtain ⟨u', mk', -⟩ := w657491 three_pos dvd_rfl (f1.2 σ (w711549 _ f1.1 (w617143.tower_top k))) (o.im.1.le ⟨_, rfl⟩)
        (w445484 is s2 (RingHom.eqLocusField σ.toRingHom (RingHom.id ℂ)) fun i =>
          w337609 i ▸ fx _ (Finset.mem_image₂_of_mem (Finset.mem_univ a) (Finset.mem_univ i)))
      exact w514042 _ _ σ _ u u' M mk (w978985 ▸ mk') w243174.1 (un _ (w722621 w243174 ad) ((algebraicClosure k ℂ).restrictScalars ℚ) σ _ u'
        (w445484 is s2 (algebraicClosure k ℂ).toSubfield fun i => w337609 i ▸ mem_algebraicClosure_iff.2 (w873009 rk _))
        (fun x r a => w711549 x r ((show IsAlgebraic (algebraicClosure k ℂ) x from a).restrictScalars k)) ((g.2.1 _).2 ⟨1, by rwa [one_smul]⟩) mk').1
  exact ⟨N₀, w314287, fun p hp n v => h p hp n v.V v.lt v.lt⟩

end w581521.w243304.w175992
