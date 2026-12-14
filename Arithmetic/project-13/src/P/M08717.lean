import P.M31223

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

variable {n ι κ μ : Type} [Fintype n] [DecidableEq n]

theorem w744062 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S)
    (t : Matrix κ ι ℤ) :
    v110816 b (w837720 S t) = w837720 R (w499643 n t) := by
  ext k i
  simp only [v110816, w499643, w837720, Matrix.of_apply, Matrix.map_apply, map_intCast]
  rw [← Matrix.diagonal_intCast', Matrix.diagonal_apply]
  split_ifs <;> simp

theorem w856571 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype κ]
    (b : Basis n R S)
    (t : Matrix μ κ S) (s : Matrix κ ι S) : v110816 b (t * s) = v110816 b t * v110816 b s := by
  ext k i
  simp only [v110816, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]

theorem w181519 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S)
    (t t' : Matrix κ ι S) :
    v110816 b (t + t') = v110816 b t + v110816 b t' := by
  ext k i
  simp [v110816]

omit [Fintype n] in
theorem w805897 (f : κ → ι) : w499643 n (w996693 ℤ f) = w996693 ℤ (Prod.map f (id : n → n)) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [w499643, w996693, Matrix.of_apply, Prod.map, id, Prod.ext_iff]
  by_cases h : c = a <;> by_cases h' : i = f k <;> simp [h, h', eq_comm]

omit [Fintype n] in
theorem w684512 [DecidableEq ι] (q : ℤ) : w499643 n (q • (1 : Matrix ι ι ℤ)) =
    q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [w499643, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h : a = c <;> by_cases h' : k = i <;> simp [h, h']

private theorem w967062 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (y : 𝓞 𝔽) (i : Fin (finrank ℚ 𝔽)) :
    b.repr (y : 𝔽) i = (ω.repr y i : ℚ) := by
  have hy : (y : 𝔽) = b.equivFun.symm (fun j => (ω.repr y j : ℚ)) := by
    rw [Basis.equivFun_symm_apply]
    conv_lhs => rw [← ω.sum_repr y]
    change algebraMap (𝓞 𝔽) 𝔽 _ = _
    simp [map_sum, b_eq, Int.cast_smul_eq_zsmul]
  rw [hy, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem w017457 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (t : Matrix κ ι (𝓞 𝔽)) :
    v110816 b (v341367 t) = w837720 ℚ (v110816 ω t) := by
  ext k i
  simp only [v110816, v341367, w837720, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, b_eq]
  rw [← w967062 b_eq]
  rfl

end w439130.w906888

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

section w638756
variable {n ι κ : Type} [Fintype n] [DecidableEq n]

private theorem w728606 {𝔽 : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (f : κ → ι) :
    v110816 b (w996693 𝔽 f) = w996693 ℚ (Prod.map f (id : n → n)) := by
  ext k i
  by_cases h1 : i.1 = f k.1 <;> by_cases h2 : k.2 = i.2 <;>
    simp [v110816, w996693, Matrix.one_apply, Prod.ext_iff, h1, h2, eq_comm]

end w638756

namespace w073616
variable {T T' : v556251} {n : Type} [Fintype n] [DecidableEq n] (h : w073616 T T' n) {ι κ : Type}
  [Fintype ι] [Fintype κ]

theorem w894643 (S : T'.Sub ι) : T'.v229830 S ↔ T.v229830 (h.e ι S) := by
  unfold v556251.v229830
  rw [← h.mem, ← h.o ι, (h.e ι).le_iff_le]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun _ => ?_))
  rw [← h.w857491, ← h.w857491, ← (h.e ι).map_inf, (h.e ι).injective.eq_iff]

theorem w546097 (S : T'.Sub ι) : T.v857391 (h.e ι S) = Fintype.card n * T'.v857391 S := by
  unfold v556251.v857391
  rw [← h.o ι, ← h.w857491, ← h.rel, ENNReal.toReal_mul, ENNReal.toReal_natCast]

include h in
theorem w391798 {ℓ : ℕ} (hT : T.v001542 ℓ) : T'.v001542 ℓ := by
  intro ι _ _ S hS q hq
  apply (h.e ι).injective
  rw [h.map, w684512, h.w857491]
  exact hT _ ((h.mem S).1 hS) q hq

theorem w207173 (S : T'.Sub ι) (S' : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.w530411 S') = (h.e ι S).v663963 (w996693 ℤ (Prod.map Sum.inl (id : n → n))) ⊓
      (h.e κ S').v663963 (w996693 ℤ (Prod.map Sum.inr (id : n → n))) := by
  rw [v747052.Sub.w747032, (h.e _).map_inf, h.comap, h.comap, w805897, w805897]

theorem w709697 : h.e Unit T'.o = T.o.pow (Unit × n) := by
  simpa only [v747052.Sub.w972527] using h.o Unit

end w073616

namespace w558936
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : w322504.{0} ℚ}
  {N : w322504.{0} 𝔽} (st : w558936 b M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w207173 (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.w530411 S') = (st.e ι S).v663963 (w996693 ℚ (Prod.map Sum.inl (id : n → n))) ⊓
      (st.e κ S').v663963 (w996693 ℚ (Prod.map Sum.inr (id : n → n))) := by
  rw [v747052.Sub.w747032, map_inf, st.comap, st.comap, w728606, w728606]

theorem w745902 (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (w837720 𝔽 t)) = (st.e ι S).map (w837720 ℚ (w499643 n t)) := by
  rw [st.map, w744062]

theorem w971072 (t : Matrix κ ι ℤ) (S : N.Sub κ) :
    st.e ι (S.v663963 (w837720 𝔽 t)) = (st.e κ S).v663963 (w837720 ℚ (w499643 n t)) := by
  rw [st.comap, w744062]

end w558936

theorem w573156 {K : Type} [Field K] {M : w322504.{0} K} {ι : Type} [Fintype ι]
    [DecidableEq ι] {a : K}
    (ha : a ≠ 0) (S : M.Sub ι) : S.map (a • (1 : Matrix ι ι K)) = S := by
  apply Subtype.ext
  rw [v747052.Sub.v279948, w064716, w115685, Submodule.map_smul _ _ _ ha, Submodule.map_id]

end w439130.w906888

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

variable {A : v746865} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : w493996 A.tow058570 𝔽 ω) (ℓ : Nat.Primes) {T' : v556251}
  (h : w073616 (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

def w493996.w335047 (ι : Type) [Fintype ι] : E.B.M.Sub ι →o T'.Sub ι where
  toFun S := (h.e ι).symm (A.w199037 ℓ (E.st.e ι S))
  monotone' _ _ hS := (h.e ι).symm.monotone ((A.w199037 ℓ).monotone (OrderHomClass.mono (E.st.e ι) hS))

namespace w493996

@[simp] theorem w439275 (S : E.B.M.Sub ι) : h.e ι (E.w335047 ℓ h ι S) = A.w199037 ℓ (E.st.e ι S) :=
  (h.e ι).apply_symm_apply _

theorem w658227 (S : E.B.M.Sub ι) : T'.v229830 (E.w335047 ℓ h ι S) ∧ T'.v857391 (E.w335047 ℓ h ι S) =
    w322504.w553964 S := by
  refine ⟨(h.w894643 _).2 (by rw [w439275]; exact (A.w087250 ℓ _).1), ?_⟩
  have key := h.w546097 (E.w335047 ℓ h ι S)
  rw [w439275, (A.w087250 ℓ _).2, E.st.w553964] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem w652052 (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.w335047 ℓ h (ι ⊕ κ) (S.w530411 S') = (E.w335047 ℓ h ι S).w530411 (E.w335047 ℓ h κ S') := by
  apply (h.e (ι ⊕ κ)).injective
  rw [h.w207173, w439275, w439275, w439275, E.st.w207173, ← top_inf_eq ((E.st.e ι S).v663963 _),
    ← w790957.w361061 (R := ℚ), ← w790957.w361061 (R := ℚ), A.w373948, A.w373948,
    show A.w199037 ℓ ⊤ = _ from (A.w546284 ℓ).w557385 A.mass, inf_assoc]
  refine inf_eq_right.2 ?_
  rw [v747052.Sub.v186788]
  intro x hx
  have h1 := (v747052.Sub.w336600.1 hx.1)
  have h2 := (v747052.Sub.w336600.1 hx.2)
  rw [v747052.Sub.v998217]
  rintro ⟨j | j, m⟩
  · exact v747052.Sub.v998217.1 ((A.w087250 ℓ (E.st.e ι S)).1.2.1 h1) (j, m)
  · exact v747052.Sub.v998217.1 ((A.w087250 ℓ (E.st.e κ S')).1.2.1 h2) (j, m)

theorem w289452 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.w335047 ℓ h ι (S ⊓ S'.v663963 (w837720 𝔽 t)) =
        E.w335047 ℓ h ι S ⊓ (E.w335047 ℓ h κ S').v663963 t := by
  apply (h.e ι).injective
  rw [w439275, map_inf, E.st.w971072, A.w373948, map_inf, h.comap, w439275, w439275]

theorem w918109 (a : T'.w696799 (w354531 v642603))
    (ha : ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a.app g S) = (A.w167406 ℓ).app g (h.e ι S))
    (g : w354531 v642603) (ι : Type)
    [Fintype ι] (S : E.B.M.Sub ι) : a.app g (E.w335047 ℓ h ι S) =
        E.w335047 ℓ h ι ((E.B.act.hom g).app ι S) := by
  apply (h.e ι).injective
  rw [ha, w439275, w439275, A.w378212, E.act]

theorem w909020 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) :
    (finrank ℚ 𝔽 : ℝ≥0∞) * T'.rel (E.w335047 ℓ h κ (S.map (w837720 𝔽 t)))
        ((E.w335047 ℓ h ι S).map t) =
      A.w546686 ℓ (w499643 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S) := by
  have key := h.rel (E.w335047 ℓ h κ (S.map (w837720 𝔽 t))) ((E.w335047 ℓ h ι S).map t)
  rw [Fintype.card_fin, w439275, h.map, w439275, E.st.w745902] at key
  exact key

end w493996
end w439130.w906888

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

namespace w073616
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {T T' : v556251} (h : w073616 T T' (Fin (finrank ℚ 𝔽)))
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def w085186 (t : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) : T'.Sub κ :=
  (h.e κ).symm ((h.e ι X).map (v110816 ω t))

theorem w081691 (t : Matrix κ ι ℤ) (X : T'.Sub ι) : h.w085186 ω (w837720 (𝓞 𝔽) t) X =
    X.map t := by
  have hc : w837720 ℤ (w499643 (Fin (finrank ℚ 𝔽)) t) = w499643 (Fin (finrank ℚ 𝔽)) t := by
    ext k i
    simp
  rw [w085186, w744062, hc, ← h.map, OrderIso.symm_apply_apply]

theorem w828485 (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.w085186 ω (t * s) X = h.w085186 ω t (h.w085186 ω s X) := by
  rw [w085186, w085186, w085186, OrderIso.apply_symm_apply, v747052.Sub.v708928, w856571]

theorem w907824 (t : Matrix κ ι (𝓞 𝔽)) (X X' : T'.Sub ι) :
    h.w085186 ω t (X ⊔ X') = h.w085186 ω t X ⊔ h.w085186 ω t X' := by
  rw [w085186, w085186, w085186, (h.e ι).map_sup, v747052.Sub.v732127, (h.e κ).symm.map_sup]

theorem w036285 (t t' : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.w085186 ω (t + t') X ≤ h.w085186 ω t X ⊔ h.w085186 ω t' X := by
  rw [w085186, w085186, w085186, ← (h.e κ).symm.map_sup, (h.e κ).symm.le_iff_le, w181519]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
  let _ : Module ℤ T.W := T.mod
  rw [w228837]
  exact add_mem (v747052.Sub.v186788.1 le_sup_left (v747052.Sub.v501117.2 ⟨x, hx, rfl⟩))
    (v747052.Sub.v186788.1 le_sup_right (v747052.Sub.v501117.2 ⟨x, hx, rfl⟩))

end w073616

namespace w493996
variable {A : v746865} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : w493996 A.tow058570 𝔽 ω) (ℓ : Nat.Primes) {T' : v556251}
  (h : w073616 (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w056535 (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι) :
    h.w085186 ω t (E.w335047 ℓ h ι S) ≤ E.w335047 ℓ h κ (S.map (v341367 t)) := by
  change (h.e κ).symm ((h.e ι (E.w335047 ℓ h ι S)).map (v110816 ω t)) ≤
    (h.e κ).symm (A.w199037 ℓ (E.st.e κ (S.map (v341367 t))))
  rw [w439275, (h.e κ).symm.le_iff_le, E.st.map, w017457 E.b_eq]
  exact A.w536965 ℓ _ _

end w493996
end w439130.w906888

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

namespace w493996
variable {A : v746865} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : w493996 A.tow058570 𝔽 ω) (ℓ : Nat.Primes) {T' : v556251}
  (h : w073616 (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽)))

private theorem w007333 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (E.st.e Unit S).map (w837720 ℚ (v110816 ω (Matrix.of fun _ _ : Unit => c))) = E.st.e Unit S := by
  have hc' : (algebraMap (𝓞 𝔽) 𝔽 c) ≠ 0 := by simpa using hc
  have ht : v341367 (Matrix.of fun _ _ : Unit => c) =
      (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix Unit Unit 𝔽) := by
    ext i j
    simp [v341367]
  rw [← w017457 E.b_eq, ← E.st.map, ht, w573156 hc']

private theorem w648374 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (A.w199037 ℓ (E.st.e Unit S)).map (v110816 ω (Matrix.of fun _ _ : Unit => c)) ≤
        A.w199037 ℓ (E.st.e Unit S) := by
  have key := A.w536965 ℓ (v110816 ω (Matrix.of fun _ _ : Unit => c)) (E.st.e Unit S)
  rwa [w007333 E c hc S] at key

private theorem w018665 (a : 𝓞 𝔽) (ha : a ≠ 0) (S : E.B.M.Sub Unit) :
    A.w199037 ℓ (E.st.e Unit S) ⊓ ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map
        (v110816 ω (Matrix.of fun _ _ : Unit => a)) =
      (A.w199037 ℓ (E.st.e Unit S)).map (v110816 ω (Matrix.of fun _ _ : Unit => a)) := by
  classical
  set T := (A.pl ℓ).T
  set w508236 := A.w199037 ℓ (E.st.e Unit S)
  set O := T.o.pow (Unit × Fin (finrank ℚ 𝔽))
  set R := v110816 ω (Matrix.of fun _ _ : Unit => a)
  have hpure := (A.w087250 ℓ (E.st.e Unit S)).1
  have hC : w508236 ∈ T.C _ := hpure.1
  have w699183 : O ∈ T.C _ := v556251.w909028
  refine le_antisymm ?_ (le_inf (w648374 E ℓ a ha S) (v747052.Sub.v146988 _ hpure.2.1))
  set Y := w508236 ⊓ O.map R
  have hY : Y ∈ T.C _ := (T.C _).inf_mem hC (T.w944867 R O w699183)
  set Z := O ⊓ Y.v663963 R
  have w512847 : Z ∈ T.C _ := T.w088030 R O w699183 Y hY
  have w079372 : Z.map R = Y := by
    rw [v747052.Sub.w394889]
    exact inf_eq_right.2 inf_le_right
  obtain ⟨a', ha'⟩ : a ∣ (((Algebra.norm ℤ a).natAbs : ℕ) : 𝓞 𝔽) := by
    have key := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton] at key
    exact Ideal.mem_span_singleton.1 key
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ)
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [q] using hN
  have w916769 : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero, Nat.cast_eq_zero, Int.natAbs_eq_zero] at ha'
    exact hN ha'
  set R' := v110816 ω (Matrix.of fun _ _ : Unit => a')
  have w181890 : R' * R = q • (1 : Matrix (Unit × Fin (finrank ℚ 𝔽)) (Unit × Fin (finrank ℚ 𝔽)) ℤ) := by
    have e1 : (Matrix.of fun _ _ : Unit => a') * (Matrix.of fun _ _ : Unit => a) =
        w837720 (𝓞 𝔽) (q • (1 : Matrix Unit Unit ℤ)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, w837720,
        Matrix.map_apply, Matrix.smul_apply, Subsingleton.elim i j, Matrix.one_apply_eq,
            smul_eq_mul, mul_one]
      rw [mul_comm, ← ha']
      exact (Int.cast_natCast _).symm
    show v110816 ω _ * v110816 ω _ = _
    rw [← w856571, e1, w744062, w684512]
    exact Matrix.ext fun i j => by simp only [w837720, Matrix.map_apply, Int.cast_id]
  have h1 : Z.map (q • 1) = T.w857491 (padicValInt ℓ q) Z := A.w391798 ℓ Z w512847 q hq
  have h2 : w508236 ⊓ O.map (q • 1) = T.w857491 (padicValInt ℓ q) w508236 := by
    rw [A.w391798 ℓ O w699183 q hq]
    exact hpure.2.2 _ (Nat.cast_nonneg _)
  have h3 : Z.map (q • 1) ≤ w508236 ⊓ O.map (q • 1) := by
    rw [← w181890, ← v747052.Sub.v708928, ← v747052.Sub.v708928, w079372]
    exact le_inf ((v747052.Sub.v146988 _ inf_le_left).trans (w648374 E ℓ a' w916769 S))
      (v747052.Sub.v146988 _ inf_le_right)
  rw [h1, h2] at h3
  rw [← w079372]
  exact v747052.Sub.v146988 _ ((v556251.w369498 _ w512847 hC).1 h3)

theorem w120497 (hs : E.w524539 fun _ _ _ => True) (a : 𝓞 𝔽) (S : E.B.M.Sub Unit)
    (ha : a ≠ 0) :
    T'.rel (E.w335047 ℓ h Unit S) (h.w085186 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * w322504.w553964 S) := by
  classical
  have hidx := hs ℓ Unit S a trivial ha
  have e1 : (a • (1 : Matrix Unit Unit (𝓞 𝔽))) = Matrix.of fun _ _ => a := by
    ext i j
    simp
  rw [e1] at hidx
  simp only [v746865.w546686] at hidx
  rw [w007333 E a ha S] at hidx
  have hrel := h.rel (E.w335047 ℓ h Unit S) (h.w085186 ω (Matrix.of fun _ _ : Unit => a) T'.o)
  have w825371 : h.e Unit (h.w085186 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map
          (v110816 ω (Matrix.of fun _ _ : Unit => a)) := by
    rw [w073616.w085186, OrderIso.apply_symm_apply, h.w709697]
  rw [E.w439275, w825371, ← (A.pl ℓ).T.w961613,
    w018665 E ℓ a ha S, hidx, Fintype.card_fin] at hrel
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  rw [show (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / finrank ℚ 𝔽 * w322504.w553964 S =
      padicValInt ℓ (Algebra.norm ℤ a) * w322504.w553964 S / finrank ℚ 𝔽 by
        ring, ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_natCast, ENNReal.eq_div_iff (by exact_mod_cast hd.ne')
        (ENNReal.natCast_ne_top _)]
  exact hrel

end w493996
end w439130.w906888

end

end
