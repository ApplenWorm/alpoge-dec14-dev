import P.M86570
import P.M60607
import P.M57298

namespace w595962.v240081

open w242173.K w123946 Matrix w807688 NumberField Height CategoryTheory AlgebraicGeometry w544855

namespace w044291

variable {K : w870640} {A : w589644 K} {m : ℕ}

def v724479 (c : w874488 A.X (Fin m)) : v209447 A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

theorem w645959 (c : w874488 A.X (Fin m)) {R : Type} [CommRing R] (ψ : K →+* R)
    {P : w300491 A (RingHom.id K)} {y : Fin m → K} (h : c.w375031 P.v207258 y) :
    c.w375031 (w300491.map A ψ (RingHom.comp_id ψ) P).v207258 fun i => ψ (y i) :=
  v209447.w588642.map (v724479 c) ψ h

theorem w056194 (c : w874488 A.X (Fin m)) {R : Type} [CommRing R] [Nontrivial R]
    {P : Spec (.of R) ⟶ A.X.left} {y : Fin m → R} (h : c.w375031 P y) : y ≠ 0 := fun z => by
  obtain ⟨j, -, u, -⟩ := h
  exact u.ne_zero (congrFun z j)

theorem v439727 (c : w874488 A.X (Fin m)) {R : Type} [Field R] (ψ : K →+* R) :
    Function.Injective (w300491.map A ψ (RingHom.comp_id ψ)) := fun P Q h => by
  let c' := v724479 c
  obtain ⟨x, hx⟩ := c'.w360555 P.v207258
  obtain ⟨y, hy⟩ := c'.w360555 Q.v207258
  have e : w756521 ψ ≫ P.v207258 = w756521 ψ ≫ Q.v207258 := congrArg w300491.v207258 h
  have hy' := v209447.w588642.map c' ψ hy
  rw [← e] at hy'
  obtain ⟨a, ha⟩ := (v209447.w588642.smul c' (v209447.w588642.map c' ψ hx)).1 hy'
  obtain ⟨j, -, xj, -⟩ := id hx
  have hψ : ψ (x j) ≠ 0 := (xj.map ψ).ne_zero
  have hj : ψ (y j) = a * ψ (x j) := by simpa [Units.smul_def] using congrFun ha j
  have hb : ∀ i, y i = y j / x j * x i := fun i => ψ.injective (by
    have hi : ψ (y i) = a * ψ (x i) := by simpa [Units.smul_def] using congrFun ha i
    rw [map_mul, map_div₀, hi, hj, mul_div_cancel_right₀ _ hψ])
  have hb₀ : y j / x j ≠ 0 := fun z => w056194 c hy (funext fun i => by
    rw [hb i, z, zero_mul, Pi.zero_apply])
  have hP : c'.w588642 P.v207258 y := (v209447.w588642.smul c' hx).2 ⟨Units.mk0 _ hb₀, funext fun i => by
    simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul, ← hb i]⟩
  exact w300491.ext (congrArg (fun f => f.left) (v209447.w588642.ext c' (P := P.hom) (Q := Q.hom) hP hy))

end w044291

open w044291 in
theorem w795208 : w166705 → w044291 := by
  intro hS K _ A e m c U t u hu k Z X P hX
  have law := (hS K A e m c U t u hu k Z X hX).2.2
  have w137505 := hu.surj
  set ι := e.comp (algebraMap K w340002)
  let w910061 := w300491.map A ι (RingHom.comp_id ι)
  have w674972 : ∀ Q, (w910061 Q).v207258 = w756521 ι ≫ Q.v207258 := fun Q => rfl
  have w020667 : Function.Surjective Z.cover := fun Q => by
    obtain ⟨v, rfl⟩ := w137505 Q
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 Z.det_ne_zero.isUnit) v
    obtain ⟨R, hR⟩ := Z.w499241.w867373
    obtain ⟨x, rfl⟩ := R.surjective w
    exact ⟨x, by rw [Z.w673644, hR]⟩
  obtain ⟨a, ha⟩ := w020667 (w910061 P)
  have hj : ∀ j : ℤ, Z.cover (j • a) = w910061 (j • P) := fun j => by rw [map_zsmul, map_zsmul, ha]
  have hn : ∀ j : ℤ, Z.cover (-(j • a)) = w910061 (-(j • P)) := fun j => by rw [map_neg, map_neg, hj]
  refine ⟨a, fun σ => (law σ a a).2 ?_, fun j => ⟨?_, ?_, fun y y' hy hy' => ?_⟩⟩
  · have fix : (σ.1 : ℂ →+* ℂ).comp ι = ι := RingHom.ext fun z => σ.2 _ ⟨_, z.2, rfl⟩
    show (Z.cover a).v207258 = w756521 (σ.1 : ℂ →+* ℂ) ≫ (Z.cover a).v207258
    rw [ha, w674972, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, fix]
  · show (Z.cover (j • a)).v207258 = _
    rw [hj]
    rfl
  · rw [hX.periods, hj]
    exact ⟨fun h => v439727 c ι (h.trans (map_zero w910061).symm), fun h => by rw [h, map_zero]⟩
  · have k₁ := Z.w817967 (j • a)
    have k₂ := Z.w817967 (-(j • a))
    rw [hj] at k₁
    rw [hn] at k₂
    obtain ⟨v, w573381⟩ := (v209447.w588642.smul (v724479 c) (w645959 c ι hy)).1 k₁
    obtain ⟨v', hv'⟩ := (v209447.w588642.smul (v724479 c) (w645959 c ι hy')).1 k₂
    have h₁ : ∀ l, Z.form l (j • a) = v * ι (y l) := fun l => by simpa [Units.smul_def] using congrFun w573381 l
    have h₂ : ∀ l, Z.form l (-(j • a)) = v' * ι (y' l) := fun l => by simpa [Units.smul_def] using congrFun hv' l
    refine ⟨fun i => y (i 0) * y' (i 1) * (y (i 2) * y' (i 3)),
      ⟨(v : ℂ) ^ 2 * (v' : ℂ) ^ 2, by simp, funext fun i => ?_⟩, ?_⟩
    · simp only [w890608.v586606, h₁, h₂, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
      ring
    · have hx : ∀ b : Fin 4, ![y, y', y, y'] b ≠ 0 := fun b => by
        fin_cases b
        exacts [w056194 c hy, w056194 c hy',
          w056194 c hy, w056194 c hy']
      have key := logHeight_fun_prod_eq (ι := fun _ : Fin 4 => Fin m) hx
      simp only [Fin.prod_univ_four, Fin.sum_univ_four] at key
      have hw : (fun i : Fin 4 → Fin m => y (i 0) * y' (i 1) * (y (i 2) * y' (i 3))) =
          fun I => ![y, y', y, y'] 0 (I 0) * ![y, y', y, y'] 1 (I 1) * ![y, y', y, y'] 2 (I 2) *
            ![y, y', y, y'] 3 (I 3) := funext fun i => by simp only [Matrix.cons_val]; ring
      rw [hw, key]
      simp only [Matrix.cons_val]
      ring

end w595962.v240081
