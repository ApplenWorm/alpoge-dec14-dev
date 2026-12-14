module
public import P.M71067
import P.M44298

noncomputable section

namespace w439130.w611278

open MvPolynomial w121505 w459051

section Class

variable {𝒞 : Cone} {d₀ : ℕ} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L']

theorem w511573 {G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} (hG : G ∈ 𝒞.w526785) : G ∈ 𝒞.I := by
  have h := Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  rw [← h]
  exact Submodule.subset_span hG

omit [NumberField L] [NumberField L'] in
theorem w539618 (Dc : w950109 𝒞 L L') (t : 𝒞.θ → L) (y : 𝒞.η → L') :
    Dc.v779970 t y = fun v =>
      algebraMap L L' Dc.s ^ Sum.elim (fun _ => 1) 𝒞.wt v * 𝒞.w071940 t y v := by
  funext v
  rcases v with a | j <;> simp [w950109.v779970, Cone.w346830, Cone.w071940]

omit [NumberField L] [NumberField L'] in
theorem w957908 (D w557457 : w950109 𝒞 L L') (t : 𝒞.θ → L) (y : 𝒞.η → L') (hs : D.s ≠ 0)
    (v : 𝒞.θ ⊕ 𝒞.η) :
    w557457.v779970 t y v = algebraMap L L' (w557457.s / D.s) ^ 𝒞.v668546 v * D.v779970 t y v := by
  have hs' : algebraMap L L' D.s ≠ 0 := (map_ne_zero _).mpr hs
  rcases v with a | j <;> simp [w950109.v779970, Cone.w346830, Cone.v668546, div_pow] <;>
    field_simp

theorem w896689 {K : Type} [Field K] [NumberField K] (θ : K) :
    Polynomial.aeval θ (Polynomial.derivative (minpoly ℚ θ)) ≠ 0 := by
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ θ)

variable (ζ : w121505 𝒞 d₀ (Module.finrank ℚ L') → ℤ) (c : Bool) (Dc : w950109 𝒞 L L')
  {t : 𝒞.θ → L} {y : 𝒞.η → L'}

theorem w824866 (hd : Dc.w012522 d₀ _ c t y ζ) :
    w479758 ζ Dc.w554041 (w114471 c) = algebraMap L L' Dc.w456816 :=
  w441258 ζ _ _ _ _ _ (fun k => by
    rw [w333731, w573689 ζ (c := c) (l := w155841 c k)
      (by simp [w761997, w155841])]) hd.2.2.2.1

theorem w452644 (hd : Dc.w012522 d₀ _ c t y ζ) (v : 𝒞.θ ⊕ 𝒞.η) :
    w479758 ζ Dc.w554041 (w650741 c v) = Dc.v779970 t y v := by
  rcases v with a | j
  · exact w418263 ζ c _ _ _ _ _ _ (w824866 ζ c Dc hd) (fun k => by
      rw [w333731, w573689 ζ (c := c) (l := w581720 c a k)
        (by simp [w761997, w581720])]) (hd.2.2.2.2.1 a)
  · exact w441258 ζ _ _ _ _ _ (fun k => by
      rw [w333731, w573689 ζ (c := c) (l := w744859 c j k)
        (by simp [w761997, w744859])]) (hd.2.2.2.2.2.1 j)

theorem w201190 (hd : Dc.w012522 d₀ _ c t y ζ) :
    w479758 ζ Dc.w554041 (w132028 c) = Dc.G :=
  w441258 ζ _ _ _ _ _ (fun k => by
    rw [w333731, w573689 ζ (c := c) (l := w727109 c k)
      (by simp [w761997, w727109])]) hd.2.2.2.2.2.2.1

theorem w684323 (hd : Dc.w012522 d₀ _ c t y ζ) (f : 𝒞.Φ) :
    w479758 ζ Dc.w554041 (w252135 c f) = Dc.A f :=
  w441258 ζ _ _ _ _ _ (fun k => by
    rw [w333731, w573689 ζ (c := c) (l := w723223 c f k)
      (by simp [w761997, w723223])]) (hd.2.2.2.2.2.2.2 f)

theorem w441030 (θ : L')
    (w159613 : minpoly ℚ θ = w091359 _ (ζ (den c)) (fun k => ζ (w572915 c k)))
    (h : Polynomial (w433030 𝒞 d₀ (Module.finrank ℚ L'))) (hh : w479758 ζ θ h = 0)
    (k : Fin (Module.finrank ℚ L')) : w322544 ζ (w208096 c h k) = 0 := by
  rw [w208096, w564901 _ (w517687 c), w225616 ζ c θ w159613]
  exact w130489 _ _ hh _

theorem w641939 (θ : L') (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (w159613 : minpoly ℚ θ = w091359 _ (ζ (den c)) (fun k => ζ (w572915 c k)))
    (h : Polynomial (w433030 𝒞 d₀ (Module.finrank ℚ L'))) :
    w322544 ζ (w880696 (w026991 c) (Module.finrank ℚ L') h) =
      Algebra.norm ℚ (w479758 ζ θ h) := by
  rw [w655537 _ (w517687 c), w225616 ζ c θ w159613, w794669 hθ]
  rfl

theorem w670124 (hd : Dc.w012522 d₀ _ c t y ζ) :
    w479758 ζ Dc.w554041 ((Polynomial.derivative (w335294 c)).comp (w114471 c)) =
      algebraMap L L' (Polynomial.aeval Dc.w456816 (Polynomial.derivative (minpoly ℚ Dc.w456816))) := by
  rw [w925451, w824866 ζ c Dc hd, ← Polynomial.derivative_map,
    w507366 ζ c Dc.w456816 hd.2.2.1, Polynomial.aeval_algebraMap_apply]

theorem w103142 (g : ℕ) (w573381 : Dc.v806643 g t y) (hd : Dc.w012522 d₀ _ c t y ζ)
    (hI : ∀ G ∈ 𝒞.I, aeval (𝒞.w071940 t y) G = 0)
    (i : v102691 𝒞 (Module.finrank ℚ L')) :
    w322544 ζ (w026056 g c i) = 0 := by
  have w167635 := w452644 ζ c Dc hd
  rcases i with k | ⟨G, k⟩ | k
  · refine w441030 ζ c Dc.w554041 hd.2.1 _ ?_ k
    rw [w925451, w824866 ζ c Dc hd, w507366 ζ c Dc.w456816 hd.2.2.1,
      Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  · refine w441030 ζ c Dc.w554041 hd.2.1 _ ?_ k
    rw [w212200]
    simp only [w167635]
    rw [w539618]
    exact w481807 _ _ _ 𝒞.I 𝒞.w582376 hI G.1 (w511573 G.2)
  · refine w441030 ζ c Dc.w554041 hd.2.1 _ ?_ k
    simp only [map_sub, map_sum, map_mul, map_pow, w212200, w167635,
      w201190 ζ c Dc hd, w684323 ζ c Dc hd]
    rw [w573381.2.2.2.2, sub_self]

theorem w599452 (g a : ℕ) (w573381 : Dc.v806643 g t y) (hd : Dc.w012522 d₀ _ c t y ζ) :
    w322544 ζ (w897317 g a c) = Dc.w354676 g a := by
  rw [w897317, w641939 ζ c Dc.w554041 w573381.1 hd.2.1, w950109.w354676, map_pow,
    map_pow, map_mul, w670124 ζ c Dc hd, w201190 ζ c Dc hd]

theorem w066097 (g : ℕ) (w573381 : Dc.v806643 g t y) (hd : Dc.w012522 d₀ _ c t y ζ) :
    w322544 ζ (w880696 (w026991 c) (Module.finrank ℚ L')
      (Polynomial.derivative (w026991 c))) ≠ 0 ∧
    w322544 ζ (w880696 (w026991 c) (Module.finrank ℚ L')
      ((Polynomial.derivative (w335294 c)).comp (w114471 c))) ≠ 0 ∧
    w322544 ζ (w880696 (w026991 c) (Module.finrank ℚ L') (w132028 c)) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [w641939 ζ c Dc.w554041 w573381.1 hd.2.1, Ne, Algebra.norm_eq_zero_iff]
  · rw [w797366, ← Polynomial.derivative_map, w225616 ζ c Dc.w554041 hd.2.1]
    exact w896689 _
  · rw [w670124 ζ c Dc hd]
    exact (map_ne_zero _).mpr (w896689 _)
  · rw [w201190 ζ c Dc hd]
    exact w573381.2.2.2.1

end Class

section Final

variable {𝒞 : Cone} {d₀ : ℕ} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L'] (ζ : w121505 𝒞 d₀ (Module.finrank ℚ L') → ℤ) (D w557457 : w950109 𝒞 L L')
  {t : 𝒞.θ → L} {y : 𝒞.η → L'}

omit [NumberField L] [Algebra L L'] in
theorem w762926 (hx : w112390 d₀ _ D w557457 ζ) :
    w479758 ζ D.w554041 w037892 = w557457.w554041 :=
  w441258 ζ _ _ _ _ _ (fun k => by
    rw [w333731, w984616 ζ (l := w023420 k)
      (by simp [w376566, w023420])])
    hx.2.1

omit [NumberField L] [Algebra L L'] in
theorem w505732 (hx : w112390 d₀ _ D w557457 ζ) :
    w479758 ζ w557457.w554041 w836129 = D.w554041 :=
  w441258 ζ _ _ _ _ _ (fun k => by
    rw [w333731, w984616 ζ (l := w650091 k)
      (by simp [w376566, w650091])]) hx.2.2.1

theorem w190068 (hd : D.w012522 d₀ _ true t y ζ)
    (hx : w112390 d₀ _ D w557457 ζ) :
    w479758 ζ D.w554041 w357239 = algebraMap L L' (w557457.s / D.s) :=
  w418263 ζ true _ _ _ _ _ _ (w824866 ζ true D hd) (fun k => by
    rw [w333731, w984616 ζ (l := w753380 k)
      (by simp [w376566, w753380])])
    hx.2.2.2

theorem w328818 (g : ℕ) (w573381 : D.v806643 g t y) (hd : D.w012522 d₀ _ true t y ζ)
    (hx : w112390 d₀ _ D w557457 ζ) :
    w322544 ζ w316890 = Algebra.norm ℚ (algebraMap L L' (w557457.s / D.s)) := by
  rw [w316890, w641939 ζ true D.w554041 w573381.1 hd.2.1,
    w190068 ζ D w557457 hd hx]

theorem w570293 (g : ℕ) (w573381 : D.v806643 g t y) (hd : D.w012522 d₀ _ true t y ζ)
    (w317364 : w557457.w012522 d₀ _ false t y ζ) (hx : w112390 d₀ _ D w557457 ζ)
    (i : w156223 𝒞 (Module.finrank ℚ L')) : w322544 ζ (w897279 i) = 0 := by
  rcases i with k | k | ⟨v, k⟩
  · refine w441030 ζ true D.w554041 hd.2.1 _ ?_ k
    rw [w925451, w762926 ζ D w557457 hx, w225616 ζ false w557457.w554041 w317364.2.1,
      minpoly.aeval]
  · refine w441030 ζ true D.w554041 hd.2.1 _ ?_ k
    rw [map_sub, w925451, w762926 ζ D w557457 hx, w452458, ← w797366,
      w505732 ζ D w557457 hx, sub_self]
  · refine w441030 ζ true D.w554041 hd.2.1 _ ?_ k
    rw [map_sub, map_mul, map_pow, w925451, w762926 ζ D w557457 hx,
      ← w797366, w452644 ζ false w557457 w317364, w190068 ζ D w557457 hd hx,
      w452644 ζ true D hd, w957908 D w557457 t y w573381.2.2.1, sub_self]

end Final

public theorem w524170 : w048188 := by
  intro 𝒞 g e d a a' K a₀ α L L' _ _ _ _ _ t y D w557457 S ζ w926297 hD w868476 hd w317364 hx w225198
  have h₁ : ζ (den true) ≠ 0 := hd.1.ne'
  have h₂ : ζ (den false) ≠ 0 := w317364.1.ne'
  have h₃ : ζ w197796 ≠ 0 := hx.1.ne'
  have w798851 : ∀ E, w322544 ζ E = 0 → eval ζ (w146543 E) = 0 := fun E hE => by
    obtain ⟨u, -, he⟩ := w594084 ζ h₁ h₂ h₃ E
    have : ((eval ζ (w146543 E) : ℤ) : ℚ) = 0 := by rw [he]; exact mul_eq_zero_of_right _ hE
    exact_mod_cast this
  have w663854 : ∀ E, w322544 ζ E ≠ 0 → eval ζ (w146543 E) ≠ 0 := fun E hE h0 => by
    obtain ⟨u, hu, he⟩ := w594084 ζ h₁ h₂ h₃ E
    rw [h0, Int.cast_zero] at he
    exact mul_ne_zero hu hE he.symm
  refine ⟨fun i => ?_, ?_⟩
  · rcases i with ⟨c, i⟩ | i | i
    · cases c
      · exact w798851 _ (w103142 ζ false w557457 g w868476 w317364 w926297.2.2.1 i)
      · exact w798851 _ (w103142 ζ true D g hD hd w926297.2.2.1 i)
    · exact w798851 _ (w570293 ζ D w557457 g hD hd w317364 hx i)
    · obtain ⟨hB, -, hX, -, hA, w358853, -, -⟩ := w225198
      fin_cases i
      · have hnum : w322544 ζ (w199404 g e a a') = (ζ (den true) : ℚ) ^ a' *
            D.w354676 g a * Algebra.norm ℚ (algebraMap L L' (w557457.s / D.s)) ^
              (-(w546809 (𝒞 := 𝒞) g e a)).toNat := by
          simp only [w199404, map_mul, map_pow, w333731, w346546,
            w599452 ζ true D g a hD hd, w328818 ζ D w557457 g hD hd hx]
        have hden : w322544 ζ (w035197 g e a a') = (ζ (den false) : ℚ) ^ a' *
            w557457.w354676 g a * Algebra.norm ℚ (algebraMap L L' (w557457.s / D.s)) ^
              (w546809 (𝒞 := 𝒞) g e a).toNat := by
          simp only [w035197, map_mul, map_pow, w333731, w346546,
            w599452 ζ false w557457 g a w868476 w317364, w328818 ζ D w557457 g hD hd hx]
        have w567160 : w322544 ζ (w035197 g e a a') ≠ 0 := by
          rw [hden]
          refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast h₂)) ?_)
            (pow_ne_zero _ ?_)
          · rw [w950109.w354676]
            exact pow_ne_zero _ (by
              rw [Ne, Algebra.norm_eq_zero_iff]
              exact mul_ne_zero ((map_ne_zero _).mpr (w896689 _))
                w868476.2.2.2.1)
          · rw [Ne, Algebra.norm_eq_zero_iff, map_eq_zero]
            exact div_ne_zero w868476.2.2.1 hD.2.2.1
        have w502249 : (ζ (v485645 0) : ℚ) / ζ (v485645 1) =
            w322544 ζ (w199404 g e a a') / w322544 ζ (w035197 g e a a') := by
          rw [hX, hnum, hden, w467481]
        have hB' : (ζ (v485645 1) : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
        rw [div_eq_div_iff hB' w567160] at w502249
        have key : ∀ A B k x z : ℚ, A * x = z * B → A * (k * x) - B * (k * z) = 0 :=
          fun A B k x z h => by linear_combination k * h
        have : ((eval ζ (w332275 g e a a' 0) : ℤ) : ℚ) = 0 := by
          simp only [w332275, map_sub, map_mul, eval_X, Int.cast_sub, Int.cast_mul]
          rw [w372737 ζ h₁ h₂ h₃, w372737 ζ h₁ h₂ h₃,
            max_comm (w554088 (w761997 true) (w199404 g e a a')),
            max_comm (w554088 (w761997 false) (w199404 g e a a')),
            max_comm (w554088 w376566 (w199404 g e a a'))]
          exact key _ _ _ _ _ w502249
        exact_mod_cast this
      · change eval ζ (w332275 g e a a' 1) = 0
        simp only [w332275, map_sub, map_mul, eval_X, hA, sub_self]
      · change eval ζ (w332275 g e a a' 2) = 0
        simp only [w332275, map_sub, map_add, map_mul, eval_X, map_one, w358853, sub_self]
  · have hT := w066097 ζ true D g hD hd
    have hF := w066097 ζ false w557457 g w868476 w317364
    have w093696 : w322544 ζ (w880696 (w026991 true) (Module.finrank ℚ L')
        (w650741 true (Sum.inl a₀))) ≠ 0 := by
      rw [w641939 ζ true D.w554041 hD.1 hd.2.1, Ne, Algebra.norm_eq_zero_iff,
        w452644 ζ true D hd]
      exact (map_ne_zero _).mpr (mul_ne_zero hD.2.2.1 w926297.2.2.2.2.1)
    have hΔ : w322544 ζ (w880696 (w026991 true) (Module.finrank ℚ L')
        (aeval (w650741 true) (𝒞.Δ α))) ≠ 0 := by
      rw [w641939 ζ true D.w554041 hD.1 hd.2.1, Ne, Algebra.norm_eq_zero_iff,
        w212200]
      simp only [w452644 ζ true D hd]
      rw [w539618]
      obtain ⟨m, hm⟩ := 𝒞.w720922 α
      rw [w754421 _ _ _ _ hm]
      exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).mpr hD.2.2.1)) w926297.2.2.2.1
    have hR : w322544 ζ w316890 ≠ 0 := by
      rw [w328818 ζ D w557457 g hD hd hx, Ne, Algebra.norm_eq_zero_iff, map_eq_zero]
      exact div_ne_zero w868476.2.2.1 hD.2.2.1
    simp only [w641284, map_mul, Fintype.prod_bool, eval_X]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)
      (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (w663854 _ hT.1) (w663854 _ hT.2.1)) (w663854 _ hT.2.2))
        (mul_ne_zero (mul_ne_zero (w663854 _ hF.1) (w663854 _ hF.2.1)) (w663854 _ hF.2.2))))
      (w663854 _ w093696)) (w663854 _ hΔ)) (w663854 _ hR)

end w439130.w611278
