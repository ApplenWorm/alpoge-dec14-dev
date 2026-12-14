module
public import P.M33966

@[expose] public section

namespace w387988

open Matrix Real UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace w352182

open v878938

namespace w332686

variable {p : ℕ} [Fact p.Prime]


private theorem w572625 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (w513829 : w903213 J) :
    J 1 0 ≠ 0 ∧ J 0 1 ≠ 0 := by
  obtain ⟨w592256, w557112⟩ := w513829
  rw [Matrix.trace_fin_two] at w592256
  constructor
  · intro h
    apply w557112 (J 0 0)
    rw [Matrix.det_fin_two, h]
    linear_combination (J 0 0) * w592256
  · intro h
    apply w557112 (J 0 0)
    rw [Matrix.det_fin_two, h]
    linear_combination (J 0 0) * w592256

private theorem w042074 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (v : Fin 2 → ZMod p) :
    w323988 J v = v 0 * (J 1 0 * v 0 + J 1 1 * v 1) - v 1 * (J 0 0 * v 0 + J 0 1 * v 1) := by
  simp [w323988, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem w825156 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (w513829 : w903213 J) {v : Fin 2 → ZMod p}
    (h : w323988 J v = 0) : v = 0 := by
  have w754179 := (w572625 w513829).1
  obtain ⟨w592256, w557112⟩ := w513829
  rw [Matrix.trace_fin_two] at w592256
  rw [w042074] at h
  by_cases hv1 : v 1 = 0
  · have w961853 : v 0 = 0 := by
      have : J 1 0 * v 0 ^ 2 = 0 := by rw [hv1] at h; linear_combination h
      simpa [w754179] using this
    ext i; fin_cases i <;> simp [w961853, hv1]
  · exfalso
    apply w557112 ((J 1 0 * v 0 - J 0 0 * v 1) / v 1)
    rw [Matrix.det_fin_two]
    field_simp
    linear_combination (J 1 0) * h + (J 0 0 * v 1 ^ 2 - J 1 0 * v 0 * v 1) * w592256

private theorem w480144 {J g : Matrix (Fin 2) (Fin 2) (ZMod p)} {ε : ZMod p} (hε : ε * ε = 1)
    (hg : g * J = ε • (J * g)) (w557112 : g.det = 1) (v : Fin 2 → ZMod p) :
    w323988 J (g *ᵥ v) = ε * w323988 J v := by
  have w605446 : J * g = ε • (g * J) := by rw [hg, smul_smul, hε, one_smul]
  have key : J *ᵥ (g *ᵥ v) = ε • (g *ᵥ (J *ᵥ v)) := by
    rw [Matrix.mulVec_mulVec, w605446, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  simp only [w323988, key]
  rw [Matrix.det_fin_two] at w557112
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination ε * (v 0 * (J 1 0 * v 0 + J 1 1 * v 1) - v 1 * (J 0 0 * v 0 + J 0 1 * v 1)) * w557112

private theorem w883648 {J h : Matrix (Fin 2) (Fin 2) (ZMod p)} (w513829 : w903213 J) {ε : ZMod p}
    (hh : h * J = ε • (J * h)) {v : Fin 2 → ZMod p} (w573381 : v ≠ 0) (w527667 : h *ᵥ v = 0) : h = 0 := by
  have hu : h *ᵥ (J *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, hh, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, w527667,
      Matrix.mulVec_zero, smul_zero]
  have hn : w323988 J v ≠ 0 := fun h0 => w573381 (w825156 w513829 h0)
  rw [w042074] at hn
  have e1 := congrFun w527667 0
  have e2 := congrFun w527667 1
  have w694113 := congrFun hu 0
  have w033666 := congrFun hu 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at e1 e2 w694113 w033666
  set u0 := J 0 0 * v 0 + J 0 1 * v 1
  set u1 := J 1 0 * v 0 + J 1 1 * v 1
  have w783849 : h 0 0 = 0 := (mul_eq_zero.mp (by linear_combination u1 * e1 - v 1 * w694113)).resolve_right hn
  have w254759 : h 0 1 = 0 := (mul_eq_zero.mp (by linear_combination v 0 * w694113 - u0 * e1)).resolve_right hn
  have w754179 : h 1 0 = 0 := (mul_eq_zero.mp (by linear_combination u1 * e2 - v 1 * w033666)).resolve_right hn
  have w206190 : h 1 1 = 0 := (mul_eq_zero.mp (by linear_combination v 0 * w033666 - u0 * e2)).resolve_right hn
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w783849, w254759, w754179, w206190]

theorem w675763 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)} (hg : g ∈ w808351 J)
    (v : Fin 2 → ZMod p) : w323988 J (g.1 *ᵥ v) = w323988 J v ∨ w323988 J (g.1 *ᵥ v) = -w323988 J v := by
  have w557112 : g.1.det = 1 := g.2
  rcases (Finset.mem_filter.mp hg).2 with h | h
  · left
    simpa using w480144 (ε := 1) (by norm_num) (by rw [one_smul]; exact h) w557112 v
  · right
    simpa using w480144 (ε := -1) (by norm_num) (by rw [neg_one_smul]; exact h) w557112 v

theorem w576271 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (w513829 : w903213 J) {g : SL(2, ZMod p)}
    (hg : g ∈ w808351 J) (w754179 : g 1 0 = 0) (h1 : g ≠ 1) (h2 : g ≠ -1) : g 0 0 ^ 2 = -1 := by
  have w365400 := (w572625 w513829).1
  have w557112 : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := g.2
  rw [Matrix.det_fin_two, w754179] at w557112
  rcases (Finset.mem_filter.mp hg).2 with h | h
  · exfalso
    have w614099 := congrFun (congrFun h 0) 0
    have w931234 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, w754179] at w614099 w931234
    have w206190 : g 1 1 = g 0 0 := by
      have : (g 1 1 - g 0 0) * J 1 0 = 0 := by linear_combination w931234
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right w365400)
    have w254759 : g 0 1 = 0 := by
      have : g 0 1 * J 1 0 = 0 := by linear_combination w614099
      exact (mul_eq_zero.mp this).resolve_right w365400
    have hsq : (g 0 0 - 1) * (g 0 0 + 1) = 0 := by rw [w206190] at w557112; linear_combination w557112
    rcases mul_eq_zero.mp hsq with h0 | h0
    · apply h1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [w754179, w254759, w206190] <;> linear_combination h0
    · apply h2
      ext i j
      fin_cases i <;> fin_cases j <;> simp [w754179, w254759, w206190] <;> linear_combination h0
  · have w931234 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, w754179, Matrix.neg_apply] at w931234
    have w206190 : g 1 1 = -g 0 0 := by
      have : (g 1 1 + g 0 0) * J 1 0 = 0 := by linear_combination w931234
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_right w365400)
    rw [w206190] at w557112
    linear_combination -w557112

private theorem w912865 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ w808351 J) :
    g.1 * J = (1 : ZMod p) • (J * g.1) ∨ g.1 * J = (-1 : ZMod p) • (J * g.1) := by
  rcases (Finset.mem_filter.mp hg).2 with h | h
  · exact Or.inl (by rw [one_smul]; exact h)
  · exact Or.inr (by rw [neg_one_smul]; exact h)

private theorem w296499 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (w513829 : w903213 J) {ε : ZMod p}
    {a b : SL(2, ZMod p)} (ha : a.1 * J = ε • (J * a.1)) (hb : b.1 * J = ε • (J * b.1))
    {v : Fin 2 → ZMod p} (w573381 : v ≠ 0) (hab : a.1 *ᵥ v = b.1 *ᵥ v) : a = b := by
  have h0 : (a.1 - b.1) * J = ε • (J * (a.1 - b.1)) := by rw [sub_mul, mul_sub, smul_sub, ha, hb]
  have := w883648 w513829 h0 w573381 (by rw [Matrix.sub_mulVec, hab, sub_self])
  exact Subtype.ext (sub_eq_zero.mp this)

theorem w280849 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (w513829 : w903213 J)
    {v : Fin 2 → ZMod p} (w573381 : v ≠ 0) (w : Fin 2 → ZMod p) :
    ((w808351 J).filter fun g => g.1 *ᵥ v = w).card ≤ 2 := by
  classical
  set s := (w808351 J).filter fun g => g.1 *ᵥ v = w
  have key : ∀ ε : ZMod p, (s.filter fun g => g.1 * J = ε • (J * g.1)).card ≤ 1 := by
    intro ε
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [s, Finset.mem_filter] at ha hb
    exact w296499 w513829 ha.2 hb.2 w573381 (ha.1.2.trans hb.1.2.symm)
  calc s.card ≤ (s.filter (fun g => g.1 * J = (1 : ZMod p) • (J * g.1)) ∪
        s.filter (fun g => g.1 * J = (-1 : ZMod p) • (J * g.1))).card := by
        apply Finset.card_le_card
        intro g hg
        rcases w912865 (Finset.mem_filter.mp hg).1 with h | h
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hg, h⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hg, h⟩))
    _ ≤ 1 + 1 := (Finset.card_union_le _ _).trans (add_le_add (key 1) (key (-1)))

private theorem w259196 {a b k : ZMod p} (ha : a ≠ 0) :
    (Finset.univ.filter fun x : ZMod p => a * x ^ 2 + b * x + k = 0).card ≤ 2 := by
  classical
  set P : Polynomial (ZMod p) := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
    Polynomial.C k
  have w795580 : P.natDegree = 2 := Polynomial.natDegree_quadratic ha
  have w713276 : P ≠ 0 := by intro h; rw [h] at w795580; simp at w795580
  calc _ ≤ P.roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots w713276]
        simpa [P] using (Finset.mem_filter.mp hx).2
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ 2 := w795580 ▸ Polynomial.card_roots' P

private theorem w676181 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (w513829 : w903213 J) {ε : ZMod p}
    (hε : ε * ε = 1) :
    (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = ε • (J * g.1)).card ≤ 2 * p := by
  classical
  set S := Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = ε • (J * g.1)
  have w365400 := (w572625 w513829).1
  have he : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this
  have hcol : ∀ g : SL(2, ZMod p), g.1 *ᵥ ![1, 0] = ![g 0 0, g 1 0] := by
    intro g; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have fiber : ∀ c : ZMod p, (S.filter fun g => g 1 0 = c).card ≤ 2 := by
    intro c
    calc _ ≤ ((S.filter fun g => g 1 0 = c).image fun g => g 0 0).card := by
          rw [Finset.card_image_of_injOn]
          intro a ha b hb hab
          simp only [S, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          refine w296499 w513829 ha.1 hb.1 he ?_
          rw [hcol, hcol]
          simp only at hab
          rw [hab, ha.2, hb.2]
      _ ≤ (Finset.univ.filter fun x : ZMod p =>
            J 1 0 * x ^ 2 + ((J 1 1 - J 0 0) * c) * x + (-(J 0 1 * c ^ 2) - ε * w323988 J ![1, 0]) = 0).card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          have := w480144 hε hg.1 g.2 ![1, 0]
          rw [hcol, w042074, hg.2] at this
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
          linear_combination this
      _ ≤ 2 := w259196 w365400
  calc S.card = ∑ c : ZMod p, (S.filter fun g => g 1 0 = c).card :=
        Finset.card_eq_sum_card_fiberwise (fun g _ => Finset.mem_univ _)
    _ ≤ ∑ _c : ZMod p, 2 := Finset.sum_le_sum fun c _ => fiber c
    _ = 2 * p := by simp [ZMod.card, mul_comm]

theorem w508284 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (w513829 : w903213 J) :
    (w808351 J).card ≤ 4 * p := by
  classical
  calc (w808351 J).card ≤
        ((Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = (1 : ZMod p) • (J * g.1)) ∪
          (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = (-1 : ZMod p) • (J * g.1))).card := by
        apply Finset.card_le_card
        intro g hg
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases w912865 hg with h | h
        · exact Or.inl ⟨Finset.mem_univ _, h⟩
        · exact Or.inr ⟨Finset.mem_univ _, h⟩
    _ ≤ 2 * p + 2 * p := (Finset.card_union_le _ _).trans
        (add_le_add (w676181 w513829 (by norm_num)) (w676181 w513829 (by norm_num)))
    _ = 4 * p := by ring

noncomputable def w796482 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : QuadraticForm (ZMod p) (Fin 2 → ZMod p) :=
  LinearMap.BilinMap.toQuadraticMap (LinearMap.mk₂ (ZMod p) (fun x y : Fin 2 → ZMod p =>
      (2⁻¹ * x 1) * (J 1 0 * (2⁻¹ * y 1) + J 1 1 * (48 * y 0)) -
        (48 * x 0) * (J 0 0 * (2⁻¹ * y 1) + J 0 1 * (48 * y 0)))
    (by intros; simp only [Pi.add_apply]; ring) (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring) (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring))

theorem w827041 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : ZMod p) :
    w796482 J ![a, b] = w323988 J ![2⁻¹ * b, 48 * a] := by
  simp [w796482, w323988, LinearMap.BilinMap.toQuadraticMap_apply, mulVec, dotProduct, Fin.sum_univ_two]

theorem w481465 (hE : w756843) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (w513829 : w903213 J) (A B : ℕ)
    (hA : 1 ≤ A) (hAB : A ≤ B) (hB : 4 * B < p) (hA' : 48 * A < p) :
    ((∑ g ∈ w808351 J, ((w114254 p A B).filter fun v => g.1 *ᵥ v ∈ w114254 p A B).card : ℕ) : ℝ) ≤
      4 * p + 4 * (10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + Real.log A) ^ 2) := by
  classical
  have w310665 : (48 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 48 p).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  set Z := Finset.Icc (-A : ℤ) A ×ˢ Finset.Icc (-B : ℤ) B with w512847
  set w569478 : ℤ × ℤ → Fin 2 → ZMod p := fun z => ![(2 : ZMod p)⁻¹ * (z.2 : ZMod p), 48 * (z.1 : ZMod p)] with w483633
  set N := w808351 J with hN
  set Q := w796482 J with w880091
  have w046396 : w114254 p A B = Z.image w569478 := rfl
  have w333658 : ∀ z ∈ Z, w569478 z = 0 → z = 0 := by
    intro z hz h
    simp only [w512847, Finset.mem_product, Finset.mem_Icc] at hz
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp [w483633, w310665, h2] at e0 e1
    have d1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 e1
    have d2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 e0
    have a1 : z.1 = 0 := Int.eq_zero_of_abs_lt_dvd d1 (by rw [abs_lt]; constructor <;> omega)
    have a2 : z.2 = 0 := Int.eq_zero_of_abs_lt_dvd d2 (by rw [abs_lt]; constructor <;> omega)
    exact Prod.ext a1 a2
  have w715335 : ∀ z : ℤ × ℤ, Q ![(z.1 : ZMod p), (z.2 : ZMod p)] = w323988 J (w569478 z) := fun z =>
    w827041 J _ _
  have hQ : Q.Anisotropic := by
    intro x hx
    have hx' : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx', w880091, w827041] at hx
    have h0 := w825156 w513829 hx
    have c0 := congrFun h0 0
    have c1 := congrFun h0 1
    simp [w310665, h2] at c0 c1
    ext i; fin_cases i <;> simp [c0, c1]
  have w586911 : ∀ g : SL(2, ZMod p), ((w114254 p A B).filter fun v => g.1 *ᵥ v ∈ w114254 p A B).card ≤
      ∑ z ∈ Z, ∑ z' ∈ Z, if g.1 *ᵥ w569478 z = w569478 z' then 1 else 0 := by
    intro g
    rw [w046396, Finset.filter_image]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs with h
    · obtain ⟨z', hz', e⟩ := Finset.mem_image.1 h
      refine le_trans ?_ (Finset.single_le_sum (f := fun z' => if g.1 *ᵥ w569478 z = w569478 z' then 1 else 0)
        (fun _ _ => Nat.zero_le _) hz')
      simp [e]
    · exact Nat.zero_le _
  set E : ℤˣ → ℕ := fun s => ((Z ×ˢ Z).filter fun w => Q ![(w.1.1 : ZMod p), (w.1.2 : ZMod p)] =
    ((s : ℤ) : ZMod p) * Q ![(w.2.1 : ZMod p), (w.2.2 : ZMod p)]).card with w730890
  have step3 : ∀ z ∈ Z, ∀ z' ∈ Z, (N.filter fun g => g.1 *ᵥ w569478 z = w569478 z').card ≤
      (if z = 0 ∧ z' = 0 then N.card else 0) +
      2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] = (((1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)]
        then 1 else 0) +
      2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] = (((-1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)]
        then 1 else 0) := by
    intro z hz z' hz'
    by_cases h0 : z = 0
    · have w961853 : w569478 z = 0 := by subst h0; ext i; fin_cases i <;> simp [w483633]
      by_cases w918091 : z' = 0
      · subst h0 w918091
        have : (N.filter fun g =>         g.1 *ᵥ w569478 0 = w569478 0).card ≤ N.card := Finset.card_filter_le _ _
        simp only [and_self, ↓reduceIte]
        omega
      · have hv' : w569478 z' ≠ 0 := fun  h => w918091 (w333658 z' hz' h)
        have : (N.filter fun g =>         g.1 *ᵥ w569478 z = w569478 z') = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro g _
          rw [w961853, mulVec_zero]
          exact fun h => hv' h.symm
        rw [this, Finset.card_empty]
        exact Nat.zero_le _
    · have w573381 : w569478 z ≠ 0 := fun h => h0 (w333658 z hz h)
      by_cases w713276 : (N.filter fun g => g.1 *ᵥ w569478 z = w569478 z').Nonempty
      · obtain ⟨g, hg⟩ := w713276
        rw [Finset.mem_filter] at hg
        have key := w675763 hg.1 (w569478 z)
        rw [hg.2] at key
        have hc : (N.filter fun g => g.1 *ᵥ w569478 z = w569478 z').card ≤ 2 := w280849 w513829 w573381 (w569478 z')
        rcases key with k | k
        · have : Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
              (((1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] := by
            rw [w715335, w715335, k]; simp
          simp only [this, ↓reduceIte]
          omega
        · have : Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
              (((-1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] := by
            rw [w715335, w715335, k]; simp
          simp only [this, ↓reduceIte]
          omega
      · rw [Finset.not_nonempty_iff_eq_empty.1 w713276, Finset.card_empty]
        exact Nat.zero_le _
  have w579418 : (0 : ℤ × ℤ) ∈ Z := by simp [w512847]
  have hsum : (∑ g ∈ N, ((w114254 p A B).filter fun v => g.1 *ᵥ v ∈ w114254 p A B).card) ≤
      N.card + 2 * E 1 + 2 * E (-1) := by
    calc (∑ g ∈ N, ((w114254 p A B).filter fun v => g.1 *ᵥ v ∈ w114254 p A B).card)
        ≤ ∑ g ∈ N, ∑ z ∈ Z, ∑ z' ∈ Z, if g.1 *ᵥ w569478 z = w569478 z' then 1 else 0 :=
          Finset.sum_le_sum fun g _ => w586911 g
      _ = ∑ z ∈ Z, ∑ z' ∈ Z, (N.filter fun g => g.1 *ᵥ w569478 z = w569478 z').card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z' _ => ?_
          rw [Finset.card_filter]
      _ ≤ ∑ z ∈ Z, ∑ z' ∈ Z, ((if z = 0 ∧ z' = 0 then N.card else 0) +
          2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
            (((1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] then 1 else 0) +
          2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
            (((-1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] then 1 else 0)) :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun z' hz' => step3 z hz z' hz'
      _ = N.card + 2 * E 1 + 2 * E (-1) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, w730890, Finset.card_filter,
            Finset.sum_product]
          congr 2
          simp [ite_and, Finset.sum_ite_eq', w579418]
  have e1 := hE p Q A B 1 hQ hA hAB hB
  have e2 := hE p Q A B (-1) hQ hA hAB hB
  have w291209 : (N.card : ℝ) ≤ 4 * p := by exact_mod_cast w508284 w513829
  have hcast : ((∑ g ∈ N, ((w114254 p A B).filter fun v => g.1 *ᵥ v ∈ w114254 p A B).card : ℕ) : ℝ) ≤
      (N.card : ℝ) + 2 * (E 1 : ℝ) + 2 * (E (-1) : ℝ) := by exact_mod_cast hsum
  simp only [w730890] at hcast
  linarith


private theorem w806928 (φ : ZMod p → ℂ) (a b : ZMod p) : ‖w320466 φ a b‖ ≤ w248526 φ := by
  unfold w320466 w248526
  calc ‖∑ x, φ (x + a) * (starRingEnd ℂ) (φ x) * w341795 (-(2 * x + a) * b)‖
      ≤ ∑ x, ‖φ (x + a) * (starRingEnd ℂ) (φ x) * w341795 (-(2 * x + a) * b)‖ := norm_sum_le _ _
    _ ≤ ∑ x, (‖φ (x + a)‖ ^ 2 + ‖φ x‖ ^ 2) / 2 := by
        gcongr with x
        rw [norm_mul, norm_mul, Complex.norm_conj, w341795, AddChar.norm_apply, mul_one]
        nlinarith [sq_nonneg (‖φ (x + a)‖ - ‖φ x‖)]
    _ = ∑ x, ‖φ x‖ ^ 2 := by
        have hshift := Equiv.sum_comp (Equiv.addRight a) (fun x => ‖φ x‖ ^ 2)
        simp only [Equiv.coe_addRight] at hshift
        rw [← Finset.sum_div, Finset.sum_add_distrib, hshift]
        ring

private theorem w306477 {v : Fin 2 → ZMod p} {α β : ℝ} {a' b' : ℤ}
    (h1 : v 1 = 48 * (a' : ZMod p)) (h0 : 2 * v 0 = (b' : ZMod p)) (ha : |(a' : ℝ)| ≤ α)
    (hb : |(b' : ℝ)| ≤ β) (hp2 : (2 : ZMod p) ≠ 0) : v ∈ w114254 p ⌊α⌋₊ ⌊β⌋₊ := by
  have key : ∀ (z : ℤ) (r : ℝ), |(z : ℝ)| ≤ r → z ∈ Finset.Icc (-(⌊r⌋₊ : ℤ)) ⌊r⌋₊ := by
    intro z r hz
    have hle : z.natAbs ≤ ⌊r⌋₊ := Nat.le_floor (by rw [Nat.cast_natAbs, Int.cast_abs]; exact hz)
    have habs : |z| ≤ (⌊r⌋₊ : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hle
    exact Finset.mem_Icc.2 (abs_le.1 habs)
  unfold w114254
  rw [Finset.mem_image]
  refine ⟨(a', b'), Finset.mem_product.2 ⟨key _ _ ha, key _ _ hb⟩, ?_⟩
  funext i
  fin_cases i
  · simp [← h0, hp2]
  · simp [h1]

private def w627548 (m : ℕ) : ℕ := 2 ^ m

private theorem w500553 (m : ℕ) (h : 3 ≤ m) : 5 ≤ w627548 m :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem w035909 {p : ℕ} (hp : w336002 ≤ p) : 5 ≤ p :=
  (w500553 (2 ^ 160) (by norm_num)).trans hp

theorem w827184 (hW : w170134) (hU : w412508) (hp : w336002 ≤ p)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : w106290 ρ) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (hy : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)) (d d' : ZMod 48) (g : SL(2, ZMod p)) :
    p * ‖star (fun x : ZMod p => w558251 d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => w558251 d τ x)‖ ^ 2 ≤
      w248526 (fun x : ZMod p => w558251 d τ x) * w248526 (fun x : ZMod p => w558251 d' τ x) *
        (2 * (p : ℝ) ^ 2 / (p : ℝ) ^ 9 + ((w114254 p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).filter
          fun v => g.1 *ᵥ v ∈ w114254 p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).card) := by
  set t : ZMod p → ℂ := fun x => w558251 d τ x with ht
  set t' : ZMod p → ℂ := fun x => w558251 d' τ x with ht'
  set w279451 := w114254 p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊ with hbx
  have hprime : p.Prime := Fact.out
  have w729210 : 5 ≤ p := w035909 hp
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 h')
    omega
  have hP : (1 : ℝ) ≤ (p : ℝ) ^ 9 := one_le_pow₀ (by exact_mod_cast hprime.one_lt.le)
  have w453922 := hW p ρ w729210 hρ g t t'
  have w563258 := (hU p d τ hp hτ).2 hy
  have w761147 := (hU p d' τ hp hτ).2 hy
  refine w453922.trans ?_
  have hs : 0 ≤ w248526 t := Finset.sum_nonneg fun _ _ => by positivity
  have hs' : 0 ≤ w248526 t' := Finset.sum_nonneg fun _ _ => by positivity
  have hss : 0 ≤ w248526 t * w248526 t' := mul_nonneg hs hs'
  have hinv : 0 ≤ 1 / (p : ℝ) ^ 9 := by positivity
  have term : ∀ v : Fin 2 → ZMod p, ‖w320466 t (v 1) (v 0)‖ * ‖w320466 t' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤
      w248526 t * w248526 t' * (2 * (1 / (p : ℝ) ^ 9) + if v ∈ w279451.filter (fun v => g.1 *ᵥ v ∈ w279451) then 1 else 0) := by
    intro v
    have w966046 : 0 ≤ ‖w320466 t (v 1) (v 0)‖ := norm_nonneg _
    have w597482 : 0 ≤ ‖w320466 t' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ := norm_nonneg _
    have hXs := w806928 t (v 1) (v 0)
    have w502759 := w806928 t' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)
    have hi : (0 : ℝ) ≤ if v ∈ w279451.filter (fun v => g.1 *ᵥ v ∈ w279451) then 1 else 0 := by
      split_ifs <;> norm_num
    have small : w248526 t * w248526 t' * (1 / (p : ℝ) ^ 9) ≤
        w248526 t * w248526 t' * (2 * (1 / (p : ℝ) ^ 9) + if v ∈ w279451.filter (fun v => g.1 *ᵥ v ∈ w279451) then 1 else 0) :=
      mul_le_mul_of_nonneg_left (by linarith) hss
    rcases w563258 (v 1) (v 0) with hX | ⟨a', b', h1, h0, ha, hb⟩
    · refine le_trans ?_ small
      calc _ ≤ w248526 t / (p : ℝ) ^ 9 * w248526 t' := mul_le_mul hX w502759 w597482 (by positivity)
        _ = _ := by ring
    rcases w761147 ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0) with hY | ⟨a'', b'', w860464, w918091, ha', hb'⟩
    · refine le_trans ?_ small
      calc _ ≤ w248526 t * (w248526 t' / (p : ℝ) ^ 9) := mul_le_mul hXs hY w597482 hs
        _ = _ := by ring
    have w573381 : v ∈ w279451 := w306477 h1 h0 ha hb hp2
    have w247319 : g.1 *ᵥ v ∈ w279451 := w306477 w860464 w918091 ha' hb' hp2
    simp only [Finset.mem_filter, w573381, w247319, and_self, ↓reduceIte]
    calc _ ≤ w248526 t * w248526 t' := mul_le_mul hXs w502759 w597482 hs
      _ ≤ _ := le_mul_of_one_le_right hss (by linarith)
  calc _ ≤ ∑ v : Fin 2 → ZMod p, w248526 t * w248526 t' *
        (2 * (1 / (p : ℝ) ^ 9) + if v ∈ w279451.filter (fun v => g.1 *ᵥ v ∈ w279451) then 1 else 0) :=
        Finset.sum_le_sum fun v _ => term v
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, ZMod.card, Fintype.card_fin, Finset.sum_boole]
        congr 1
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        ring


end w332686

end w352182

end w387988
