module
public import P.M71635
public import P.M84691

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {w090870 w320258 : ℕ → ℝ} {q : ℚ}

lemma w320343 (t : ZMod p) : w383697 t ≠ 0 := by
  intro h
  have := congrFun (congrFun h 1) 1
  simp [w383697] at this

private lemma w221564 (t : ZMod p) : (w383697 t).det = t := by
  simp [w383697, Matrix.det_fin_two]

private lemma w207588 (k t : ZMod p) : w624301 (k • w383697 t) (w383697 t) = 2 * k * t := by
  rw [w624301, Matrix.trace_fin_two]
  simp [w383697, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma w076274 (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0)
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (hX : X ≠ 0) (hk : ∃ k : ZMod p, X = k • w383697 t) :
    w624301 X (w383697 t) ≠ 0 := by
  obtain ⟨k, rfl⟩ := hk
  have w532320 : k ≠ 0 := by
    rintro rfl
    exact hX (zero_smul _ _)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  rw [w207588]
  exact mul_ne_zero (mul_ne_zero h2 w532320) ht

private lemma w221916 {t k : ZMod p} (ht : t ≠ 0)
    (h : (k • w383697 t).det = 0) : k = 0 := by
  rw [Matrix.det_smul, w221564, Fintype.card_fin] at h
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp h).resolve_right ht)

private lemma w748610 {i n : ℕ} (h : i / 3 = n) : w816173 i = n + 1 := by
  unfold w816173
  omega

private lemma w065087 (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) {i j : ℕ}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (hi : w499150 (w383697 t) i X)
    (hj : w499150 (w383697 t) j X) : i % 3 = j % 3 := by
  obtain ⟨-, hi⟩ := hi
  obtain ⟨-, hj⟩ := hj
  rcases hi with ⟨w869122, hX, w911548⟩ | ⟨w869122, hX, hk⟩ | ⟨w869122, hX⟩ <;>
  rcases hj with ⟨w300777, hY, w373938⟩ | ⟨w300777, hY, hk'⟩ | ⟨w300777, hY⟩ <;>
  first
  | omega
  | exact absurd w911548 (w076274 hp ht hX hk')
  | exact absurd w373938 (w076274 hp ht hY hk)
  | exact absurd hY hX
  | exact absurd hX hY

private lemma w537660 (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) {i : ℕ}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : w499150 (w383697 t) i X) :
    w797635 w090870 w320258 (w383697 t) X (w816173 i) = w606159 w090870 w320258 i := by
  obtain ⟨-, h⟩ := h
  unfold w797635 w606159
  rcases h with ⟨hi, hX, w911548⟩ | ⟨hi, hX, hk⟩ | ⟨hi, rfl⟩
  · have hk : ¬ ∃ k : ZMod p, X = k • w383697 t := fun hk => w076274 hp ht hX hk w911548
    rw [ite_eq_left w911548, ite_eq_right hk, ite_eq_right (by omega), ite_eq_left hi]
  · rw [ite_eq_right (w076274 hp ht hX hk), ite_eq_left hk, ite_eq_left hi, ite_eq_right (by omega)]
  · have hk : ∃ k : ZMod p, (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = k • w383697 t :=
      ⟨0, (zero_smul _ _).symm⟩
    have w911548 : w624301 (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) (w383697 t) = 0 := by simp [w624301]
    rw [ite_eq_left w911548, ite_eq_left hk, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma w555637 {lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ}
    (w605702 : ∀ P ∈ w431246 p ⊔ w367238 p, lam P = 0) {m : ℕ}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : (m : ZMod p) ≠ X.det) :
    lam (Finsupp.single (m, X) 1) = 0 :=
  w605702 _ (Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨m, X, h, rfl⟩)))

theorem w244361 (hp : p ≠ 2)
    (w637352 : ∀ lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ, (∀ P ∈ w431246 p ⊔ w367238 p, lam P = 0) →
      ∃ G, w427299 G (w006719 lam))
    {t : ZMod p} (ht : t ≠ 0) (hw : w707149 (w383697 t) w090870 w320258) (hO : w090870 0 = 1) (hq : w320258 0 = q)
    (f : Module.Dual ℚ (w613433 p)) :
    HasSum (fun i => w606159 w090870 w320258 i *
        (f (Submodule.Quotient.mk (w753086 (w383697 t) i)) : ℝ))
      (-(f (Submodule.Quotient.mk (w641840 q (w383697 t))) : ℝ)) := by
  classical
  obtain ⟨lam, w798104⟩ : ∃ lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ,
      ∀ P, lam P = f (Submodule.Quotient.mk P) :=
    ⟨f ∘ₗ (w431246 p ⊔ w367238 p).mkQ, fun _ => rfl⟩
  have w605702 : ∀ P ∈ w431246 p ⊔ w367238 p, lam P = 0 := fun P hP => by
    rw [w798104, (Submodule.Quotient.mk_eq_zero (w431246 p ⊔ w367238 p)).mpr hP, map_zero]
  obtain ⟨G, hG⟩ := w637352 lam w605702
  have hrel := hw G _ hG
  let a : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) → ℝ := fun w125775 =>
    w797635 w090870 w320258 (w383697 t) w125775.2 w125775.1 * (lam (Finsupp.single w125775 1) : ℝ)
  have ha : HasSum a 0 := by
    rw [← Complex.hasSum_ofReal]
    convert hrel using 1
    · funext w125775
      simp [a, w006719]
  have hb : HasSum (fun w125775 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if w125775.1 = 0 then a w125775 else 0)
      (∑ X, a (0, X)) := by
    have hfin : HasSum (fun w125775 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if w125775.1 = 0 then a w125775 else 0)
        (∑ w125775 ∈ {0} ×ˢ (Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
          if w125775.1 = 0 then a w125775 else 0) := by
      refine hasSum_sum_of_ne_finset_zero fun w125775 w290392 => ?_
      obtain ⟨m, X⟩ := w125775
      have hm : m ≠ 0 := by
        rintro rfl
        simp at w290392
      simp [hm]
    convert hfin using 1
    rw [Finset.sum_product, Finset.sum_singleton]
    simp
  have ha' : HasSum (fun w125775 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if w125775.1 = 0 then 0 else a w125775)
      (0 - ∑ X, a (0, X)) := by
    convert ha.sub hb using 1
    funext w125775
    split_ifs <;> simp
  let S : Set (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p)) := {q | w499150 (w383697 t) q.1 q.2}
  let e : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) → ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) :=
    fun q => (w816173 q.1, q.2)
  have hinj : Function.Injective (e ∘ ((↑) : S → ℕ × Matrix (Fin 2) (Fin 2) (ZMod p))) := by
    rintro ⟨⟨i, X⟩, hi⟩ ⟨⟨j, Y⟩, hj⟩ h
    simp only [Function.comp_apply, e, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have h3 := w065087 hp ht hi hj
    unfold w816173 at h1
    have hij : i = j := by omega
    subst hij
    rfl
  have hrange : ∀ x ∉ Set.range (e ∘ ((↑) : S → ℕ × Matrix (Fin 2) (Fin 2) (ZMod p))),
      (fun w125775 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if w125775.1 = 0 then 0 else a w125775) x = 0 := by
    rintro ⟨m, X⟩ hx
    dsimp only
    split_ifs with hm
    · rfl
    by_contra w713276
    apply hx
    have w557112 : X.det = (m : ZMod p) := by
      by_contra hd
      apply w713276
      simp [a, w555637 w605702 (Ne.symm hd)]
    have hw : w624301 X (w383697 t) = 0 ∨ ∃ k : ZMod p, X = k • w383697 t := by
      by_contra hw
      rw [not_or] at hw
      apply w713276
      simp only [a, w797635, ite_eq_right hw.1, ite_eq_right hw.2]
      simp
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hsub : ∀ s < 3, w816173 (3 * n + s) = n + 1 := fun s hs =>
      w748610 (by omega)
    by_cases w966046 : X = 0
    · refine ⟨⟨(3 * n + 2, X), ?_⟩, ?_⟩
      · exact ⟨by rw [hsub 2 (by norm_num), w557112], Or.inr (Or.inr ⟨by omega, w966046⟩)⟩
      · simp only [Function.comp_apply, e, hsub 2 (by norm_num)]
    rcases hw with w911548 | hk
    · refine ⟨⟨(3 * n + 0, X), ?_⟩, ?_⟩
      · exact ⟨by rw [hsub 0 (by norm_num), w557112], Or.inl ⟨by omega, w966046, w911548⟩⟩
      · simp only [Function.comp_apply, e, hsub 0 (by norm_num)]
    · refine ⟨⟨(3 * n + 1, X), ?_⟩, ?_⟩
      · exact ⟨by rw [hsub 1 (by norm_num), w557112], Or.inr (Or.inl ⟨by omega, w966046, hk⟩)⟩
      · simp only [Function.comp_apply, e, hsub 1 (by norm_num)]
  have hc : HasSum (S.indicator ((fun w125775 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) =>
      if w125775.1 = 0 then 0 else a w125775) ∘ e)) (0 - ∑ X, a (0, X)) := by
    rw [← hasSum_subtype_iff_indicator]
    exact (hinj.hasSum_iff hrange).mpr ha'
  have w423081 := hc.prod_fiberwise fun i => hasSum_fintype _
  convert w423081 using 1
  · funext i
    rw [← w798104]
    simp only [w753086, map_sum, Rat.cast_sum, Finset.mul_sum, Finset.sum_filter, apply_ite lam,
      map_zero, apply_ite ((↑) : ℚ → ℝ), Rat.cast_zero, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [Set.indicator_apply, Function.comp_apply, S, e, Set.mem_ofPred_eq]
    split_ifs with hX hm
    · simp [w816173] at hm
    · simp only [a]
      rw [w537660 hp ht hX]
    · rfl
  · rw [← w798104, zero_sub, neg_inj]
    simp only [w641840, map_add, map_sum, Rat.cast_add, Rat.cast_sum, Finset.sum_filter,
      apply_ite lam, map_zero, apply_ite ((↑) : ℚ → ℝ), Rat.cast_zero, map_smul, smul_eq_mul,
      Rat.cast_mul]
    have h0 : (q : ℝ) * ((lam (Finsupp.single (0, 0) 1) : ℚ) : ℝ) =
        ∑ X : Matrix (Fin 2) (Fin 2) (ZMod p),
          if X = 0 then (q : ℝ) * ((lam (Finsupp.single (0, X) 1) : ℚ) : ℝ) else 0 := by
      simp
    rw [h0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [a]
    by_cases hd : X.det = 0
    · have hmul : (∃ k : ZMod p, X = k • w383697 t) ↔ X = 0 := by
        constructor
        · rintro ⟨k, rfl⟩
          rw [w221916 ht hd, zero_smul]
        · intro h
          exact ⟨0, by rw [h, zero_smul]⟩
      simp only [w797635, hmul, hd, true_and, hO, hq]
      split_ifs <;> ring
    · have hl : lam (Finsupp.single (0, X) 1) = 0 :=
        w555637 w605702 (by rw [Nat.cast_zero]; exact Ne.symm hd)
      have hX : X ≠ 0 := by
        rintro rfl
        simp at hd
      simp [hl, hd, hX]

end w387988
