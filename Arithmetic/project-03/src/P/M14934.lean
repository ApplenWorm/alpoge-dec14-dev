module
public import P.M50044

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open Polynomial

private lemma w628427 (x : ℂ) : (1 : ℝ) ≤ max 1 ‖x‖ := le_max_left _ _

private lemma w133483 (x β : ℂ) : ‖x - β‖ ≤ 2 * max 1 ‖x‖ * max 1 ‖β‖ := by
  have h1 : ‖x - β‖ ≤ ‖x‖ + ‖β‖ := norm_sub_le x β
  have hx : ‖x‖ ≤ max 1 ‖x‖ := le_max_right _ _
  have hb : ‖β‖ ≤ max 1 ‖β‖ := le_max_right _ _
  have hx1 := w628427 x
  have hb1 := w628427 β
  nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hb1)]

private lemma w826180 (t : Multiset ℂ) (x : ℂ) :
    ‖(t.map fun β => x - β).prod‖ = (t.map fun β => ‖x - β‖).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons β t ih => simp [norm_mul, ih]

private lemma w136005 (t : Multiset ℂ) : 0 ≤ (t.map fun β => max 1 ‖β‖).prod :=
  Multiset.prod_nonneg fun _ hy => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hy
    exact zero_le_one.trans (w628427 z)

private lemma w656182 (t : Multiset ℂ) (x : ℂ) : 0 ≤ (t.map fun β => ‖x - β‖).prod :=
  Multiset.prod_nonneg fun _ hy => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hy
    exact norm_nonneg _

private lemma w295460 (t : Multiset ℂ) (x : ℂ) :
    (t.map fun β => ‖x - β‖).prod ≤
      2 ^ Multiset.card t * max 1 ‖x‖ ^ Multiset.card t * (t.map fun β => max 1 ‖β‖).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons β t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have h2 : 0 ≤ 2 * max 1 ‖x‖ * max 1 ‖β‖ := by
      have := w628427 x; have := w628427 β; positivity
    calc ‖x - β‖ * (t.map fun β => ‖x - β‖).prod
        ≤ (2 * max 1 ‖x‖ * max 1 ‖β‖) * (2 ^ Multiset.card t * max 1 ‖x‖ ^ Multiset.card t *
            (t.map fun β => max 1 ‖β‖).prod) :=
          mul_le_mul (w133483 x β) ih (w656182 t x) h2
      _ = _ := by ring

private lemma w474803 (t : Multiset ℂ) (x : ℂ) {b : ℂ} (hb : b ∈ t) :
    (t.map fun β => ‖x - β‖).prod ≤
      ‖x - b‖ * (2 ^ Multiset.card t * max 1 ‖x‖ ^ Multiset.card t *
        (t.map fun β => max 1 ‖β‖).prod) := by
  rw [← Multiset.cons_erase hb]
  simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h := w295460 (t.erase b) x
  have hx := w628427 x
  have hb1 := w628427 b
  have hP := w136005 (t.erase b)
  calc _ ≤ _ := h
    _ ≤ 2 ^ (Multiset.card (t.erase b) + 1) * max 1 ‖x‖ ^ (Multiset.card (t.erase b) + 1) *
        (max 1 ‖b‖ * ((t.erase b).map fun β => max 1 ‖β‖).prod) := by
      gcongr
      all_goals first
        | exact one_le_two
        | exact Nat.le_succ _
        | exact hx
        | exact le_mul_of_one_le_left hP hb1

private lemma w382490 (p : ℂ[X]) (x : ℂ) :
    p.eval x = p.leadingCoeff * (p.roots.map fun β => x - β).prod :=
  (IsAlgClosed.splits p).eval_eq_prod_roots x

private lemma w644810 (p : ℂ[X]) (x : ℂ) :
    ‖p.eval x‖ ≤ 2 ^ Multiset.card p.roots * max 1 ‖x‖ ^ Multiset.card p.roots * p.mahlerMeasure := by
  rw [w382490, norm_mul, w826180, mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  calc _ ≤ ‖p.leadingCoeff‖ * (2 ^ Multiset.card p.roots * max 1 ‖x‖ ^ Multiset.card p.roots *
        (p.roots.map fun β => max 1 ‖β‖).prod) :=
      mul_le_mul_of_nonneg_left (w295460 _ _) (norm_nonneg _)
    _ = _ := by ring

private lemma w430696 (p : ℂ[X]) (x : ℂ) {b : ℂ} (hb : b ∈ p.roots) :
    ‖p.eval x‖ ≤ ‖x - b‖ *
      (2 ^ Multiset.card p.roots * max 1 ‖x‖ ^ Multiset.card p.roots * p.mahlerMeasure) := by
  rw [w382490, norm_mul, w826180, mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  calc _ ≤ ‖p.leadingCoeff‖ * (‖x - b‖ * (2 ^ Multiset.card p.roots * max 1 ‖x‖ ^ Multiset.card p.roots *
        (p.roots.map fun β => max 1 ‖β‖).prod)) :=
      mul_le_mul_of_nonneg_left (w474803 _ _ hb) (norm_nonneg _)
    _ = _ := by ring

private lemma w298166 (p : ℂ[X]) {α : ℂ} (hα : α ∈ p.roots) :
    (derivative p).eval α = p.leadingCoeff * ((p.roots.erase α).map fun β => α - β).prod := by
  classical
  conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
  rw [derivative_C_mul, eval_mul, eval_C, eval_multiset_prod_X_sub_C_derivative hα]

private lemma w517498 (p : ℂ[X]) {α b : ℂ} (hα : α ∈ p.roots)
    (hb : b ∈ p.roots.erase α) :
    ‖(derivative p).eval α‖ ≤ ‖α - b‖ *
      (2 ^ Multiset.card p.roots * max 1 ‖α‖ ^ Multiset.card p.roots * p.mahlerMeasure) := by
  rw [w298166 p hα, norm_mul, w826180]
  have hM : ‖p.leadingCoeff‖ * ((p.roots.erase α).map fun β => max 1 ‖β‖).prod ≤ p.mahlerMeasure := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
    conv_rhs => rw [← Multiset.cons_erase hα]
    rw [Multiset.map_cons, Multiset.prod_cons]
    have := w136005 (p.roots.erase α)
    have := w628427 α
    calc _ = ‖p.leadingCoeff‖ * (1 * ((p.roots.erase α).map fun β => max 1 ‖β‖).prod) := by ring
      _ ≤ _ := by gcongr
  have hc : Multiset.card (p.roots.erase α) ≤ Multiset.card p.roots := Multiset.card_le_card (Multiset.erase_le _ _)
  have hx := w628427 α
  have hP := w136005 (p.roots.erase α)
  calc ‖p.leadingCoeff‖ * ((p.roots.erase α).map fun β => ‖α - β‖).prod
      ≤ ‖p.leadingCoeff‖ * (‖α - b‖ * (2 ^ Multiset.card (p.roots.erase α) *
          max 1 ‖α‖ ^ Multiset.card (p.roots.erase α) * ((p.roots.erase α).map fun β => max 1 ‖β‖).prod)) :=
        mul_le_mul_of_nonneg_left (w474803 _ _ hb) (norm_nonneg _)
    _ = ‖α - b‖ * (2 ^ Multiset.card (p.roots.erase α) * max 1 ‖α‖ ^ Multiset.card (p.roots.erase α) *
          (‖p.leadingCoeff‖ * ((p.roots.erase α).map fun β => max 1 ‖β‖).prod)) := by ring
    _ ≤ _ := by
      gcongr
      all_goals first
        | exact one_le_two
        | exact hx
        | exact hc
        | exact hM

private lemma w432936 (p : ℂ[X]) {α : ℂ} (hα : α ∈ p.roots) :
    ‖(derivative p).eval α‖ ≤
      2 ^ Multiset.card p.roots * max 1 ‖α‖ ^ Multiset.card p.roots * p.mahlerMeasure := by
  rw [w298166 p hα, norm_mul, w826180]
  have hM : ‖p.leadingCoeff‖ * ((p.roots.erase α).map fun β => max 1 ‖β‖).prod ≤ p.mahlerMeasure := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
    conv_rhs => rw [← Multiset.cons_erase hα]
    rw [Multiset.map_cons, Multiset.prod_cons]
    have := w136005 (p.roots.erase α)
    have := w628427 α
    calc _ = ‖p.leadingCoeff‖ * (1 * ((p.roots.erase α).map fun β => max 1 ‖β‖).prod) := by ring
      _ ≤ _ := by gcongr
  have hc : Multiset.card (p.roots.erase α) ≤ Multiset.card p.roots :=
    Multiset.card_le_card (Multiset.erase_le _ _)
  have hx := w628427 α
  calc ‖p.leadingCoeff‖ * ((p.roots.erase α).map fun β => ‖α - β‖).prod
      ≤ ‖p.leadingCoeff‖ * (2 ^ Multiset.card (p.roots.erase α) *
          max 1 ‖α‖ ^ Multiset.card (p.roots.erase α) *
          ((p.roots.erase α).map fun β => max 1 ‖β‖).prod) :=
        mul_le_mul_of_nonneg_left (w295460 _ _) (norm_nonneg _)
    _ = 2 ^ Multiset.card (p.roots.erase α) * max 1 ‖α‖ ^ Multiset.card (p.roots.erase α) *
          (‖p.leadingCoeff‖ * ((p.roots.erase α).map fun β => max 1 ‖β‖).prod) := by ring
    _ ≤ _ := by
      gcongr
      all_goals first
        | exact one_le_two
        | exact hx
        | exact hc
        | exact hM
        | exact mul_nonneg (norm_nonneg _) (w136005 _)

private lemma w941363 (s : Multiset ℂ) (h : ℂ → ℂ) :
    ‖(s.map h).prod‖ = (s.map fun α => ‖h α‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α s ih => simp [norm_mul, ih]

private lemma w111349 (s : Multiset ℂ) (c : ℝ) (n : ℕ) :
    (s.map fun α => c * max 1 ‖α‖ ^ n).prod =
      c ^ Multiset.card s * (s.map fun α => max 1 ‖α‖).prod ^ n := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih]
    ring

private lemma w866844 {s : Multiset ℂ} {a : ℂ} (ha : a ∈ s) (F G : ℂ → ℝ) (c : ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ F x) (hle : ∀ x ∈ s, F x ≤ G x) (ha' : F a ≤ c * G a) :
    (s.map F).prod ≤ c * (s.map G).prod := by
  classical
  have hr : ((s.erase a).map F).prod ≤ ((s.erase a).map G).prod :=
    Multiset.prod_map_le_prod_map₀ F G (fun x hx => h0 x (Multiset.mem_of_mem_erase hx))
      (fun x hx => hle x (Multiset.mem_of_mem_erase hx))
  have hr0 : 0 ≤ ((s.erase a).map F).prod :=
    Multiset.prod_nonneg fun _ hy => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
      exact h0 z (Multiset.mem_of_mem_erase hz)
  have hc : 0 ≤ c * G a := (h0 a ha).trans ha'
  rw [← Multiset.cons_erase ha, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons,
    Multiset.prod_cons]
  calc F a * ((s.erase a).map F).prod ≤ (c * G a) * ((s.erase a).map G).prod :=
        mul_le_mul ha' hr hr0 hc
    _ = _ := by ring

private lemma w524094 {s : Multiset ℂ} {a b : ℂ} (ha : a ∈ s) (hb : b ∈ s.erase a)
    (F G : ℂ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h0 : ∀ x ∈ s, 0 ≤ F x) (hle : ∀ x ∈ s, F x ≤ G x) (ha' : F a ≤ c * G a)
    (hb' : F b ≤ c * G b) :
    (s.map F).prod ≤ c ^ 2 * (s.map G).prod := by
  classical
  have w918091 : ∀ x ∈ s.erase a, 0 ≤ F x := fun x hx => h0 x (Multiset.mem_of_mem_erase hx)
  have hle' : ∀ x ∈ s.erase a, F x ≤ G x := fun x hx => hle x (Multiset.mem_of_mem_erase hx)
  have hr := w866844 hb F G c w918091 hle' hb'
  have w292498 : 0 ≤ G a := (h0 a ha).trans (hle a ha)
  rw [← Multiset.cons_erase ha, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons,
    Multiset.prod_cons]
  have hr0 : 0 ≤ ((s.erase a).map F).prod :=
    Multiset.prod_nonneg fun _ hy => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
      exact w918091 z hz
  calc F a * ((s.erase a).map F).prod ≤ (c * G a) * (c * ((s.erase a).map G).prod) :=
        mul_le_mul ha' hr hr0 (mul_nonneg hc w292498)
    _ = _ := by ring

private lemma w255481 (s : Multiset ℂ) (c : ℂ) (h : ℂ → ℂ) :
    (s.map fun α => c * h α).prod = c ^ Multiset.card s * (s.map h).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih]
    ring

private lemma w409561 (f g : ℤ[X]) :
    ((resultant f g : ℤ) : ℂ) = (f.map (Int.castRingHom ℂ)).leadingCoeff ^ g.natDegree *
      ((f.map (Int.castRingHom ℂ)).roots.map fun α => (g.map (Int.castRingHom ℂ)).eval α).prod := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have w137697 : ((resultant f g : ℤ) : ℂ) =
      resultant (f.map (Int.castRingHom ℂ)) (g.map (Int.castRingHom ℂ)) f.natDegree g.natDegree := by
    rw [resultant_map_map, eq_intCast]
  rw [w137697]
  set F := f.map (Int.castRingHom ℂ) with w517647
  set G := g.map (Int.castRingHom ℂ) with w281082
  have w418463 : F.natDegree = f.natDegree := natDegree_map_eq_of_injective hinj f
  have w382075 : G.natDegree = g.natDegree := natDegree_map_eq_of_injective hinj g
  set F₁ := (F.roots.map fun a => X - C a).prod with hF₁
  set G₁ := (G.roots.map fun a => X - C a).prod with hG₁
  have w826622 : F = C F.leadingCoeff * F₁ := (IsAlgClosed.splits F).eq_prod_roots
  have w415612 : G = C G.leadingCoeff * G₁ := (IsAlgClosed.splits G).eq_prod_roots
  have hcF : Multiset.card F.roots = f.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, w418463]
  have w344235 : Multiset.card G.roots = g.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, w382075]
  have w113852 : F₁.natDegree = f.natDegree := by
    rw [hF₁, natDegree_multiset_prod_X_sub_C_eq_card, hcF]
  have w933161 : G₁.natDegree = g.natDegree := by
    rw [hG₁, natDegree_multiset_prod_X_sub_C_eq_card, w344235]
  have h1 : resultant F G f.natDegree g.natDegree =
      F.leadingCoeff ^ g.natDegree * G.leadingCoeff ^ f.natDegree *
        resultant F₁ G₁ f.natDegree g.natDegree := by
    conv_lhs => rw [w826622, w415612]
    rw [resultant_C_mul_left, resultant_C_mul_right]
    ring
  have h2 : resultant F₁ G₁ f.natDegree g.natDegree =
      ((F.roots ×ˢ G.roots).map fun w842588 => w842588.1 - w842588.2).prod := by
    have := resultant_eq_prod_roots_sub F₁ G₁ (monic_multisetProd_X_sub_C _)
      (monic_multisetProd_X_sub_C _) (IsAlgClosed.splits _) (IsAlgClosed.splits _)
    rwa [w113852, w933161, hF₁, hG₁, roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this
  have h3 : (F.roots.map fun α => G.eval α).prod =
      G.leadingCoeff ^ f.natDegree * (F.roots.map fun α => (G.roots.map fun β => α - β).prod).prod := by
    rw [← hcF]
    simp_rw [w382490 G]
    exact w255481 _ _ _
  rw [h1, h2, h3, Multiset.prod_map_product_eq_prod_prod]
  ring

private lemma w027131 (f g : ℤ[X])
    (hc : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))) :
    1 ≤ ‖(f.map (Int.castRingHom ℂ)).leadingCoeff‖ ^ g.natDegree *
      ((f.map (Int.castRingHom ℂ)).roots.map fun α => ‖(g.map (Int.castRingHom ℂ)).eval α‖).prod := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hR : resultant f g ≠ 0 := by
    intro h0
    have h1 := resultant_ne_zero _ _ hc
    simp only [natDegree_map_eq_of_injective hinj, resultant_map_map, h0, map_zero] at h1
    exact h1 rfl
  have h3 : (1 : ℝ) ≤ ‖((resultant f g : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hR
  rwa [w409561, norm_mul, norm_pow, w941363] at h3

private lemma w904619 {p : ℤ[X]} (hp : p ≠ 0) :
    1 ≤ (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  refine one_le_mahlerMeasure_of_one_le_norm_leadingCoeff ?_
  rw [leadingCoeff_map_of_injective Int.cast_injective, eq_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hp)

private lemma w867034 {p P : ℤ[X]} (hP : P ≠ 0) (h : p ∣ P) :
    (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  obtain ⟨q, rfl⟩ := h
  have hq : q ≠ 0 := right_ne_zero_of_mul hP
  rw [Polynomial.map_mul, mahlerMeasure_mul]
  exact le_mul_of_one_le_right (mahlerMeasure_nonneg _) (w904619 hq)

private lemma w497145 {f : ℤ[X]} (hf : f ≠ 0) {a : ℂ} (ha : aeval a f = 0) :
    a ∈ (f.map (Int.castRingHom ℂ)).roots := by
  rw [mem_roots ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr hf), IsRoot.def, eval_map,
    ← algebraMap_int_eq, ← aeval_def]
  exact ha

private lemma w494440 {P : ℤ[X]} (hP : P ≠ 0) {a : ℂ} (ha : aeval a P = 0) :
    ∃ f ∈ UniqueFactorizationMonoid.normalizedFactors P, aeval a f = 0 := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hP
  rw [← hu, map_mul, map_multiset_prod] at ha
  rcases mul_eq_zero.mp ha with h | h
  · obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h)
    exact ⟨x, hx, hx0⟩
  · exact absurd h (u.isUnit.map (aeval a)).ne_zero

private lemma w806444 {f : ℤ[X]} (hf : f ≠ 0) {a : ℂ} (ha : aeval a f = 0) :
    f.natDegree ≠ 0 := by
  intro h
  rw [eq_C_of_natDegree_eq_zero h, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at ha
  exact hf (by rw [eq_C_of_natDegree_eq_zero h, ha, C_0])

private lemma w787069 {f : ℤ[X]} (hf : Irreducible f) (hd : f.natDegree ≠ 0) :
    f.IsPrimitive := by
  intro r ⟨q, hq⟩
  rcases hf.isUnit_or_isUnit hq with h | h
  · exact isUnit_C.mp h
  · exfalso
    have h1 := natDegree_C_mul_le r q
    rw [natDegree_eq_zero_of_isUnit h, ← hq] at h1
    exact hd (Nat.le_zero.mp h1)

private lemma w147763 {P f g : ℤ[X]}
    (hf : f ∈ UniqueFactorizationMonoid.normalizedFactors P)
    (hg : g ∈ UniqueFactorizationMonoid.normalizedFactors P) (hfp : f.IsPrimitive) (w713276 : f ≠ g)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) := by
  refine (Irreducible.coprime_iff_not_dvd hirr).mpr fun hd => w713276 ?_
  have h1 : f ∣ g := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast f g hfp).mpr hd
  exact ((UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf).associated_of_dvd
    (UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg) h1).eq_of_normalized
    (UniqueFactorizationMonoid.normalize_normalized_factor f hf)
    (UniqueFactorizationMonoid.normalize_normalized_factor g hg)

private lemma w402749 {D M : ℝ} (hD : 0 ≤ D) (hM : 1 ≤ M) (k j : ℕ) (hj : 1 ≤ j)
    (h : 1 ≤ D ^ j * 2 ^ (k ^ 2) * M ^ (j * k)) :
    Real.exp (-((k : ℝ) * (k + 2))) * M ^ (-(k : ℝ)) ≤ D := by
  have w646646 : 0 < M := lt_of_lt_of_le one_pos hM
  have w536345 : 0 < M ^ k := pow_pos w646646 k
  have hMk : M ^ (-(k : ℝ)) = (M ^ k)⁻¹ := by rw [Real.rpow_neg w646646.le, Real.rpow_natCast]
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2 : (2 : ℝ) ^ (k ^ 2) ≤ Real.exp ((k : ℝ) * (k + 2)) := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    calc (2 : ℝ) ^ (k ^ 2) ≤ Real.exp 1 ^ (k ^ 2) := pow_le_pow_left₀ zero_le_two he _
      _ = Real.exp (((k ^ 2 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 (k ^ 2)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; nlinarith)
  set e := Real.exp (-((k : ℝ) * (k + 2))) with he
  have he0 : 0 ≤ e := Real.exp_nonneg _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have w441559 : e * 2 ^ (k ^ 2) ≤ 1 := by
    calc e * 2 ^ (k ^ 2) ≤ e * Real.exp ((k : ℝ) * (k + 2)) := mul_le_mul_of_nonneg_left h2 he0
      _ = 1 := by rw [he, ← Real.exp_add]; simp
  have w977828 : e ^ j ≤ e := pow_le_of_le_one he0 he1 (by omega)
  set T := e * M ^ (-(k : ℝ)) with hT
  have w404670 : 0 ≤ T := mul_nonneg he0 (by rw [hMk]; positivity)
  have hQ : 0 < (2 : ℝ) ^ (k ^ 2) * M ^ (j * k) := by positivity
  have w691808 : M ^ (j * k) = (M ^ k) ^ j := by rw [mul_comm, pow_mul]
  have w082438 : T ^ j * ((2 : ℝ) ^ (k ^ 2) * M ^ (j * k)) ≤ 1 := by
    have hX : (M ^ k) ^ j ≠ 0 := by positivity
    calc T ^ j * ((2 : ℝ) ^ (k ^ 2) * M ^ (j * k))
        = e ^ j * 2 ^ (k ^ 2) * (((M ^ k) ^ j)⁻¹ * (M ^ k) ^ j) := by
          rw [hT, hMk, w691808, mul_pow, inv_pow]; ring
      _ = e ^ j * 2 ^ (k ^ 2) := by rw [inv_mul_cancel₀ hX, mul_one]
      _ ≤ e * 2 ^ (k ^ 2) := by gcongr
      _ ≤ 1 := w441559
  have w039027 : T ^ j ≤ D ^ j := by
    refine le_of_mul_le_mul_right ?_ hQ
    calc T ^ j * ((2 : ℝ) ^ (k ^ 2) * M ^ (j * k)) ≤ 1 := w082438
      _ ≤ D ^ j * 2 ^ (k ^ 2) * M ^ (j * k) := h
      _ = D ^ j * ((2 : ℝ) ^ (k ^ 2) * M ^ (j * k)) := by ring
  exact (pow_le_pow_iff_left₀ w404670 hD (by omega)).mp w039027

theorem w664691 : w213007 := by
  classical
  intro k P hP hk a b ha hb hab
  have w432594 := w904619 hP
  obtain ⟨f, hfP, w741467⟩ := w494440 hP ha
  obtain ⟨g, w220496, hgb⟩ := w494440 hP hb
  have hfi := UniqueFactorizationMonoid.irreducible_of_normalized_factor f hfP
  have hgi := UniqueFactorizationMonoid.irreducible_of_normalized_factor g w220496
  have w029106 : f ≠ 0 := hfi.ne_zero
  have hg0 : g ≠ 0 := hgi.ne_zero
  have hfd := w806444 w029106 w741467
  have hfp := w787069 hfi hfd
  have hfq := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfp).mp hfi
  have haF := w497145 w029106 w741467
  have hMf := w904619 w029106
  have w320442 : 0 ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure := zero_le_one.trans hMf
  have w896566 : 0 ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := zero_le_one.trans w432594
  have hcF : Multiset.card (f.map (Int.castRingHom ℂ)).roots = f.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map_eq_of_injective Int.cast_injective]
  have hlc : ‖(f.map (Int.castRingHom ℂ)).leadingCoeff‖ *
      ((f.map (Int.castRingHom ℂ)).roots.map fun α => max 1 ‖α‖).prod =
        (f.map (Int.castRingHom ℂ)).mahlerMeasure :=
    (mahlerMeasure_eq_leadingCoeff_mul_prod_roots _).symm
  have w251248 : 1 ≤ ‖(f.map (Int.castRingHom ℂ)).leadingCoeff‖ := by
    rw [leadingCoeff_map_of_injective Int.cast_injective, eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr w029106)
  have w749689 : f ∣ P := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hfP
  have w367785 := w867034 hP w749689
  have w715245 : f.natDegree ≤ k := (Polynomial.natDegree_le_of_dvd w749689 hP).trans hk
  have w136866 : 0 ≤ ((f.map (Int.castRingHom ℂ)).roots.map fun α => max 1 ‖α‖).prod :=
    w136005 _
  by_cases hfg : f = g
  ·
    subst hfg
    have hbF := w497145 w029106 hgb
    have w570967 : b ∈ (f.map (Int.castRingHom ℂ)).roots.erase a :=
      (Multiset.mem_erase_of_ne (Ne.symm hab)).mpr hbF
    have w908790 : a ∈ (f.map (Int.castRingHom ℂ)).roots.erase b :=
      (Multiset.mem_erase_of_ne hab).mpr haF
    have hc : IsCoprime (f.map (Int.castRingHom ℚ)) ((derivative f).map (Int.castRingHom ℚ)) := by
      rw [← derivative_map]
      exact (separable_def _).mp hfq.separable
    have h1 := w027131 f (derivative f) hc
    rw [← derivative_map] at h1
    set m := Multiset.card (f.map (Int.castRingHom ℂ)).roots with hm
    have hn' : (derivative f).natDegree ≤ m := by
      rw [hcF]; exact (natDegree_derivative_le f).trans (Nat.sub_le _ _)
    have w062960 : m ≤ k := hcF ▸ w715245
    set Mf := (f.map (Int.castRingHom ℂ)).mahlerMeasure with w721143
    have w728137 := w524094 haF w570967
      (fun α => ‖(derivative (f.map (Int.castRingHom ℂ))).eval α‖)
      (fun α => (2 ^ m * Mf) * max 1 ‖α‖ ^ m) ‖a - b‖ (norm_nonneg _)
      (fun _ _ => norm_nonneg _)
      (fun α hα => (w432936 _ hα).trans_eq (by ring))
      ((w517498 _ haF w570967).trans_eq (by ring))
      ((w517498 _ hbF w908790).trans_eq (by rw [norm_sub_rev]; ring))
    rw [w111349, ← hm] at w728137
    have hF0 : 0 ≤ ((f.map (Int.castRingHom ℂ)).roots.map
        fun α => ‖(derivative (f.map (Int.castRingHom ℂ))).eval α‖).prod :=
      Multiset.prod_nonneg fun _ hy => by
        obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hy
        exact norm_nonneg _
    have e1 : ((2 : ℝ) ^ m) ^ m ≤ 2 ^ (k ^ 2) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by nlinarith)
    have e2 : Mf ^ m ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ k :=
      (pow_le_pow_right₀ hMf w062960).trans (pow_le_pow_left₀ w320442 w367785 k)
    have key : 1 ≤ ‖a - b‖ ^ 2 * 2 ^ (k ^ 2) * (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (2 * k) := by
      calc (1 : ℝ) ≤ _ := h1
        _ ≤ ‖(f.map (Int.castRingHom ℂ)).leadingCoeff‖ ^ m *
              (‖a - b‖ ^ 2 * ((2 ^ m * Mf) ^ m *
                ((f.map (Int.castRingHom ℂ)).roots.map fun α => max 1 ‖α‖).prod ^ m)) :=
            mul_le_mul (pow_le_pow_right₀ w251248 hn') w728137 hF0 (by positivity)
        _ = ‖a - b‖ ^ 2 * ((2 ^ m) ^ m * (Mf ^ m * (‖(f.map (Int.castRingHom ℂ)).leadingCoeff‖ *
              ((f.map (Int.castRingHom ℂ)).roots.map fun α => max 1 ‖α‖).prod) ^ m)) := by ring
        _ = ‖a - b‖ ^ 2 * ((2 ^ m) ^ m * (Mf ^ m * Mf ^ m)) := by rw [hlc]
        _ ≤ ‖a - b‖ ^ 2 * (2 ^ (k ^ 2) * ((P.map (Int.castRingHom ℂ)).mahlerMeasure ^ k *
              (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ k)) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            exact mul_le_mul e1 (mul_le_mul e2 e2 (pow_nonneg w320442 _) (pow_nonneg w896566 _))
              (mul_nonneg (pow_nonneg w320442 _) (pow_nonneg w320442 _)) (by positivity)
        _ = _ := by ring
    exact w402749 (norm_nonneg _) w432594 k 2 (by norm_num) key
  ·
    have hgd := w806444 hg0 hgb
    have hbG := w497145 hg0 hgb
    have hMg := w904619 hg0
    have w916139 : 0 ≤ (g.map (Int.castRingHom ℂ)).mahlerMeasure := zero_le_one.trans hMg
    have w344235 : Multiset.card (g.map (Int.castRingHom ℂ)).roots = g.natDegree := by
      rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map_eq_of_injective Int.cast_injective]
    have hc := w147763 hfP w220496 hfp hfg hfq
    have h1 := w027131 f g hc
    have w824547 : g ∈ (UniqueFactorizationMonoid.normalizedFactors P).erase f :=
      (Multiset.mem_erase_of_ne (Ne.symm hfg)).mpr w220496
    have w861058 : f * g ∣ P := by
      refine dvd_trans ⟨((UniqueFactorizationMonoid.normalizedFactors P).erase f).erase g |>.prod, ?_⟩
        (UniqueFactorizationMonoid.prod_normalizedFactors hP).dvd
      rw [← Multiset.prod_erase hfP, ← Multiset.prod_erase w824547, mul_assoc]
    have w795580 : f.natDegree + g.natDegree ≤ k := by
      rw [← natDegree_mul w029106 hg0]; exact (Polynomial.natDegree_le_of_dvd w861058 hP).trans hk
    have w457225 : (f.map (Int.castRingHom ℂ)).mahlerMeasure * (g.map (Int.castRingHom ℂ)).mahlerMeasure ≤
        (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
      rw [← mahlerMeasure_mul, ← Polynomial.map_mul]; exact w867034 hP w861058
    set m := Multiset.card (f.map (Int.castRingHom ℂ)).roots with hm
    set n := Multiset.card (g.map (Int.castRingHom ℂ)).roots with hn
    have w062960 : m ≤ k := by omega
    have hnk : n ≤ k := by omega
    set Mf := (f.map (Int.castRingHom ℂ)).mahlerMeasure with w721143
    set w646213 := (g.map (Int.castRingHom ℂ)).mahlerMeasure with w758260
    have w728137 := w866844 haF
      (fun α => ‖(g.map (Int.castRingHom ℂ)).eval α‖)
      (fun α => (2 ^ n * w646213) * max 1 ‖α‖ ^ n) ‖a - b‖
      (fun _ _ => norm_nonneg _)
      (fun α _ => (w644810 _ α).trans_eq (by ring))
      ((w430696 _ a hbG).trans_eq (by ring))
    rw [w111349, ← hm] at w728137
    have hF0 : 0 ≤ ((f.map (Int.castRingHom ℂ)).roots.map
        fun α => ‖(g.map (Int.castRingHom ℂ)).eval α‖).prod :=
      Multiset.prod_nonneg fun _ hy => by
        obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hy
        exact norm_nonneg _
    have e1 : ((2 : ℝ) ^ n) ^ m ≤ 2 ^ (k ^ 2) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by nlinarith)
    have e2 : w646213 ^ m * Mf ^ n ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ k := by
      calc w646213 ^ m * Mf ^ n ≤ w646213 ^ k * Mf ^ k :=
            mul_le_mul (pow_le_pow_right₀ hMg w062960) (pow_le_pow_right₀ hMf hnk) (pow_nonneg w320442 _)
              (pow_nonneg w916139 _)
        _ = (Mf * w646213) ^ k := by ring
        _ ≤ _ := pow_le_pow_left₀ (mul_nonneg w320442 w916139) w457225 k
    have key : 1 ≤ ‖a - b‖ ^ 1 * 2 ^ (k ^ 2) * (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (1 * k) := by
      calc (1 : ℝ) ≤ _ := h1
        _ ≤ ‖(f.map (Int.castRingHom ℂ)).leadingCoeff‖ ^ n *
              (‖a - b‖ * ((2 ^ n * w646213) ^ m *
                ((f.map (Int.castRingHom ℂ)).roots.map fun α => max 1 ‖α‖).prod ^ n)) := by
            rw [← w344235]
            exact mul_le_mul_of_nonneg_left w728137 (by positivity)
        _ = ‖a - b‖ * ((2 ^ n) ^ m * (w646213 ^ m * (‖(f.map (Int.castRingHom ℂ)).leadingCoeff‖ *
              ((f.map (Int.castRingHom ℂ)).roots.map fun α => max 1 ‖α‖).prod) ^ n)) := by ring
        _ = ‖a - b‖ * ((2 ^ n) ^ m * (w646213 ^ m * Mf ^ n)) := by rw [hlc]
        _ ≤ ‖a - b‖ * (2 ^ (k ^ 2) * (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ k) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact mul_le_mul e1 e2 (mul_nonneg (pow_nonneg w916139 _) (pow_nonneg w320442 _)) (by positivity)
        _ = _ := by ring
    exact w402749 (norm_nonneg _) w432594 k 1 le_rfl key

end w439130.v447140.v804606
