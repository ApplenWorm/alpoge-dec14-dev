module
public import P.M13364
public import P.M71081
public import P.M35996

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w439130.V.w618655

namespace w214405

section Values
variable {K F : Type} [Field K] [Field F]

private lemma v939105 (z : w439130.V.v294081 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [w439130.V.v294081.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma v767216 (z : w439130.V.v294081 K F) : z.val 0 = 0 := by
  simp only [w439130.V.v294081.val, zero_mem, dite_true, ← map_zero z.φ]
  rfl

private lemma v834441 (z : w439130.V.v294081 K F) {x y : K} (hxy : x / y ∈ z.A) (hy : y ∈ z.A) (h0 : y ≠ 0)
    (w333658 : z.val y ≠ 0) : z.val (x / y) = z.val x / z.val y := by
  rw [eq_div_iff w333658, ← v939105 z hxy hy, div_mul_cancel₀ x h0]

end Values

private lemma w586498 {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : MvPolynomial σ ℤ} (hq : v992012 g q) :
    v992012 g' q :=
  ⟨hq.1.trans h, hq.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.w126505 o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private lemma w730385 {g' : ℕ} (hΦ : Φ.w534570 g c U T) (h : g ≤ g') : Φ.w534570 g' c U T := by
  obtain ⟨h1, h2, h3, h4, h5, w911673, h7⟩ := hΦ
  refine ⟨h1, h2.trans h, fun a b l => ?_, h4, h5, fun j => w615998.w968506 h (w911673 j),
    fun l => ⟨w615998.w968506 h (h7 l).1, fun i => w615998.w968506 h ((h7 l).2 i)⟩⟩
  obtain ⟨q, hq, e⟩ := h3 a b l
  exact ⟨q, w586498 h hq, e⟩

private lemma w893561 (hΦ : Φ.w534570 g c U T) : Φ.n + 1 ≤ g := by
  obtain ⟨a, ha⟩ := hΦ.2.2.2.1
  have hinj : Function.Injective a := fun i j hij => by
    by_contra w713276
    have h1 := ha i i
    have h2 := ha i j
    rw [if_pos rfl] at h1
    rw [← hij, h1, if_neg w713276] at h2
    exact one_ne_zero h2
  have := Fintype.card_le_of_injective a hinj
  simp only [Fintype.card_fin] at this
  have := hΦ.2.1
  omega

private lemma w171750 (hΦ : Φ.w534570 g c U T) : Fintype.card (U ⊕ T) ≤ g := by
  have := hΦ.2.1
  have h1 := Finset.card_le_univ U
  have h2 := Finset.card_le_univ T
  simp only [Fintype.card_fin] at h2
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  omega

private lemma w371872 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {ι₀ : Type} [Finite ι₀]
    (P : ι₀ → Prop) (w001209 : F) (hf : w001209 ≠ 0) (d : ι₀ → F) (hP : ∀ i, d i ≠ 0 → P i) (N : ℝ)
    (hN : 0 ≤ Real.log N) :
    ∃ c : Option {i // P i}, -Real.log (w w001209) - Real.log N ≤
      -Real.log (⨆ j : Option ι₀, w (j.elim w001209 d)) +
        (Real.log (w (c.elim 1 fun β => d β.1 / w001209)) -
          if ∃ _ : Unit, w (c.elim 1 fun _ => w001209) ≠ 1 then Real.log N else 0) := by
  classical
  have hS : 0 < w w001209 := FinitePlace.pos_iff.2 hf
  have hbdd : BddAbove (Set.range fun j : Option ι₀ => w (j.elim w001209 d)) := (Set.finite_range _).bddAbove
  have hSM : w w001209 ≤ ⨆ j : Option ι₀, w (j.elim w001209 d) := le_ciSup hbdd none
  obtain ⟨j₀, w095346⟩ := exists_eq_ciSup_of_finite (f := fun j : Option ι₀ => w (j.elim w001209 d))
  cases j₀ with
  | none =>
    change w w001209 = _ at w095346
    refine ⟨none, ?_⟩
    simp only [Option.elim_none, map_one, Real.log_one, ne_eq, not_true_eq_false, exists_const, if_false,
      sub_zero, add_zero]
    rw [← w095346]
    linarith
  | some i =>
    change w (d i) = _ at w095346
    have w372449 : 0 < w (d i) := by rw [w095346]; exact hS.trans_le hSM
    have w579870 : d i ≠ 0 := fun h => by rw [h, map_zero] at w372449; exact lt_irrefl _ w372449
    refine ⟨some ⟨i, hP i w579870⟩, ?_⟩
    have hl : Real.log (w ((some ⟨i, hP i w579870⟩ : Option {i // P i}).elim 1 fun β => d β.1 / w001209)) =
        Real.log (w (d i)) - Real.log (w w001209) := by
      rw [Option.elim_some, map_div₀, Real.log_div w372449.ne' hS.ne']
    rw [hl, ← w095346]
    split <;> linarith

open Classical in
private lemma w312092 {F B ι₀ : Type} [Field F] [NumberField F] (j : Option B → F)
    (u : Option B → ι₀ → F) (hj : j none = 1) (hu : ∀ i, u none i = 1) (T : Finset (FinitePlace F))
    (c : FinitePlace F → Option B) (hc : ∀ w ∉ T, c w = none) :
    w439130.V.w449595 j u (fun _ => none) c =
      ∑ w ∈ T, (Real.log (w (j (c w))) -
        if ∃ i, w (u (c w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  classical
  rw [w439130.V.w449595]
  simp only [hj, map_one, Real.log_one, mul_zero, Finset.sum_const_zero, zero_add]
  refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
  by_contra w738511
  apply hw
  simp [hc w w738511, hj, hu]

private lemma w859295 {F : Type} [Field F] [NumberField F] (ω : w473788 ρ) {G G' : ℕ → ℕ}
    {g₁ : ℕ} (h₁ : 2 * (g + 1) ≤ g₁ + 1) (h₂ : 2 * G g₁ ≤ G' g)
    (h₃ : 2 * G (g₁ + finrank ℚ F) ≤ G' (g + finrank ℚ F)) (c : γ → F) (x : Fin (r + 1) → F) :
    2 * ω.w496685 G g₁ c x ≤ ω.w496685 G' g c x := by
  have hh : 0 ≤ logHeight x := logHeight_nonneg x
  have hA : 0 ≤ ω.w166049 x + ∑ j, logHeight₁ (c j) :=
    add_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
      (Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _)
  have hB : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have e₁ : 2 * (1 / ((g₁ : ℝ) + 1)) ≤ 1 / ((g : ℝ) + 1) := by
    have h : (2 * ((g : ℝ) + 1)) ≤ (g₁ : ℝ) + 1 := by exact_mod_cast h₁
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have e₂ : (2 * G g₁ : ℝ) ≤ G' g := by exact_mod_cast h₂
  have e₃ : (2 * G (g₁ + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by exact_mod_cast h₃
  unfold w473788.w496685
  nlinarith [mul_le_mul_of_nonneg_right e₁ hh, mul_le_mul_of_nonneg_right e₂ hA, mul_le_mul_of_nonneg_right e₃ hB]

private lemma w483221 {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') (d : ℕ) :
    G^[4] g ≤ G' g ∧ 2 * (g + 1) ≤ G^[3] g + 1 ∧ 2 * G (G^[3] g) ≤ G' g ∧
      2 * G (G^[3] g + d) ≤ G' (g + d) := by
  have hG := w513829.1
  have hj : ∀ b, w126701 G b ≤ G' b := fun b => by simpa using w513829.2 b
  have w723954 : ∀ b n, n ≤ 6 → G^[n] b ≤ G' b := fun b n hn =>
    (hG.w519721 (le_trans (by linarith [hG.w397981 b])
      (hG.w324033 (by norm_num : 2 ≤ 99) le_rfl))).trans (hj b)
  refine ⟨w723954 g 4 (by norm_num), ?_, ?_, ?_⟩
  · have h1 : g + 1 ≤ G^[1] g := by rw [Function.iterate_one]; exact hG.v269580 g
    have h2 : g + 1 + (g + 1) ≤ G^[2] g := hG.v707039 h1 h1
    have h3 : G^[2] g ≤ G^[3] g := hG.w324033 (by norm_num) le_rfl
    omega
  · show 2 * G^[4] g ≤ G' g
    have h2 : 2 ≤ G^[4] g := le_trans (by omega) (hG.w877084 4 g)
    exact (hG.v904578 h2 le_rfl : 2 * G^[4] g ≤ G^[5] g).trans (w723954 g 5 (by norm_num))
  · have ha : G^[3] g ≤ G^[3] (g + d) := hG.w324033 le_rfl (Nat.le_add_right g d)
    have hb : d ≤ G^[3] (g + d) := le_trans (Nat.le_add_left d g) (hG.w016201 3 _)
    have hd : G (G^[3] g + d) ≤ G^[5] (g + d) := hG.v073861 (hG.v707039 ha hb)
    have h2 : 2 ≤ G^[5] (g + d) := le_trans (by omega) (hG.w877084 5 _)
    exact (hG.v904578 h2 hd : 2 * G (G^[3] g + d) ≤ G^[6] (g + d)).trans (w723954 _ 6 (by norm_num))

end w214405

open w214405 in
theorem w424153 : w214405 := by
  classical
  intro G G' w513829 hT w114902 w359006 g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ b hb w529691 s hs hs0 w062432 F _ _ z hz V hV
  have hG : w767388 G := w513829.1
  obtain ⟨w503436, hB1, w347809, w789047⟩ := w483221 (g := g) w513829 (finrank ℚ F)
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b
  set f : K := aeval x s
  set y := w970900 c U ξ T
  let E : w198150 := w615998.w228390 hΦ
  have w571516 : v074912.w353828 G := hT.1.1
  have w188932 : v074912.v687292 G := hT.1.2.2.2.2.2.2.2.1
  have hle : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => hG.w324033 h le_rfl
  have hf2 : w854558 (G^[2] g) y f := w615998.w722959 hT hG hΦ w529691 hs
  have h0 : w854558 (G g) y 0 := by
    have h := (w571516 E g (ξ b) (ξ b) (hΦ.2.2.2.2.2.2 b).1 (hΦ.2.2.2.2.2.2 b).1).2.2.2.2.2 0 (by simp)
    rw [Int.cast_zero] at h
    exact h
  have w977455 : ∀ i, E.w889322 (G^[2] g) (fun j => ((Φ.D i).restrictScalars ℚ) (E.y j)) := fun i => by
    have hc := w171750 hΦ
    have hg2 : g ≤ G^[2] g := hG.w016201 2 g
    refine ⟨hc.trans hg2, hc.trans hg2, fun j => ?_⟩
    rcases j with j | t
    · change w854558 _ y (Φ.D i (algebraMap k K (c j)))
      rw [Derivation.map_algebraMap]
      exact w615998.w968506 (hle (i := 1) (by norm_num)) h0
    · exact w615998.w968506 hg2 ((hΦ.2.2.2.2.2.2 t).2 i)
  have hDf : ∀ i, w854558 (G^[3] g) y (Φ.D i f) := fun i =>
    w188932 E (G^[2] g) ((Φ.D i).restrictScalars ℚ) f (w977455 i) hf2
  have hfi : w854558 (G^[3] g) y f⁻¹ := (w571516 E (G^[2] g) f f hf2 hf2).2.2.2.1
  have hq : ∀ i, w854558 (G^[4] g) y (Φ.D i f / f) := fun i => by
    rw [div_eq_mul_inv]
    exact (w571516 E (G^[3] g) _ _ (hDf i) hfi).2.1
  have w799057 : ∀ {a}, w854558 (G^[4] g) y a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0) := fun ha =>
    hz _ (w615998.w968506 w503436 ha)
  have hfA : f ∈ z.A := (w799057 (w615998.w968506 (hle (by norm_num)) hf2)).1
  have hfz : z.val f ≠ 0 := (w799057 (w615998.w968506 (hle (by norm_num)) hf2)).2 hs0
  have w441784 : ∀ i, z.val (Φ.D i f / f) = z.val (Φ.D i f) / z.val f := fun i =>
    v834441 z (w799057 (hq i)).1 hfA hs0 hfz
  obtain ⟨h, hh⟩ := w812110.v768555 Φ hb
  let δ : Fin Φ.n → Derivation k (MvPolynomial (Fin (r + 1)) k) (MvPolynomial (Fin (r + 1)) k) :=
    fun i => w812110.w408473 (h i)
  have hδ : ∀ i p, aeval x (δ i p) = Φ.D i (aeval x p) := fun i p =>
    w812110.w475676 (Φ.D i) (hh i) p
  let τ : Option (Fin Φ.n) → MvPolynomial (Fin (r + 1)) k := fun j => j.elim s fun i => δ i s
  have hcodim : ∀ (L : Type) [Field L] [Algebra k L] (x' : Fin (r + 1) → L), w309589 k x x' →
      (∀ j, aeval x' (τ j) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x')) + 2 ≤ Φ.n :=
    fun L _ _ x' hx' h0 =>
      w812110.w083411 hρ Φ hb w529691 hh hs0 w062432 L x' hx' (h0 none) fun i => h0 (some i)
  have hτ : ∀ j, aeval x (τ j) = j.elim f fun i => Φ.D i f := by
    intro j
    cases j with
    | none => rfl
    | some i => exact hδ i s
  have w925897 : ∀ j, w854558 (G^[3] g) y (aeval x (τ j)) := by
    intro j
    rw [hτ]
    cases j with
    | none => exact w615998.w968506 (hle (by norm_num)) hf2
    | some i => exact hDf i
  have w133111 : Φ.w534570 (G^[3] g) c U T := w730385 hΦ (hG.w016201 3 g)
  have w922698 : w451606 (G (G^[3] g)) y z := fun a ha => hz a (w615998.w968506 w503436 ha)
  have hcard : Fintype.card (Option (Fin Φ.n)) ≤ G^[3] g := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact (w893561 hΦ).trans (hG.w016201 3 g)
  have h₁ := w359006 (G^[3] g) γ k c r ι ρ hρ ω K o ξ Φ U T w133111 b hb w529691 (Option (Fin Φ.n)) τ hcard w925897 hcodim
    F z w922698 V hV
  have h₂ := w114902 (G^[3] g) γ k c r ι ρ hρ ω K o ξ Φ U T w133111 F z w922698
  have key : ∀ w ∈ V, ∃ w364621 : Option {β : K × Fin Φ.n // w854558 (G^[3] g) y β.1 ∧ Φ.D β.2 β.1 ≠ 0},
      -Real.log (w (z.val f)) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
        -Real.log (⨆ j, w (z.val (aeval x (τ j)))) +
          (Real.log (w (w364621.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1))) -
            if ∃ _ : Unit, w (w364621.elim 1 fun β => z.val β.1.1) ≠ 1 then
              Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w _
    have hP : ∀ i, z.val (Φ.D i f) ≠ 0 → Φ.D i f ≠ 0 := fun i hi hD => hi (by rw [hD, v767216])
    obtain ⟨c₀, hc₀⟩ := w371872 w (fun i => Φ.D i f ≠ 0) (z.val f) hfz (fun i => z.val (Φ.D i f)) hP
      (Ideal.absNorm w.maximalIdeal.asIdeal) (Real.log_natCast_nonneg _)
    refine ⟨c₀.map fun i => ⟨(f, i.1), w615998.w968506 (hle (by norm_num)) hf2, i.2⟩, ?_⟩
    have e₁ : (fun j => w (z.val (aeval x (τ j)))) =
        fun j : Option (Fin Φ.n) => w (j.elim (z.val f) fun i => z.val (Φ.D i f)) := by
      funext j
      rw [hτ]
      cases j <;> rfl
    rw [e₁]
    cases c₀ with
    | none => simpa using hc₀
    | some i => simpa [w441784] using hc₀
  choose! w364621 w351557 using key
  refine le_trans ?_ ((add_le_add h₁ (h₂ (fun _ => none) fun w => if w ∈ V then w364621 w else none)).trans ?_)
  · rw [w312092 _ _ rfl (fun _ => rfl) V _ fun w hw => by simp [hw], ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w hw => ?_
    simp only [hw, ↓reduceIte]
    convert w351557 w hw
  · have hE := w859295 (g := g) ω hB1 w347809 w789047 (fun j => z.val (algebraMap k K (c j)))
      fun l => z.val (ξ l)
    linarith

end w387988.w430892
