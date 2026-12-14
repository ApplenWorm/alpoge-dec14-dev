module
public import P.M28449

@[expose] public section

noncomputable section
namespace w439130.w056610.w142954
open w351061 NumberField MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w564828

section Helpers
variable {K F : Type} [Field K] [Field F] (z : v294081 K F)

private theorem w136192 : z.val 0 = 0 := by
  simp only [v294081.val, z.A.zero_mem, dite_true]
  exact map_zero z.φ

private theorem w999271 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) :
    z.val (a * c) = z.val a * z.val c := by
  simp only [v294081.val, z.A.mul_mem ha hc, ha, hc, dite_true]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem w257134 {a : K} (ha : a ∈ z.A) (e : ℕ) : z.val (a ^ e) = z.val a ^ e := by
  simp only [v294081.val, z.A.pow_mem ha e, ha, dite_true]
  exact map_pow z.φ ⟨a, ha⟩ e

end Helpers
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

theorem w955615 (hG : w767388 G) (w778637 : v518328.w249398 G)
    (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (hF : w369756 P m k u f) (w240261 : v686540 P T g₁ m k u f) {F : Type} [Field F] [NumberField F]
    (z : v294081 P.K F) (hz : w845992 (G g₁) (P.x ∘ T) z) (w : FinitePlace F)
    (hN : ∀ N' : ℕ, 0 < N' → N' ≤ G g₁ → w (N' : F) = 1)
    (hD : ¬ w874488.w621167 P (fun b => z.val (P.x b)) w) :
    ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t), P.w965591 (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧ (∀ l, w (z.val (u (I l))) = 1) ∧
      ∀ i, w (z.val (f i)) ≤ w (z.val (P.x b)) ^ k * w (z.val (P.w965591 (u ∘ I))) ^ m := by
  classical
  have hA : ∀ c, w854558 g₁ (P.x ∘ T) c → c ∈ z.A := fun c hc => w544671 z hG hz hc
  obtain ⟨b, -, hb'⟩ :=
    Finset.exists_max_image Finset.univ (fun b => w (z.val (P.x b))) Finset.univ_nonempty
  have hb : ∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b)) := fun b' => hb' b' (Finset.mem_univ _)
  obtain ⟨j, hj0, hj1⟩ := w997207 hG w240261 z hz w hD b hb
  let U : Set (Fin t) := {l | w (z.val (u l)) = 1}
  obtain ⟨I₀, w854268, w074964⟩ := w341997 hG w778637 hind hF w240261 z hz w hN hD
  obtain ⟨I, hIS, w651298⟩ := Finset.exists_max_image
    (Finset.univ.filter fun I : Fin P.n → Fin t => (∀ l, I l ∈ U) ∧ P.w965591 (u ∘ I) ≠ 0)
    (fun I => w (z.val (P.w965591 (u ∘ I)))) ⟨I₀, by simpa [U, w854268] using w074964⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hIS w651298
  obtain ⟨w530436, hI0⟩ := hIS
  refine ⟨b, I, hI0, hb, w530436, fun i => ?_⟩
  by_cases hfi : f i = 0
  · rw [hfi, w136192, map_zero]
    positivity
  obtain ⟨w109146, w881113⟩ := w121472 z hG hz (w240261.coord b).1 (w240261.coord b).2 (P.x_ne b)
  obtain ⟨hJi, w632629⟩ := w121472 z hG hz (w240261.jac I I).1 (w240261.jac I I).2.1 hI0
  have w420468 : 0 < w (z.val (P.x b)) :=
    lt_of_le_of_ne (apply_nonneg w _) ((map_ne_zero w).2 w881113).symm
  have w976717 : 0 < w (z.val (P.w965591 (u ∘ I))) :=
    lt_of_le_of_ne (apply_nonneg w _) ((map_ne_zero w).2 w632629).symm
  let α := Fin (P.M + 1) ⊕ Unit ⊕ {I' : Fin P.n → Fin t // ∀ l, I' l ∈ U}
  let a : α → P.K := Sum.elim (fun i' => P.x i' / P.x b) (Sum.elim
    (fun _ => (aeval (fun i' => P.x i' / P.x b) (P.g j))⁻¹)
    fun I' => P.w965591 (u ∘ I'.1) / P.w965591 (u ∘ I))
  let c : Option {l : Fin t // l ∉ U} → P.K := fun o => o.elim
    (P.x b ^ k * P.w965591 (u ∘ I) ^ m / f i)
    fun l => if w (z.val (u l.1)) < 1 then u l.1 else (u l.1)⁻¹
  have hcard := w240261.card
  have hτ : Fintype.card (w198646 P T hind).τ ≤ g₁ := by
    change Fintype.card (Fin P.n) ≤ g₁
    rw [Fintype.card_fin]
    omega
  have hα : Fintype.card α ≤ g₁ := by
    have h2 : Fintype.card {I' : Fin P.n → Fin t // ∀ l, I' l ∈ U} ≤ t ^ P.n :=
      (Fintype.card_subtype_le _).trans (by simp)
    simp only [α, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  have hβ : Fintype.card (Option {l : Fin t // l ∉ U}) ≤ g₁ := by
    have h1 : Fintype.card {l : Fin t // l ∉ U} ≤ t :=
      (Fintype.card_subtype_le _).trans (Fintype.card_fin t).le
    rw [Fintype.card_option]
    omega
  have hsa : ∀ l, w854558 g₁ (P.x ∘ T) (a l) := by
    rintro (i' | _ | I')
    · exact w240261.ratio i' b
    · exact (w240261.form j b).2
    · exact (w240261.jac I I'.1).2.2
  have w890153 : ∀ o, w854558 g₁ (P.x ∘ T) (c o) := by
    rintro (_ | l)
    · exact w240261.quot I b i
    · simp only [c, Option.elim]
      split_ifs
      · exact (w240261.unit l.1).1
      · exact (w240261.unit l.1).2
  have w350689 : ∀ l, w (z.val (a l)) ≤ 1 := by
    rintro (i' | _ | I')
    · change w (z.val (P.x i' / P.x b)) ≤ 1
      rw [div_eq_mul_inv, w999271 z (hA _ (w240261.coord i').1) (hA _ (w240261.coord b).2), w109146,
        map_mul, map_inv₀]
      exact mul_inv_le_one_of_le₀ (hb i') w420468.le
    · exact hj1
    · change w (z.val (P.w965591 (u ∘ I'.1) / P.w965591 (u ∘ I))) ≤ 1
      by_cases h0 : P.w965591 (u ∘ I'.1) = 0
      · rw [h0, zero_div, w136192, map_zero]
        exact zero_le_one
      rw [div_eq_mul_inv, w999271 z (hA _ (w240261.jac I'.1 I).1) (hA _ (w240261.jac I I).2.1), hJi,
        map_mul, map_inv₀]
      exact mul_inv_le_one_of_le₀ (w651298 I'.1 ⟨I'.2, h0⟩) w976717.le
  have w107972 : ∀ O : ValuationSubring (AlgebraicClosure P.K),
      (∀ q : ℚ, (q : AlgebraicClosure P.K) ∈ O) → (∀ l, algebraMap P.K _ (a l) ∈ O) →
      ∃ o, 1 ≤ O.valuation (algebraMap P.K _ (c o)) := by
    intro O hQ ha
    let w848696 := O.comap (algebraMap P.K (AlgebraicClosure P.K))
    have hm : ∀ y, y ∈ w848696 ↔ algebraMap P.K _ y ∈ O := fun y => ValuationSubring.mem_comap
    have w686030 : ∀ q : ℚ, (q : P.K) ∈ w848696 := fun q => (hm _).2 (by rw [map_ratCast]; exact hQ q)
    have hb₀ : ∀ i', P.x i' / P.x b ∈ w848696 := fun i' => (hm _).2 (ha (Sum.inl i'))
    have w095346 := (hm _).2 (ha (Sum.inr (Sum.inl ())))
    have hI₀ : ∀ I' : Fin P.n → Fin t, (∀ l, I' l ∈ U) → P.w965591 (u ∘ I') ≠ 0 →
        P.w965591 (u ∘ I') / P.w965591 (u ∘ I) ∈ w848696 := fun I' h _ =>
      (hm _).2 (ha (Sum.inr (Sum.inr ⟨I', h⟩)))
    rcases w055078 hF w848696 w686030 b hb₀ j hj0 w095346 U I hI0 hI₀ i with
      h | ⟨l, w898940, w308160, w239942, w667311⟩
    · refine ⟨none, w527509 O ((map_ne_zero _).2 (div_ne_zero
        (mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ hI0)) hfi)) ?_⟩
      change (algebraMap P.K _ (P.x b ^ k * P.w965591 (u ∘ I) ^ m / f i))⁻¹ ∈ O
      rw [← map_inv₀, inv_div]
      exact (hm _).1 h
    · refine ⟨some ⟨l, w898940⟩, ?_⟩
      change 1 ≤ O.valuation (algebraMap P.K _ (if w (z.val (u l)) < 1 then u l else (u l)⁻¹))
      split_ifs
      · refine (w978000 O ((map_ne_zero _).2 w308160) ((hm _).1 w239942) ?_).ge
        rw [← map_inv₀]
        exact (hm _).1 w667311
      · refine (w978000 O ((map_ne_zero _).2 (inv_ne_zero w308160))
          ((hm _).1 w667311) ?_).ge
        rw [← map_inv₀, inv_inv]
        exact (hm _).1 w239942
  obtain ⟨N', w103084, w681756, o, ho⟩ :=
    w778637 (w198646 P T hind) g₁ _ _ a c ⟨hτ, hα, hsa⟩ ⟨hτ, hβ, w890153⟩ w107972 F z w.1 hz w350689
  rw [w754632, one_mul] at ho
  have h1 : 1 ≤ w (z.val (c o)) := (hN N' w681756 w103084).symm.le.trans ho
  rcases o with _ | l
  ·
    have hc : f i * (P.x b ^ k * P.w965591 (u ∘ I) ^ m / f i) =
        P.x b ^ k * P.w965591 (u ∘ I) ^ m := by
      field_simp
    have hxA := hA _ (w240261.coord b).1
    have w817069 := hA _ (w240261.jac I I).1
    have w573381 := congrArg (fun y => w (z.val y)) hc
    rw [w999271 z (hA _ (w240261.sec i).1) (hA _ (w240261.quot I b i)),
      w999271 z (z.A.pow_mem hxA k) (z.A.pow_mem w817069 m), w257134 z hxA, w257134 z w817069,
      map_mul, map_mul, map_pow, map_pow] at w573381
    rw [← w573381]
    exact le_mul_of_one_le_right (by positivity) h1
  · exfalso
    have hl : w (z.val (u l.1)) ≠ 1 := l.2
    change 1 ≤ w (z.val (if w (z.val (u l.1)) < 1 then u l.1 else (u l.1)⁻¹)) at h1
    split_ifs at h1 with hlt
    · linarith
    · have hgt : 1 < w (z.val (u l.1)) := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hl)
      have w308160 : u l.1 ≠ 0 := by
        intro h0
        rw [h0, w136192, map_zero] at hgt
        linarith
      rw [(w121472 z hG hz (w240261.unit l.1).1 (w240261.unit l.1).2 w308160).1, map_inv₀] at h1
      linarith [inv_lt_one_of_one_lt₀ hgt]

end w439130.w056610.w142954
