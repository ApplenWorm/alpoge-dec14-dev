import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M15334

noncomputable section

namespace w439130.w705092.w374723

open NumberField Height Module w439130.V w439130.V.w618655 v746865
open NumberField Height Module w439130.V w439130.V.w618655 v746865

namespace w533254
open MvPolynomial

section
variable {σ : Type}

theorem w586498 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

theorem w954167 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (i : σ) :
    v992012 (2 * g) (pderiv i P) :=
  (w951798 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem w903527 {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (f : σ → τ) :
    v992012 g (rename f P) :=
  (w951798 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem w585398 (i : σ) (p : MvPolynomial σ ℤ) (k : ℕ)
    (hp : p.totalDegree ≤ k + 1) : (pderiv i p).totalDegree ≤ k := by
  classical
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
  have h1 : m + Finsupp.single i 1 ∈ p.support := by
    rw [MvPolynomial.mem_support_iff]; intro h; exact hm (by rw [h, zero_mul])
  have h2 := (le_totalDegree h1).trans hp
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h2
  omega

theorem w668066 {i : σ} {p : MvPolynomial σ ℤ} (hi : i ∈ p.vars) : pderiv i p ≠ 0 := by
  classical
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).mp hi
  intro h
  have hc := congrArg (fun q : MvPolynomial σ ℤ => q.coeff (m - Finsupp.single i 1)) h
  have hle : Finsupp.single i 1 ≤ m := by
    rw [Finsupp.single_le_iff]
    have := Finsupp.mem_support_iff.mp hmi
    omega
  rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
  have hc0 : p.coeff m * (((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℤ) + 1) = 0 := hc.trans (by simp)
  rcases mul_eq_zero.mp hc0 with h' | h'
  · exact (MvPolynomial.mem_support_iff.mp hm) h'
  · have : (0 : ℤ) ≤ ((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℤ) := Int.natCast_nonneg _
    omega

theorem w712868 {F : Type} [Field F] [CharZero F] (z : σ → F)
    {P : MvPolynomial σ ℤ} (hP : P ≠ 0) (h : P.totalDegree = 0) : aeval z P ≠ 0 := by
  have hC := totalDegree_eq_zero_iff_eq_C.mp h
  intro hz
  rw [hC, aeval_C, eq_intCast, Int.cast_eq_zero] at hz
  exact hP (by rw [hC, hz, C_0])

theorem w061442 {F : Type} [Field F] [CharZero F] (z : σ → F) :
    ∀ (k c : ℕ) (P : MvPolynomial σ ℤ), P ≠ 0 → P.totalDegree ≤ k → v992012 c P →
      aeval z P = 0 → ∃ Q : MvPolynomial σ ℤ, v992012 (2 ^ k * c) Q ∧ aeval z Q = 0 ∧
        ∃ j, aeval z (pderiv j Q) ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro c P hP w795580 _ hz
    exact absurd hz (w712868 z hP (Nat.le_zero.mp w795580))
  | succ k ih =>
    intro c P hP w795580 hb hz
    by_cases h : ∃ j, aeval z (pderiv j P) ≠ 0
    · exact ⟨P, w586498 (Nat.le_mul_of_pos_left c (by positivity)) hb, hz, h⟩
    · push Not at h
      by_cases h0 : P.totalDegree = 0
      · exact absurd hz (w712868 z hP h0)
      · have w918091 := (totalDegree_eq_zero_iff σ P).not.mp h0
        push Not at w918091
        obtain ⟨m, hm, i, hmi⟩ := w918091
        have hi : i ∈ P.vars :=
          (mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmi⟩
        obtain ⟨Q, hQ, hQz, w871645⟩ := ih (2 * c) (pderiv i P) (w668066 hi)
          (w585398 i P k w795580) (w954167 hb i) (h i)
        refine ⟨Q, ?_, hQz, w871645⟩
        rw [pow_succ, mul_assoc]
        exact hQ
end

theorem w238123 {ι K : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : AlgebraicIndependent ℚ x) {H : MvPolynomial ι ℤ} (hz : aeval x H = 0) : H = 0 := by
  have h1 : aeval x (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact hz
  have h2 : map (algebraMap ℤ ℚ) H = 0 := hx (h1.trans (map_zero _).symm)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

theorem w446235 {ι κ K : Type} [CommRing K] {g : ℕ} (e : κ ≃ ι) {y : ι → K} {x : K}
    (h : w854558 g y x) : w854558 g (y ∘ e) x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hi : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, fun h0 => hH (rename_injective _ hi (by rw [h0, map_zero])),
    w903527 hb _, ?_⟩
  have hc : ((fun o => o.elim x (y ∘ e)) ∘ Option.map e.symm) = fun o => o.elim x y := by
    funext o
    cases o <;> simp
  rw [aeval_rename, hc]
  exact hz


theorem w206332 (lift : w728494) (w284636 : w955944) (dual : w850248.w248227)
    (ext : w850248.w469660) {G : ℕ → ℕ} (hG : w767388 G) (w727006 : v074912.v602443 G) {d b : ℕ}
    {F : Type} [Field F] [CharZero F] {y : Fin (d + 2) → F} (hy : Function.Injective y)
    {T : Finset (Fin (d + 2))} {ρ : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ}
    (w401770 : ρ 0 = X 0) (w653026 : ρ 1 = X 1 - 1) (h0 : (0 : Fin (d + 2)) ∉ T)
    (h1 : (1 : Fin (d + 2)) ∉ T) (hb : ∀ i ∉ T, v992012 b (ρ i)) (het : w991101 T ρ y)
    (hdb : d + 2 ≤ b) :
    ∃ X : w931289 d, X.w889322 (G b) X.y ∧ w440010 X.y y ∧ (∀ j, X.T j ∈ T) ∧
      Function.Injective X.T := by
  obtain ⟨K, _, _, w, htop, hspec, w579418, hind⟩ := lift (Fin (d + 2)) F T ρ y het
  have w010195 := w284636 (Fin (d + 2)) K F T ρ w y hspec w579418 het
  have w240261 := w727006.2.2.2.2.2.2.2.2.2.1 b (Fin (d + 2)) K T ρ w (by simpa using hdb) hb w010195
  obtain ⟨e⟩ : Nonempty (Fin T.card ≃ T) := ⟨T.equivFin.symm⟩
  let w292459 : Fin T.card → Fin (d + 2) := fun j => (e j : Fin (d + 2))
  have w286934 : Function.Injective w292459 := fun a b h => e.injective (Subtype.ext h)
  have w128787 : AlgebraicIndependent ℚ ((fun t : T => w t) ∘ e) := hind.comp e e.injective
  have w105903 : AlgebraicIndependent ℚ (w ∘ w292459) := w128787
  have w809678 : ∀ l, w854558 (G b) ((fun t : T => w t) ∘ e) (w l) :=
    fun l => w446235 (y := fun t : T => w t) e (w240261 l)
  have hsz' : ∀ l, w854558 (G b) (w ∘ w292459) (w l) := w809678
  have hinj : Function.Injective w := by
    intro a c hac
    apply hy
    have := hspec (X a - X c) (by simp [hac])
    simpa [sub_eq_zero] using this
  have hw0 : w 0 = 0 := by simpa [w401770] using w579418 0 h0
  have hw1 : w 1 = 1 := by
    have := w579418 1 h1
    rw [w653026] at this
    simpa [sub_eq_zero] using this
  have halg : ∀ l, IsAlgebraic (Algebra.adjoin ℚ (Set.range (w ∘ w292459))) (w l) := by
    intro l
    obtain ⟨H, hH, _, hz⟩ := hsz' l
    by_contra hna
    have hI : AlgebraicIndependent ℚ (fun o : Option (Fin T.card) => o.elim (w l) (w ∘ w292459)) :=
      AlgebraicIndependent.option_iff.mpr ⟨w105903, hna⟩
    exact hH (w238123 hI hz)
  have hbasis : IsTranscendenceBasis ℚ (w ∘ w292459) := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨w105903, ?_⟩
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    set L := IntermediateField.adjoin ℚ (Set.range (w ∘ w292459))
    have hL : ∀ l, IsAlgebraic L (w l) := fun l =>
      IntermediateField.isAlgebraic_adjoin_iff.mpr (halg l)
    have hA : Algebra.IsAlgebraic L (IntermediateField.adjoin L (Set.range w)) :=
      (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic L K).mpr
        (by rintro _ ⟨l, rfl⟩; exact hL l)
    have hle : IntermediateField.adjoin ℚ (Set.range w) ≤
        (IntermediateField.adjoin L (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr fun z hz => IntermediateField.subset_adjoin L _ hz
    refine ⟨fun x => ?_⟩
    have hx : x ∈ IntermediateField.adjoin L (Set.range w) := by
      have : x ∈ gen w := by rw [htop]; trivial
      exact hle this
    exact IntermediateField.isAlgebraic_iff.mp
      (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : IntermediateField.adjoin L (Set.range w)))
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (w ∘ w292459) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).mp hbasis
  obtain ⟨D, _, w825227⟩ := dual K ⊥ (Fin T.card) (w ∘ w292459) hbot
  have w076446 : ∀ i j, D i (w (w292459 j)) = if i = j then 1 else 0 := w825227
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have := congrArg (fun δ : Derivation ℚ K K => δ ((w ∘ w292459) j)) hc
    simpa [w076446] using this
  have w217862 : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro δ _
    have hδ : δ = ∑ i, δ ((w ∘ w292459) i) • D i := by
      refine sub_eq_zero.mp (ext K ⊥ K (Fin T.card) (w ∘ w292459) hbot _ ?_ ?_)
      · intro x hx
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
        exact Derivation.map_algebraMap _ q
      · intro j
        simp [w076446]
    rw [hδ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have w362184 : w513250 (Module.Basis.mk hli w217862) (w ∘ w292459) := by
    intro i j
    rw [Module.Basis.mk_apply]
    exact w825227 i j
  let X : w931289 d := w931289.mk K T.card w w292459 (Module.Basis.mk hli w217862) hinj hw0 hw1 htop hbasis w362184
  refine ⟨X, ?_, hspec, fun j => (e j).2, w286934⟩
  show d + 2 ≤ G b ∧ ∀ i, w854558 (G b) (w ∘ w292459) (w i)
  exact ⟨hdb.trans (hG.v269580 b).le, hsz'⟩


theorem v473531 (lift : w728494) (w284636 : w955944) (dual : w850248.w248227)
    (ext : w850248.w469660) {G : ℕ → ℕ} (hG : w767388 G) (w727006 : v074912.v602443 G) {g d b : ℕ}
    {F : Type} [Field F] [CharZero F] {y : Fin (d + 2) → F} (hy : Function.Injective y)
    (w375690 : d + 2 ≤ g) {T : Finset (Fin (d + 2))} {ρ : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ}
    (w401770 : ρ 0 = X 0) (w653026 : ρ 1 = X 1 - 1) (h0 : (0 : Fin (d + 2)) ∉ T)
    (h1 : (1 : Fin (d + 2)) ∉ T) (hb : ∀ i ∉ T, v992012 b (ρ i)) (het : w991101 T ρ y)
    (hgb : g ≤ b) :
    (∃ (s : ℕ) (X : w931289 d), g ≤ s ∧ G^[9] s ≤ G^[10] b ∧ X.w889322 s X.y ∧ w440010 X.y y ∧
      ¬ w536890 (G^[9] s) (y ∘ X.T)) ∨
    ∃ (t : Fin (d + 2)) (ρ' : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ), t ∈ T ∧
      ρ' 0 = X 0 ∧ ρ' 1 = X 1 - 1 ∧ (∀ i ∉ T.erase t, v992012 (G^[12] b) (ρ' i)) ∧
        w991101 (T.erase t) ρ' y := by
  obtain ⟨X, w887369, hspec, hT, hTi⟩ :=
    w206332 lift w284636 dual ext hG w727006 hy w401770 w653026 h0 h1 hb het (w375690.trans hgb)
  have w004267 : G^[9] (G b) = G^[10] b := (Function.iterate_succ_apply G 9 b).symm
  by_cases hex : w536890 (G^[10] b) (y ∘ X.T)
  · right
    obtain ⟨H, hH, w954584, w387121⟩ := hex
    obtain ⟨Q, hQb, hQz, j, hj⟩ :=
      w061442 (y ∘ X.T) (G^[10] b) (G^[10] b) H hH w954584.1 w954584 w387121
    have w619423 : 2 ^ G^[10] b * G^[10] b ≤ G^[12] b :=
      hG.v904578 (hG.w089393 le_rfl) (hG.up le_rfl (by norm_num))
    have w183632 : (0 : Fin (d + 2)) ≠ X.T j := fun h => h0 (h ▸ hT j)
    have hne1 : (1 : Fin (d + 2)) ≠ X.T j := fun h => h1 (h ▸ hT j)
    refine ⟨X.T j, Function.update ρ (X.T j) (rename X.T Q), hT j, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne w183632, w401770]
    · rw [Function.update_of_ne hne1, w653026]
    · intro i hi
      by_cases w571671 : i = X.T j
      · subst w571671
        rw [Function.update_self]
        exact w586498 w619423 (w903527 hQb _)
      · rw [Function.update_of_ne w571671]
        exact w586498 (hG.w016201 12 b)
          (hb i fun w941877 => hi (Finset.mem_erase.mpr ⟨w571671, w941877⟩))
    · constructor
      · intro i hi
        by_cases w571671 : i = X.T j
        · subst w571671
          rw [Function.update_self, aeval_rename]
          exact hQz
        · rw [Function.update_of_ne w571671]
          exact het.1 i fun w941877 => hi (Finset.mem_erase.mpr ⟨w571671, w941877⟩)
      · intro v w573381 hsum
        have w779346 := hsum (X.T j) (Finset.notMem_erase _ _)
        rw [Function.update_self] at w779346
        have w220495 : ∀ l, l ≠ X.T j → v l * aeval y (pderiv l (rename X.T Q)) = 0 := by
          intro l hl
          by_cases w180663 : l ∈ T
          · rw [w573381 l (Finset.mem_erase.mpr ⟨hl, w180663⟩), zero_mul]
          · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
            intro hlv
            obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp (vars_rename X.T Q hlv)
            exact w180663 (hT j')
        rw [Finset.sum_eq_single (X.T j) (fun l _ hl => w220495 l hl)
          (fun h => absurd (Finset.mem_univ _) h), pderiv_rename hTi, aeval_rename] at w779346
        have hvt : v (X.T j) = 0 := by
          rcases mul_eq_zero.mp w779346 with h | h
          · exact h
          · exact absurd h hj
        have w674706 : ∀ l ∈ T, v l = 0 := by
          intro l hl
          by_cases hlt : l = X.T j
          · rw [hlt]
            exact hvt
          · exact w573381 l (Finset.mem_erase.mpr ⟨hlt, hl⟩)
        refine het.2 v w674706 fun i hi => ?_
        have w571671 : i ≠ X.T j := fun h => hi (h ▸ hT j)
        have := hsum i fun h => hi (Finset.mem_of_mem_erase h)
        rwa [Function.update_of_ne w571671] at this
  · left
    refine ⟨G b, X, hgb.trans (hG.v269580 b).le, w004267.le, w887369, hspec, ?_⟩
    rwa [w004267]

theorem w920414 (lift : w728494) (w284636 : w955944) (dual : w850248.w248227)
    (ext : w850248.w469660) {G : ℕ → ℕ} (hG : w767388 G) (w727006 : v074912.v602443 G) {g d : ℕ}
    {F : Type} [Field F] [CharZero F] {y : Fin (d + 2) → F} (hy : Function.Injective y)
    (w375690 : d + 2 ≤ g) : ∀ (m b : ℕ) (T : Finset (Fin (d + 2)))
      (ρ : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ), T.card ≤ m → ρ 0 = X 0 →
      ρ 1 = X 1 - 1 → (0 : Fin (d + 2)) ∉ T → (1 : Fin (d + 2)) ∉ T →
      (∀ i ∉ T, v992012 b (ρ i)) → w991101 T ρ y → g ≤ b →
      ∃ (s : ℕ) (X : w931289 d), g ≤ s ∧ G^[9] s ≤ G^[12 * m + 10] b ∧ X.w889322 s X.y ∧
        w440010 X.y y ∧ ¬ w536890 (G^[9] s) (y ∘ X.T) := by
  intro m
  induction m with
  | zero =>
    intro b T ρ hm w401770 w653026 h0 h1 hb het hgb
    rcases v473531 lift w284636 dual ext hG w727006 hy w375690 w401770 w653026 h0 h1 hb het hgb with
      ⟨s, X, w860464, h2', w977972, w110434, w095809⟩ | ⟨t, _, ht, _⟩
    · exact ⟨s, X, w860464, h2', w977972, w110434, w095809⟩
    · have := Finset.card_pos.mpr ⟨t, ht⟩
      omega
  | succ m ih =>
    intro b T ρ hm w401770 w653026 h0 h1 hb het hgb
    rcases v473531 lift w284636 dual ext hG w727006 hy w375690 w401770 w653026 h0 h1 hb het hgb with
      ⟨s, X, w860464, h2', w977972, w110434, w095809⟩ | ⟨t, ρ', ht, w475158, w168213, hb', w844652⟩
    · exact ⟨s, X, w860464, h2'.trans (hG.w324033 (by omega) le_rfl), w977972, w110434, w095809⟩
    · have hcard : (T.erase t).card ≤ m := by
        rw [Finset.card_erase_of_mem ht]
        omega
      obtain ⟨s, X, w860464, h2', w977972, w110434, w095809⟩ := ih (G^[12] b) (T.erase t) ρ' hcard w475158 w168213
        (fun h => h0 (Finset.mem_of_mem_erase h)) (fun h => h1 (Finset.mem_of_mem_erase h)) hb'
        w844652 (hgb.trans (hG.w016201 12 b))
      refine ⟨s, X, w860464, h2'.trans ?_, w977972, w110434, w095809⟩
      rw [← Function.iterate_add_apply]
      exact hG.w324033 (by omega) le_rfl

end w533254

theorem w533254 : w631774 := by
  intro lift w284636 dual ext G hG w727006 g d F _ _ y w375690 hy hy0 hy1
  have w254759 : (0 : Fin (d + 2)) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  let w744651 : Finset (Fin (d + 2)) := Finset.univ.filter fun i => i ≠ 0 ∧ i ≠ 1
  let w873201 : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ := fun i =>
    if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 1 - 1
  have w404670 : ∀ i, i ∉ w744651 ↔ i = 0 ∨ i = 1 := by
    intro i
    simp only [w744651, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have w981135 : w873201 0 = MvPolynomial.X 0 := by simp [w873201]
  have w897975 : w873201 1 = MvPolynomial.X 1 - 1 := by simp [w873201, w254759.symm]
  have hX1 : (MvPolynomial.X 1 - 1 : MvPolynomial (Fin (d + 2)) ℤ) =
      MvPolynomial.X 1 + MvPolynomial.C (-1) := by
    rw [map_neg, MvPolynomial.C_1, sub_eq_add_neg]
  have w055743 : ∀ i ∉ w744651, v992012 g (w873201 i) := by
    intro i hi
    have L := w951798 (Fin (d + 2)) (Fin (d + 2)) 1 1 0 0
    rcases (w404670 i).mp hi with rfl | rfl
    · rw [w981135]
      exact w533254.w586498 (by omega) (L.2.2.1 0)
    · rw [w897975, hX1]
      have L2 := w951798 (Fin (d + 2)) (Fin (d + 2)) 1 1 (MvPolynomial.X 1)
        (MvPolynomial.C (-1))
      exact w533254.w586498 (by omega)
        (L2.2.2.2.2.2.1 (L.2.2.1 1) (L.2.2.2.1 (-1) (by norm_num)))
  have w873573 : w991101 w744651 w873201 y := by
    constructor
    · intro i hi
      rcases (w404670 i).mp hi with rfl | rfl
      · rw [w981135, MvPolynomial.aeval_X]
        exact hy0
      · rw [w897975]
        simp [hy1]
    · intro v w573381 hsum
      have e0 := hsum 0 ((w404670 0).mpr (Or.inl rfl))
      have e1 := hsum 1 ((w404670 1).mpr (Or.inr rfl))
      rw [w981135] at e0
      rw [w897975] at e1
      simp [MvPolynomial.pderiv_X, Pi.single_apply] at e0 e1
      funext l
      by_cases w308160 : l = 0
      · rw [w308160]
        exact e0
      · by_cases w239942 : l = 1
        · rw [w239942]
          exact e1
        · exact w573381 l ((Finset.mem_filter.mpr ⟨Finset.mem_univ _, w308160, w239942⟩))
  have hcard : w744651.card ≤ d + 2 := by
    simpa using Finset.card_le_univ w744651
  obtain ⟨s, X, h1, h2, h3, h4, h5⟩ := w533254.w920414 lift w284636 dual ext hG w727006 hy w375690
    (d + 2) g w744651 w873201 hcard w981135 w897975 (fun h => ((w404670 0).mpr (Or.inl rfl)) h)
    (fun h => ((w404670 1).mpr (Or.inr rfl)) h) w055743 w873573 le_rfl
  refine ⟨s, X, h1, h2.trans (hG.w519721 ?_), h3, h4, h5⟩
  have a : d + 2 ≤ G^[3] g := w375690.trans (hG.w016201 3 g)
  have c : 12 ≤ G^[3] g := le_trans (by norm_num) (hG.w001703 g)
  have p : 12 * (d + 2) ≤ G^[4] g := hG.v904578 c a
  have q : 12 * (d + 2) + 10 ≤ G^[5] g :=
    hG.v707039 p (hG.up c (by norm_num) |>.trans' (by norm_num))
  exact hG.up q (by norm_num)

end w439130.w705092.w374723
