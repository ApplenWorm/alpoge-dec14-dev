module
public import P.M29544
public import P.M04861
public import P.M32629
public import P.M59459
public import P.M39694
public import P.M66690
public import P.M92854
public import P.M35996

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w439130.V.w618655
open scoped Pointwise

namespace w668010

theorem w487425 (S : w192698) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k}
    (hσ : v178736 σ) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {P₀ : S.G.v294081 K₀} {w545084 : Fin (S.r + 1) → K₀} (h₀ : P₀.v753664 w545084) (w645331 : ∀ i, aeval w545084 (σ i) = 0)
    {p : S.G.v294081 S.E} (hp : P₀.w440010 S.E p) : p.w662836 σ := by
  intro i
  obtain ⟨e, he⟩ := hσ i
  have w428092 : (map (algebraMap S.k S.E) (σ i)).IsHomogeneous e := he.map _
  have hE : v178736 fun i => map (algebraMap S.k S.E) (σ i) := fun i =>
    ⟨(hσ i).choose, (hσ i).choose_spec.map _⟩
  have h1 : aeval P₀.1.rep (map (algebraMap S.k S.E) (σ i)) = 0 :=
    ((w473788.v294081.v753664.w660725 hE h₀).2 fun j => by rw [aeval_map_algebraMap]; exact w645331 j) i
  have h2 := hp _ e w428092 h1
  rwa [aeval_map_algebraMap] at h2

section Val
variable {K F : Type} [Field K] [Field F] (zp : w439130.V.v294081 K F)

theorem w557432 {a : K} (h : a ∈ zp.A) : zp.val a = zp.φ ⟨a, h⟩ := by
  simp [w439130.V.v294081.val, h]

theorem w921950 {σ : Type} (P : MvPolynomial σ ℤ) {u : σ → K} (hu : ∀ j, u j ∈ zp.A) :
    aeval u P ∈ zp.A ∧ zp.val (aeval u P) = aeval (fun j => zp.val (u j)) P := by
  let u' : σ → zp.A := fun j => ⟨u j, hu j⟩
  have h1 : aeval u P = zp.A.subtype (aeval u' P) := by
    have := MvPolynomial.comp_aeval_apply (f := u') zp.A.subtype.toIntAlgHom P
    simpa [u'] using this.symm
  refine ⟨h1 ▸ (aeval u' P).2, ?_⟩
  rw [w557432 zp (h1 ▸ (aeval u' P).2)]
  have h2 : (⟨aeval u P, h1 ▸ (aeval u' P).2⟩ : zp.A) = aeval u' P := Subtype.ext h1
  rw [h2]
  have := MvPolynomial.comp_aeval_apply (f := u') zp.φ.toIntAlgHom P
  simp only [RingHom.toIntAlgHom_apply] at this
  rw [this]
  congr 2
  funext j
  simp [u', w557432 zp (hu j)]

theorem v854966 {a b : K} (ha : a ∈ zp.A) (hb : b ∈ zp.A) : a + b ∈ zp.A ∧ zp.val (a + b) = zp.val a + zp.val b := by
  have := w921950 zp (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) (u := ![a, b]) (fun j => by fin_cases j <;> simpa)
  simpa using this

theorem v939105 {a b : K} (ha : a ∈ zp.A) (hb : b ∈ zp.A) : a * b ∈ zp.A ∧ zp.val (a * b) = zp.val a * zp.val b := by
  have := w921950 zp (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) (u := ![a, b]) (fun j => by fin_cases j <;> simpa)
  simpa using this

theorem v701206 {a b : K} (ha : a ∈ zp.A) (hb : b ∈ zp.A) : a - b ∈ zp.A ∧ zp.val (a - b) = zp.val a - zp.val b := by
  have := w921950 zp (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) (u := ![a, b]) (fun j => by fin_cases j <;> simpa)
  simpa using this

theorem v767216 : zp.val 0 = 0 := by
  have := (w921950 zp (0 : MvPolynomial (Fin 0) ℤ) (u := Fin.elim0) (fun j => j.elim0)).2
  simpa using this

theorem v511997 : zp.val 1 = 1 := by
  have := (w921950 zp (1 : MvPolynomial (Fin 0) ℤ) (u := Fin.elim0) (fun j => j.elim0)).2
  simpa using this

theorem v122144 {a : K} (ha : a ∈ zp.A) (hi : a⁻¹ ∈ zp.A) : zp.val a⁻¹ = (zp.val a)⁻¹ := by
  by_cases h0 : a = 0
  · simp [h0, v767216]
  · have h := (v939105 zp ha hi).2
    rw [mul_inv_cancel₀ h0, v511997] at h
    exact (eq_inv_of_mul_eq_one_right h.symm)

theorem v082918 {β : Type} (s : Finset β) (f : β → K) (hf : ∀ j ∈ s, f j ∈ zp.A) :
    ∑ j ∈ s, f j ∈ zp.A ∧ zp.val (∑ j ∈ s, f j) = ∑ j ∈ s, zp.val (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [v767216] using zp.A.zero_mem
  | insert j s hj ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have h := v854966 zp (hf j (Finset.mem_insert_self j s)) ih'.1
    exact ⟨h.1, by rw [h.2, ih'.2]⟩

theorem w722807 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ zp.A) :
    M.det ∈ zp.A ∧ zp.val M.det = (Matrix.of fun i j => zp.val (M i j)).det := by
  let M' : Matrix n n zp.A := fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = zp.A.subtype M'.det := by
    rw [RingHom.map_det]; rfl
  refine ⟨h1 ▸ M'.det.2, ?_⟩
  rw [w557432 zp (h1 ▸ M'.det.2)]
  have h2 : (⟨M.det, h1 ▸ M'.det.2⟩ : zp.A) = M'.det := Subtype.ext h1
  rw [h2, RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, w557432 zp (hM i j)]
  rfl

end Val

theorem w793092 {σ : Type} (i : σ) : v992012 1 (X i - 1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp), ?_⟩
  have hs : (X i - 1 : MvPolynomial σ ℤ).support ⊆ {Finsupp.single i 1, 0} := by
    intro a ha
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_X', coeff_one] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push_neg at h
    simp [Ne.symm h.1, Ne.symm h.2] at ha
  rw [Finset.sum_subset hs (fun a _ ha => by rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero])]
  have w713276 : (Finsupp.single i 1 : σ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  rw [Finset.sum_pair w713276]
  simp [coeff_sub, coeff_X', coeff_one, w713276, Ne.symm w713276]

theorem w077248 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : w854558 g y x)
    (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, hz⟩


theorem w721313 {σ : Type} (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simp

theorem w814784 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) (hg : g ≤ g') :
    v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : w854558 g y 0 :=
  ⟨X none, X_ne_zero _, w814784 (w721313 none) hg, by simp⟩

theorem w354289 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : w854558 g y 1 := by
  classical
  refine ⟨X none - 1, fun h => ?_, w814784 (w793092 none) hg, by simp⟩
  have := congrArg (eval fun _ => (0 : ℤ)) h
  simp at this

theorem w487428 {K F : Type} [Field K] [Field F] (zp : w439130.V.v294081 K F) {r : ℕ} (Λ : Finset (Fin (r + 1)))
    (b : Fin (r + 1)) (ξ cf : Fin (r + 1) → K) (D : K → K) (D₀ : F → F) (hξ : ∀ l, ξ l ∈ zp.A)
    (hb : (ξ b)⁻¹ ∈ zp.A) (hl : ∀ l ∈ Λ, (ξ l)⁻¹ ∈ zp.A) (hc : ∀ l, cf l ∈ zp.A)
    (hD : ∀ a ∈ zp.A, D a ∈ zp.A ∧ zp.val (D a) = D₀ (zp.val a)) :
    w252018 Λ b ξ cf D ∈ zp.A ∧
      zp.val (w252018 Λ b ξ cf D) = w252018 Λ b (fun l => zp.val (ξ l)) (fun l => zp.val (cf l)) D₀ := by
  have hq : ∀ l, ξ l / ξ b ∈ zp.A ∧ zp.val (ξ l / ξ b) = zp.val (ξ l) / zp.val (ξ b) := fun l => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← v122144 zp (hξ b) hb]
    exact v939105 zp (hξ l) hb
  have w220495 : ∀ l, (if l ∈ Λ then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)) ∈ zp.A ∧
      zp.val (if l ∈ Λ then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)) =
        if l ∈ Λ then D₀ (zp.val (ξ l) / zp.val (ξ b)) / (zp.val (ξ l) / zp.val (ξ b))
        else D₀ (zp.val (ξ l) / zp.val (ξ b)) := fun l => by
    obtain ⟨hDA, w675665⟩ := hD _ (hq l).1
    split_ifs with w355081
    · have hinv : (ξ l / ξ b)⁻¹ = ξ b * (ξ l)⁻¹ := by rw [inv_div, div_eq_mul_inv]
      have w050955 : (ξ l / ξ b)⁻¹ ∈ zp.A := hinv ▸ (v939105 zp (hξ b) (hl l w355081)).1
      rw [show D (ξ l / ξ b) / (ξ l / ξ b) = D (ξ l / ξ b) * (ξ l / ξ b)⁻¹ from div_eq_mul_inv _ _,
        show D₀ (zp.val (ξ l) / zp.val (ξ b)) / (zp.val (ξ l) / zp.val (ξ b)) =
          D₀ (zp.val (ξ l) / zp.val (ξ b)) * (zp.val (ξ l) / zp.val (ξ b))⁻¹ from div_eq_mul_inv _ _]
      refine ⟨(v939105 zp hDA w050955).1, ?_⟩
      rw [(v939105 zp hDA w050955).2, v122144 zp (hq l).1 w050955, w675665, (hq l).2]
    · exact ⟨hDA, by rw [w675665, (hq l).2]⟩
  unfold w252018
  have hs := v082918 zp Finset.univ
    (fun l => cf l * (if l ∈ Λ then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)))
    (fun l _ => (v939105 zp (hc l) (w220495 l).1).1)
  refine ⟨hs.1, hs.2.trans (Finset.sum_congr rfl fun l _ => ?_)⟩
  rw [(v939105 zp (hc l) (w220495 l).1).2, (w220495 l).2]

end w668010

open w668010 in
theorem w539312 : w668010 := by
  intro hSI G G' G'' w513829 hJ' hT w333706 w051453 S g p ι' _ σ c hσ w720662 hcard w431856 hdc z P hPz w365465
  classical
  obtain ⟨o, w122053, w884877⟩ := hPz.v283658
  have w566698 : z o ≠ 0 := fun h => w884877 (by simp [h])
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  let π : ι' ⊕ (Fin p × Fin (S.r + 1) × Fin (S.r + 1)) → MvPolynomial (Fin (S.r + 1)) S.k :=
    Sum.elim σ fun w855820 => c w855820.1 w855820.2.1 w855820.2.2
  have w165953 : ∀ i, (π i).totalDegree ≤ g := by
    rintro (i | ⟨i, b, l⟩)
    · exact w431856 i
    · exact hdc i b l
  let x : Fin (S.r + 1) → S.k := fun l => z l / z o
  let w879939 : w571038 π → S.E := fun j => algebraMap S.k S.E (w605156 π j)
  let w274113 : Fin (S.r + 1) → S.E := fun l => algebraMap S.k S.E (x l)
  have w462571 : 1 ≤ (g + 2) ^ (g + 2) := Nat.one_le_pow _ _ (by omega)
  obtain ⟨m, K, K₀, _, _, _, _, W, U, T, w545084, D, D₀, zp, hgm, w723505, hgen, hind, hsize, hD, hspec, w132038,
      hadj, w802162, w954169, w100591, w596079, w201816, w338755⟩ :=
    w333706 (Fintype.card (w571038 π) + g + (g + 2) ^ (g + 2)) (w571038 π) (Fin (S.r + 1)) S.E w879939 w274113
      (by simp only [Fintype.card_fin]; omega)
  letI : Algebra S.k K₀ := ((algebraMap S.E K₀).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E K₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have w864562 : w767388 G := w513829.1
  obtain ⟨hlt, -, -, hmono, w252694, w754179, -⟩ := w174552 G w864562
  have w237829 : m ≤ G^[25] m := by simpa using hmono 0 25 m m (by norm_num) le_rfl
  have w712313 : ∀ i, W i ∈ zp.A := fun i => (w338755 _ (w077248 (hsize i) w237829)).1
  have w133151 : ∀ i, zp.val (W i) = Sum.elim (fun j => algebraMap S.E K₀ (w879939 j)) w545084 i := by
    rintro (j | l)
    exacts [w100591 j, w596079 l]
  have w579418 : ∀ h, v992012 (G^[30] m) h → aeval (Sum.elim w879939 w274113) h = 0 → aeval W h = 0 :=
    fun h hb h0 => by_contra fun w713276 => w132038 h hb w713276 h0
  have hxE : P.v753664 w274113 := by
    have h := hPz.smul (inv_ne_zero w884877)
    convert h using 1
    funext l
    simp [w274113, x, div_eq_inv_mul]
  have w066722 : w274113 o = 1 := by simp [w274113, x, w566698]
  have w454221 : ∀ i, aeval w274113 (σ i) = 0 := (w473788.v294081.v753664.w660725 hσ hxE).1 w365465
  have w323166 : ∀ {e}, e ≤ m → e ≤ G^[30] m := fun he => he.trans (by simpa using hmono 0 30 m m (by norm_num) le_rfl)
  have w840286 : S.r ≤ g := by omega
  have hbu : ∀ i, v992012 m (w960936 π i) := fun i =>
    w814784 (w529437 π w165953 i)
      ((Nat.pow_le_pow_right (by omega : g + 2 > 0) (show S.r + 2 ≤ g + 2 by omega)).trans (by omega))
  have w938824 : W (.inr o) = 1 := by
    have h := w579418 (X (.inr o) - 1) (w814784 (w793092 _) (w323166 (by omega))) (by simp [w066722])
    simpa [sub_eq_zero] using h
  have w485397 : ∀ i, aeval W (w960936 π (.inl i)) = 0 := fun i => by
    refine w579418 _ (w814784 (hbu _) (w323166 le_rfl)) ?_
    · rw [show Sum.elim w879939 w274113 = Sum.elim (fun j => algebraMap S.k S.E (w605156 π j)) w274113 from rfl,
        w353581]
      exact w454221 i
  have w341390 : ∀ i, zp.val (aeval W (w960936 π i)) = aeval w545084 (π i) := fun i => by
    rw [(w921950 zp _ w712313).2, ← w353581 π i K₀ w545084]
    congr 2
    funext j
    rcases j with j | l
    · rw [w133151]; rfl
    · rw [w133151]; rfl
  have w756782 : w545084 o = 1 := by rw [← w596079 o, w938824, v511997]
  have w645331 : ∀ i, aeval w545084 (σ i) = 0 := fun i => by
    have h := w341390 (.inl i)
    rw [w485397 i, v767216] at h
    exact h.symm
  obtain ⟨μ, hμ⟩ := w720662
  have w076856 := hμ K₀ o w545084 w122053 w756782 w645331
  obtain ⟨P₀, hP₀⟩ := w473788.v294081.w345183 S.homogeneous w076856.1.2.2 ⟨o, w122053, by rw [w756782]; exact one_ne_zero⟩
  by_cases hst : ∃ D' : Derivation S.E K₀ K₀, D' ≠ 0 ∧
      w243684 (fun D : Derivation S.E K₀ K₀ => S.w911943 D (P₀ : S.G.v294081 K₀)) D'
  · left
    obtain ⟨D', w008639, hD'⟩ := hst
    have hinf := hSI S K₀ P₀ ⟨o, w545084, w076856.1, hP₀, hadj⟩ D' w008639 hD'
    refine ⟨S.w885065 P₀, hinf, fun b hb => ?_⟩
    have hPl : P ∈ S.w213036 P₀ := (w473788.v294081.w486827 hP₀ hxE w756782 w066722).2 w954169
    have h : b +ᵥ P ∈ S.w213036 P₀ := by
      rw [← AddAction.mem_stabilizer_iff.1 hb]
      exact Set.vadd_mem_vadd_set hPl
    rw [add_comm]
    exact w487425 S hσ hP₀ w645331 h
  · right
    push_neg at hst
    have w637352 : ∀ t t' : T, D₀ t (w545084 t') = if t = t' then 1 else 0 := by
      intro t t'
      have h := (w201816 t (W (.inr t')) (w712313 _)).2
      rw [w596079, (hD t).2 t'] at h
      rw [← h]
      split_ifs
      · exact v511997 zp
      · exact v767216 zp
    have w557112 : ∀ D' : Derivation S.E K₀ K₀, (∀ t : T, D' (w545084 t) = 0) → D' = 0 := by
      intro D' h0
      have halg := w802162.isAlgebraic_field
      ext a
      rw [Derivation.zero_apply]
      exact w671996.w715105 D' (by rintro _ ⟨t, rfl⟩; exact h0 t)
        (halg.isAlgebraic a)
    let V : Fin p → Fin (S.r + 1) → K₀ := fun i l => aeval w545084 (c i o l)
    have w365541 : ∀ (D' : Derivation S.E K₀ K₀) a, S.ω.v080867 a o w545084 D' = ∑ i, μ a i • ∑ l, V i l * D' (w545084 l) :=
      fun D' a => (w076856.2 D').1 a
    have w863052 : ∀ (D' : Derivation S.E K₀ K₀) a,
        S.w911943 D' (P₀ : S.G.v294081 K₀) a = ∑ i, μ a i • ∑ l, V i l * D' (w545084 l) :=
      fun D' a => (S.G.w326862 S.homogeneous a (D'.restrictScalars S.k) hP₀ w076856.1).trans (w365541 D' a)
    have hinj : ∀ D' : Derivation S.E K₀ K₀, (∀ i, ∑ l, V i l * D' (w545084 l) = 0) → D' = 0 := by
      intro D' h0
      refine w557112 D' fun t => ?_
      exact S.spanning K₀ o w545084 w076856.1 (D'.restrictScalars S.k) (fun a => (w365541 D' a).trans (by simp [h0])) t
    have w860526 : ∀ D' : Derivation S.E K₀ K₀, (∀ u : Derivation S.E K₀ K₀, ∃ s : Derivation S.E K₀ K₀,
        ∀ i, D' (∑ l, V i l * u (w545084 l)) = ∑ l, V i l * s (w545084 l)) → D' = 0 := by
      intro D' h
      by_contra w713276
      refine hst D' w713276 fun u => ?_
      obtain ⟨s, hs⟩ := h u
      refine ⟨s, funext fun a => ?_⟩
      show D' (S.w911943 u (P₀ : S.G.v294081 K₀) a) = S.w911943 s (P₀ : S.G.v294081 K₀) a
      rw [w863052, w863052, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.map_smul, hs i]
    obtain ⟨J, w632629, w758730⟩ := w435381 (fun t : T => w545084 t) D₀ w637352 w557112 V w545084 hinj w860526
    let q : Fin p → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (w571038 π ⊕ Fin (S.r + 1)) ℤ :=
      fun i b l => w960936 π (.inr (i, b, l))
    obtain ⟨⟨w571516, w890316, -, -, -, -, -, w188932, -⟩, -⟩ := hT
    let B : w198150 :=
      { K := K, τ := U ⊕ T, y := Sum.elim (fun j : U => W (.inl j)) fun t : T => W (.inr t), indep := hind }
    have hlift : ∀ {i j x : ℕ}, i ≤ j → x ≤ G^[i] m → x ≤ G^[j] m := fun hij hx =>
      hx.trans (hmono _ _ m m hij le_rfl)
    have hm1 : 1 ≤ m := by omega
    have w990578 : Fintype.card (U ⊕ T) ≤ m := by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
      have h1 := Finset.card_le_univ U
      have h2 := Finset.card_le_univ T
      simp only [Fintype.card_fin] at h2
      omega
    let w : (w571038 π ⊕ Fin (S.r + 1)) ⊕ (T × (w571038 π ⊕ Fin (S.r + 1))) → K :=
      Sum.elim W fun p => D p.1 (W p.2)
    have w400433 : ∀ i, w913216 1 w (W i) := fun i => by
      simpa [w] using w968304 (w := w) (w721313 (Sum.inl i))
    have w989692 : ∀ (t : T) i, w913216 1 w (D t (W i)) := fun t i => by
      simpa [w] using w968304 (w := w) (w721313 (Sum.inr (t, i)))
    have w295358 : ∀ j, w854558 (G m) B.y (w j) := by
      rintro (i | ⟨t, i⟩)
      · exact w077248 (hsize i) (hlt m).le
      · refine w188932 B m (D t) (W i) ⟨w990578, w990578, ?_⟩ (hsize i)
        rintro (j | t')
        · simp only [B, Sum.elim_inl, (hD t).1 j]
          exact w568469 _ hm1
        · simp only [B, Sum.elim_inr, (hD t).2 t']
          split_ifs
          exacts [w354289 _ hm1, w568469 _ hm1]
    have w912953 : ∀ {i : ℕ}, i ≤ 24 → G (G^[i] m) ≤ G^[25] m := fun hi => by
      rw [← Function.iterate_succ_apply' G]
      exact hmono _ _ m m (by omega) le_rfl
    have w692249 : ∀ e N, N ≤ G^[8] m → w913216 N w e → w854558 (G (G^[9] m)) B.y e := fun e N hN hq =>
      (w890316 B (G^[9] m) _).1 w e (fun j => w077248 (w295358 j) (hlift (i := 1) (by omega) le_rfl))
        (w326829 hq (hlift (i := 8) (by omega) hN))
    have hA : ∀ e, w854558 (G (G^[9] m)) B.y e → e ∈ zp.A ∧ (e ≠ 0 → zp.val e ≠ 0) := fun e he =>
      w338755 e (w077248 he (w912953 (by omega)))
    set C₁ := 2 ^ m * (m * 2 + m + 1) with hC₁
    have hN : 2 * ((S.r + 1) * (C₁ + 10)) + 1 ≤ G^[8] m := by
      have a0 : m ≤ G^[0] m := le_rfl
      have w277002 : 1 ≤ G^[0] m := hm1
      have a1 : 2 ^ m ≤ G^[1] m := (w252694 0 m m m a0 a0).2.2.2.1
      have w317265 : m + m ≤ G^[1] m := (w252694 0 m m m a0 a0).1
      have a2 : m + m + m ≤ G^[2] m := (w252694 1 m _ _ w317265 (hlift (by norm_num) a0)).1
      have a3 : m * 2 + m + 1 ≤ G^[3] m := by
        have := (w252694 2 m _ 1 a2 (hlift (by norm_num) w277002)).1
        calc m * 2 + m + 1 = m + m + m + 1 := by ring
          _ ≤ _ := this
      have w560602 : C₁ ≤ G^[4] m := (w252694 3 m _ _ (hlift (by norm_num) a1) a3).2.1
      have w531508 : C₁ + 10 ≤ G^[5] m :=
        (w252694 4 m _ _ w560602 (hlift (i := 3) (by norm_num) ((by norm_num : 10 ≤ 10 ^ 9).trans (w754179 m)))).1
      have w142267 : S.r + 1 ≤ G^[5] m := hlift (i := 1) (by norm_num) ((by omega : S.r + 1 ≤ m + m).trans w317265)
      have a7 : (S.r + 1) * (C₁ + 10) ≤ G^[6] m := (w252694 5 m _ _ w142267 w531508).2.1
      have w955566 : 2 * ((S.r + 1) * (C₁ + 10)) ≤ G^[7] m := by
        have := (w252694 6 m _ _ a7 a7).1
        rwa [← two_mul] at this
      exact (w252694 7 m _ 1 w955566 (hlift (by norm_num) w277002)).1
    have w234854 : ∀ (P : MvPolynomial (w571038 π ⊕ Fin (S.r + 1)) ℤ), v992012 m P →
        ∀ u : w571038 π ⊕ Fin (S.r + 1) → K, (∀ j, w913216 2 w (u j)) → w913216 C₁ w (aeval u P) :=
      fun P hP u hu => w493349 hP u hu
    have w734668 : ∀ i (t : T), w913216 ((S.r + 1) * (C₁ + 10)) w
        (∑ l, aeval W (w960936 π (.inr (i, o, l))) * D t (W (.inr l))) := fun i t => by
      have h := w910698 (N := C₁ + 9) Finset.univ
        (fun l => aeval W (w960936 π (.inr (i, o, l))) * D t (W (.inr l))) fun l _ =>
          w326829 (w986659 (w234854 _ (hbu _) W fun j => w326829 (w400433 j) (by norm_num))
            (w989692 t _)) (by omega)
      simpa using h
    have hentry : ∀ i (t : T), (∑ l, aeval W (w960936 π (.inr (i, o, l))) * D t (W (.inr l))) ∈ zp.A ∧
        zp.val (∑ l, aeval W (w960936 π (.inr (i, o, l))) * D t (W (.inr l))) =
          ∑ l, V i l * D₀ t (w545084 l) := fun i t => by
      have hm : ∀ l, aeval W (w960936 π (.inr (i, o, l))) * D t (W (.inr l)) ∈ zp.A ∧
          zp.val (aeval W (w960936 π (.inr (i, o, l))) * D t (W (.inr l))) = V i l * D₀ t (w545084 l) := fun l => by
        have h1 := (w921950 zp (w960936 π (.inr (i, o, l))) w712313).1
        have h2 := w201816 t _ (w712313 (.inr l))
        refine ⟨(v939105 zp h1 h2.1).1, ?_⟩
        rw [(v939105 zp h1 h2.1).2, h2.2, w596079, w341390]
        rfl
      have hs := v082918 zp Finset.univ _ fun l _ => (hm l).1
      exact ⟨hs.1, hs.2.trans (Finset.sum_congr rfl fun l _ => (hm l).2)⟩
    let w413455 : Option T → K := fun s =>
      (Matrix.of fun t t' : T => ∑ l, aeval W (w960936 π (.inr (J s t, o, l))) * D t' (W (.inr l))).det
    let f₀ : Option T → K₀ := fun s => (Matrix.of fun t t' : T => ∑ l, V (J s t) l * D₀ t' (w545084 l)).det
    have hfA : ∀ s, w413455 s ∈ zp.A ∧ zp.val (w413455 s) = f₀ s := fun s => by
      have h := w722807 zp _ fun t t' => (hentry (J s t) t').1
      refine ⟨h.1, h.2.trans ?_⟩
      congr 1
      ext t t'
      exact (hentry _ _).2
    have w029106 : w413455 none ≠ 0 := fun h0 => w632629 ((hfA none).2.symm.trans (by rw [h0, v767216]))
    have w983910 : (w413455 none)⁻¹ ∈ zp.A := by
      have he : ∀ t t' : T, w854558 (G (G^[9] m)) B.y
          (∑ l, aeval W (w960936 π (.inr (J none t, o, l))) * D t' (W (.inr l))) := fun t t' =>
        w692249 _ ((S.r + 1) * (C₁ + 10)) (le_trans (by omega) hN) (w734668 _ _)
      have w557112 := (w890316 B (G (G^[9] m)) T).2 (Matrix.of fun t t' : T =>
        ∑ l, aeval W (w960936 π (.inr (J none t, o, l))) * D t' (W (.inr l)))
        (by
          have h1 := Finset.card_le_univ T
          simp only [Fintype.card_fin] at h1
          have h2 : m ≤ G (G^[9] m) := by
            rw [← Function.iterate_succ_apply' G]
            exact hlift (i := 0) (Nat.zero_le _) le_rfl
          rw [Fintype.card_coe]
          omega)
        fun t t' => he t t'
      have hinv := (w571516 B _ _ _ w557112 w557112).2.2.2.1
      exact (w338755 _ (w077248 hinv (by
        rw [← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply' G]
        exact hmono _ _ m m (by omega) le_rfl))).1
    have w083319 : (Matrix.of fun s t : T => D t (w413455 (some s) / w413455 none)).det ≠ 0 := by
      have hq : ∀ (s t : T), D t (w413455 (some s) / w413455 none) ∈ zp.A ∧
          zp.val (D t (w413455 (some s) / w413455 none)) = D₀ t (f₀ (some s) / f₀ none) := fun s t => by
        have h1 : w413455 (some s) / w413455 none ∈ zp.A ∧ zp.val (w413455 (some s) / w413455 none) = f₀ (some s) / f₀ none := by
          rw [div_eq_mul_inv, div_eq_mul_inv, ← (hfA _).2, ← (hfA none).2, ← v122144 zp (hfA none).1 w983910]
          exact v939105 zp (hfA _).1 w983910
        have h2 := w201816 t _ h1.1
        exact ⟨h2.1, h2.2.trans (by rw [h1.2])⟩
      intro h0
      have h2 := (w722807 zp (Matrix.of fun s t : T => D t (w413455 (some s) / w413455 none)) fun s t => (hq s t).1).2
      rw [h0, v767216] at h2
      refine w758730 (Eq.trans ?_ h2.symm)
      congr 1
      ext s t
      exact ((hq s t).2).symm
    have w997551 : ∀ b, W (.inr b) ≠ 0 → (∀ l ∈ S.ω.Λ b, W (.inr l) ≠ 0) ∧ ∀ i (t : T),
        ∑ l, aeval W (w960936 π (.inr (i, o, l))) * D t (W (.inr l)) =
          w252018 (S.ω.Λ b) b (fun l => W (.inr l))
            (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
              (w960936 π (.inr (i, b, l)))) (D t) := by
      intro b hb
      have w055743 : w545084 b ≠ 0 := by
        rw [← w596079 b]
        exact (w338755 _ (w077248 (hsize _) w237829)).2 hb
      have hunit := S.ω.unit K₀ w545084 w076856.1.2.2 ⟨o, w122053, by rw [w756782]; exact one_ne_zero⟩ b w055743
      have w308160 : ∀ l ∈ S.ω.Λ b, W (.inr l) ≠ 0 := fun l hl h0 => hunit l hl (by rw [← w596079 l, h0, v767216])
      have w327229 : ∀ j, (W (.inr j))⁻¹ ∈ zp.A := fun j =>
        (w338755 _ (w077248 (w571516 B m _ _ (hsize (.inr j)) (hsize (.inr j))).2.2.2.1
          (hlift (i := 1) (by omega) le_rfl))).1
      refine ⟨w308160, fun i t => ?_⟩
      by_contra w713276
      have w970366 : ∀ l, aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
          (w960936 π (.inr (i, b, l))) ∈ zp.A ∧
          zp.val (aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
            (w960936 π (.inr (i, b, l)))) = aeval (fun j => w545084 j / w545084 b) (c i b l) := fun l => by
        have hu : ∀ j, (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) j ∈ zp.A ∧
            zp.val ((Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) j) =
              Sum.elim (fun j => algebraMap S.k K₀ (w605156 π j)) (fun j => w545084 j / w545084 b) j := by
          rintro (j | j)
          · exact ⟨w712313 _, by rw [Sum.elim_inl, w100591]; rfl⟩
          · simp only [Sum.elim_inr]
            rw [div_eq_mul_inv, div_eq_mul_inv, ← w596079, ← w596079, ← v122144 zp (w712313 _) (w327229 b)]
            exact v939105 zp (w712313 _) (w327229 b)
        have h := w921950 zp (w960936 π (.inr (i, b, l))) (fun j => (hu j).1)
        refine ⟨h.1, h.2.trans ?_⟩
        rw [show (fun j => zp.val ((Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) j)) =
          Sum.elim (fun j => algebraMap S.k K₀ (w605156 π j)) (fun j => w545084 j / w545084 b) from funext fun j => (hu j).2]
        exact w353581 π _ K₀ _
      have w207605 := w487428 zp (S.ω.Λ b) b (fun l => W (.inr l)) _ (D t) (D₀ t) (fun l => w712313 _)
        (w327229 b) (fun l _ => w327229 l) (fun l => (w970366 l).1) (fun a ha => w201816 t a ha)
      have w403622 := hentry i t
      have w144612 : ∀ l, zp.val (aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
          (w960936 π (.inr (i, b, l)))) = aeval (fun j => w545084 j / w545084 b) (c i b l) := fun l => (w970366 l).2
      have w107972 : zp.val ((∑ l, aeval W (w960936 π (.inr (i, o, l))) * D t (W (.inr l))) -
          w252018 (S.ω.Λ b) b (fun l => W (.inr l))
            (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
              (w960936 π (.inr (i, b, l)))) (D t)) = 0 := by
        rw [(v701206 zp w403622.1 w207605.1).2, w403622.2, w207605.2]
        simp only [w596079, w144612]
        rw [sub_eq_zero]
        exact (w076856.2 (D₀ t)).2 i b w055743
      have w146431 : ∀ l, w913216 2 w (W (.inr l) / W (.inr b)) := fun l => w770396 (w400433 _) (w400433 _) hb
      have w814094 : ∀ l, w913216 7 w (D t (W (.inr l) / W (.inr b))) := fun l => by
        rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, inv_pow, ← div_eq_inv_mul]
        exact w770396 (w257147 (w986659 (w400433 _) (w989692 t _)) (w986659 (w400433 _) (w989692 t _)))
          (by simpa [pow_two] using w986659 (w400433 (.inr b)) (w400433 (.inr b))) (pow_ne_zero 2 hb)
      have h2 : w913216 ((S.r + 1) * (C₁ + 10)) w (w252018 (S.ω.Λ b) b (fun l => W (.inr l))
            (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
              (w960936 π (.inr (i, b, l)))) (D t)) := by
        have w220495 : ∀ l, w913216 (C₁ + 9) w
            (aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) (w960936 π (.inr (i, b, l))) *
              (if l ∈ S.ω.Λ b then D t (W (.inr l) / W (.inr b)) / (W (.inr l) / W (.inr b))
                else D t (W (.inr l) / W (.inr b)))) := fun l => by
          refine w986659 (w234854 _ (hbu _) _ ?_) ?_
          · rintro (j | j)
            · exact w326829 (w400433 _) (by norm_num)
            · exact w146431 j
          · split_ifs with hl
            · exact w770396 (w814094 l) (w146431 l) (div_ne_zero (w308160 l hl) hb)
            · exact w326829 (w814094 l) (by norm_num)
        have h := w910698 Finset.univ _ fun l _ => w220495 l
        rw [Finset.card_univ, Fintype.card_fin] at h
        exact w326829 h (le_of_eq (by ring))
      have hq := w326829 (w257147 (w734668 i t) h2)
        (by omega : (S.r + 1) * (C₁ + 10) + (S.r + 1) * (C₁ + 10) + 1 ≤ 2 * ((S.r + 1) * (C₁ + 10)) + 1)
      exact (hA _ (w692249 _ _ hN hq)).2 (sub_ne_zero.2 w713276) w107972
    have key := w051453 m S.r p (w571038 π) K W U T D S.ω.Λ o q J
    dsimp only at key
    obtain ⟨h, w513270, w187950, hbound⟩ := key (by omega) hgen hind hsize hD (fun i b l => hbu _) w938824 w997551 w029106 w083319
    have hcomp : ∀ f : MvPolynomial (w571038 π ⊕ Fin (S.r + 1)) ℤ,
        aeval (Sum.elim w879939 w274113) f = algebraMap S.k S.E (aeval (Sum.elim (w605156 π) x) f) := fun f => by
      have := MvPolynomial.comp_aeval_apply (f := Sum.elim (w605156 π) x) (algebraMap S.k S.E).toIntAlgHom f
      simp only [RingHom.toIntAlgHom_apply] at this
      rw [this]
      congr 2
      funext j
      rcases j with j | l <;> rfl
    have w598211 : w440010 W (Sum.elim (w605156 π) x) := fun f hf => by
      have h1 := hspec f hf
      rw [hcomp] at h1
      exact (map_eq_zero_iff _ (algebraMap S.k S.E).injective).1 h1
    have w472420 : G m ≤ G^[30] m := by simpa using hmono 1 30 m m (by norm_num) le_rfl
    have w613789 : aeval (Sum.elim (w605156 π) x) h ≠ 0 := by
      intro h0
      exact w132038 h ⟨w513270.1.trans w472420, w513270.2.trans (Nat.pow_le_pow_right two_pos w472420)⟩ w187950
        (by rw [hcomp, h0, map_zero])
    obtain ⟨V, w525143, hV⟩ := w023228 S.ω z w122053 w566698
    have hb := hbound S.k (w605156 π) x w598211 w613789 V hV
    have hz : logHeight z = logHeight x := by
      rw [show x = (z o)⁻¹ • z from funext fun l => by simp [x, div_eq_inv_mul]]
      exact (logHeight_smul_eq_logHeight z (inv_ne_zero w566698)).symm
    have hsum : ∑ j, logHeight₁ (w605156 π j) =
        ∑ i, w913095 (σ i) + ∑ a, ∑ b, ∑ l, w913095 (c a b l) := by
      rw [w173940, Fintype.sum_sum_type]
      simp only [π, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
    obtain ⟨w417284, w688451⟩ := w164507 (d := finrank ℚ S.k) w513829 hJ' (w502778 hcard (by
      have := w067225 π w165953
      simpa [π, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using this)) w723505
    have hch : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, 0 ≤ w913095 q := fun q =>
      Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have hB : 0 ≤ ∑ i, w913095 (σ i) + ∑ a, ∑ b, ∑ l, w913095 (c a b l) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => hch _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hch _)
    have hbc := w522358 S.ω z
    have hd := w392457 S.k
    rw [hz, add_assoc (S.ω.w166049 z)]
    refine hb.trans (add_le_add ?_ ?_)
    · rw [hsum]
      calc (G m : ℝ) * (∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + _)
          ≤ G m * (S.ω.w166049 z + (∑ i, w913095 (σ i) + ∑ a, ∑ b, ∑ l, w913095 (c a b l))) :=
            mul_le_mul_of_nonneg_left (add_le_add w525143 le_rfl) (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast w417284) (add_nonneg hbc hB)
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast w688451) hd

end w387988.w430892
