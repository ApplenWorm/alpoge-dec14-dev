module
public import P.M48503
public import P.M56140

@[expose] public section

noncomputable section
namespace w387988.w430892.w192698
open MvPolynomial w439130.V.w618655

variable (S : w192698) {L : Type} [Field L] [CharZero L] [Algebra S.k L] {τ : Type} [Fintype τ]

private theorem w557044 {σ : Type} {t : σ → L} {g : ℕ} (h : w536890 g t) : 1 ≤ g := by
  obtain ⟨H, hH, hb, hz⟩ := h
  by_contra hg
  have h0 : H.totalDegree = 0 := by have := hb.1; omega
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at hz
  exact hH (by rw [h0, hz, map_zero])

theorem w794694 {g : ℕ} {θ : S.k} (hS : S.w534570 g θ) (y : τ → L) :
    w854558 g y (algebraMap S.k L θ) := by
  obtain ⟨_, hD, -⟩ := hS
  obtain ⟨μ, hμ, hb, hz⟩ := hD.2.1
  refine ⟨rename (fun _ : Unit => (none : Option τ)) μ, fun h => hμ ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
  · rw [aeval_rename]
    have : ((fun o : Option τ => o.elim (algebraMap S.k L θ) y) ∘ fun _ : Unit => (none : Option τ)) =
        algebraMap S.k L ∘ fun _ => θ := rfl
    rw [this, aeval_algebraMap_apply, hz, map_zero]

theorem w872400 {G : ℕ → ℕ} (hG : v074912.v801307 G) {g : ℕ} {y : τ → L} (hy : AlgebraicIndependent ℚ y)
    {n : Type} (w : n → L) (hw : ∀ i, w854558 g y (w i)) {a b : MvPolynomial n ℤ} (ha : v992012 g a)
    (hb : v992012 g b) (h0 : aeval w b ≠ 0) : w854558 (G g) y (aeval w a / aeval w b) :=
  (hG { K := L, τ := τ, y := y, indep := hy } g n).1 w _ hw ⟨a, b, ha, hb, h0, mul_div_cancel₀ _ h0⟩

private theorem w165220 {G : ℕ → ℕ} (hG : v074912.v801307 G) {g : ℕ} {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) {n : Type} (w : n → L) (hw : ∀ i, w854558 g y (w i))
    (a : Fin (S.r + 1) → MvPolynomial n ℤ) (ha : ∀ l, v992012 g (a l)) {P : S.G.v294081 L}
    (hP : P.v753664 fun l => aeval w (a l)) : ∃ o z, S.ω.w402805 o z ∧ P.v753664 z ∧ ∀ l, w854558 (G g) y (z l) := by
  obtain ⟨o, ho, h0⟩ := hP.v283658
  have hP' := hP.smul (inv_ne_zero h0)
  refine ⟨o, (aeval w (a o))⁻¹ • fun l => aeval w (a l), ⟨ho, ?_, fun i => hP'.v754373 S.homogeneous i⟩,
    hP', fun l => ?_⟩
  · simp [h0]
  · have := w872400 hG hy w hw (ha l) (ha o) h0
    simpa [div_eq_inv_mul] using this

theorem w819324 {G : ℕ → ℕ} (hG : v074912.v801307 G) {g : ℕ} {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) {P : S.G.v294081 L} {x : Fin (S.r + 1) → L} (hx : P.v753664 x)
    (hs : ∀ l, w854558 g y (x l)) :
    ∃ o z, S.ω.w402805 o z ∧ P.v753664 z ∧ ∀ l, w854558 (G g) y (z l) := by
  have h1 : 1 ≤ g := w557044 (hs 0)
  exact w165220 S hG hy x hs (fun l => X l) (fun l => (w721313 l).mono h1) (by simpa using hx)

private theorem w169569 (θ : S.k) (x : Fin (S.r + 1) ⊕ Fin (S.r + 1) → L)
    (q : MvPolynomial (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) ℤ) :
    aeval x (aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q :
        MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) =
      aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (algebraMap S.k L θ) x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem w821454 {G : ℕ → ℕ} (hG : v074912.v801307 G) {g m : ℕ} (hgm : g ≤ m) {θ : S.k}
    (hS : S.w534570 g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P Q : S.G.v294081 L}
    {x x' : Fin (S.r + 1) → L} (hx : P.v753664 x) (hx' : Q.v753664 x') (hs : ∀ l, w854558 m y (x l))
    (hs' : ∀ l, w854558 m y (x' l)) :
    ∃ o z, S.ω.w402805 o z ∧ (P - Q).v753664 z ∧ ∀ l, w854558 (G m) y (z l) := by
  obtain ⟨j, l₀, hj⟩ := S.G.complete L P Q x x' hx hx'
  obtain ⟨_, -, w947525⟩ := id hS
  choose q hq w221290 using w947525 j
  have hsub : (P - Q).v753664 fun l => aeval (Sum.elim x x') (S.G.law j l) := S.G.sound L P Q x x' hx hx' j l₀ hj
  have w117265 : (P - Q).v753664 fun l =>
      aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (algebraMap S.k L θ) (Sum.elim x x')) (q l) := by
    convert hsub using 2 with l
    rw [← w221290 l, w169569]
  refine w165220 S hG hy _ (fun o => ?_) q (fun l => (hq l).mono hgm) w117265
  rcases o with _ | i | i
  · exact (w794694 S hS y).mono hgm
  · exact hs i
  · exact hs' i

theorem w783457 {G : ℕ → ℕ} (hG : v074912.v801307 G) {g : ℕ} {θ : S.k} (hS : S.w534570 g θ)
    {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P Q : S.G.v294081 L} {x x' : Fin (S.r + 1) → L} (hx : P.v753664 x)
    (hx' : Q.v753664 x') (hs : ∀ l, w854558 g y (x l)) (hs' : ∀ l, w854558 g y (x' l)) :
    ∃ o z, S.ω.w402805 o z ∧ (P - Q).v753664 z ∧ ∀ l, w854558 (G g) y (z l) :=
  w821454 S hG le_rfl hS hy hx hx' hs hs'

private theorem w183391 {G : ℕ → ℕ} (hG : v074912.v801307 G) (hG' : w767388 G) {g m : ℕ} (hgm : g ≤ m)
    {θ : S.k} (hS : S.w534570 g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P : S.G.v294081 L}
    {x : Fin (S.r + 1) → L} (hx : P.v753664 x) (hs : ∀ l, w854558 m y (x l)) :
    ∃ o z, S.ω.w402805 o z ∧ (-P).v753664 z ∧ ∀ l, w854558 (G^[2] m) y (z l) := by
  obtain ⟨-, z, -, hz, hzs⟩ := w821454 S hG hgm hS hy hx hx hs hs
  have hm : m ≤ G m := (hG'.v269580 m).le
  obtain ⟨o, w, hw, w106157, hws⟩ := w821454 S hG (hgm.trans hm) hS hy hz hx hzs fun l => (hs l).mono hm
  exact ⟨o, w, hw, by simpa using w106157, hws⟩

private theorem v801555 {G : ℕ → ℕ} (hG : v074912.v801307 G) (hG' : w767388 G) {g m : ℕ} (hgm : g ≤ m)
    {θ : S.k} (hS : S.w534570 g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P Q : S.G.v294081 L}
    {x x' : Fin (S.r + 1) → L} (hx : P.v753664 x) (hx' : Q.v753664 x') (hs : ∀ l, w854558 m y (x l))
    (hs' : ∀ l, w854558 m y (x' l)) :
    ∃ o z, S.ω.w402805 o z ∧ (P + Q).v753664 z ∧ ∀ l, w854558 (G^[3] m) y (z l) := by
  obtain ⟨-, z, -, hz, hzs⟩ := w183391 S hG hG' hgm hS hy hx' hs'
  have hm : m ≤ G^[2] m := hG'.w016201 2 m
  obtain ⟨o, w, hw, w106157, hws⟩ := w821454 S hG (hgm.trans hm) hS hy hx hz (fun l => (hs l).mono hm) hzs
  exact ⟨o, w, hw, by simpa [sub_eq_add_neg] using w106157, hws⟩

theorem w651354 {G : ℕ → ℕ} (hG : v074912.v801307 G) (hG' : w767388 G) {g : ℕ} {θ : S.k}
    (hS : S.w534570 g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P : S.G.v294081 L} {x : Fin (S.r + 1) → L}
    (hx : P.v753664 x) (hs : ∀ l, w854558 g y (x l)) :
    ∃ o z, S.ω.w402805 o z ∧ (-P).v753664 z ∧ ∀ l, w854558 (G^[2] g) y (z l) :=
  w183391 S hG hG' le_rfl hS hy hx hs

theorem w630790 {G : ℕ → ℕ} (hG : v074912.v801307 G) (hG' : w767388 G) {g : ℕ} {θ : S.k}
    (hS : S.w534570 g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P Q : S.G.v294081 L}
    {x x' : Fin (S.r + 1) → L} (hx : P.v753664 x) (hx' : Q.v753664 x') (hs : ∀ l, w854558 g y (x l))
    (hs' : ∀ l, w854558 g y (x' l)) :
    ∃ o z, S.ω.w402805 o z ∧ (P + Q).v753664 z ∧ ∀ l, w854558 (G^[3] g) y (z l) :=
  v801555 S hG hG' le_rfl hS hy hx hx' hs hs'

private theorem w500072 {G : ℕ → ℕ} (hG : v074912.v801307 G) (hG' : w767388 G) {g : ℕ} {θ : S.k}
    (hS : S.w534570 g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) (n : ℕ)
    (P : Fin (n + 1) → S.G.v294081 L) (x : Fin (n + 1) → Fin (S.r + 1) → L) (hx : ∀ i, (P i).v753664 (x i))
    (hs : ∀ i l, w854558 g y (x i l)) :
    ∃ o z, S.ω.w402805 o z ∧ (∑ i, P i).v753664 z ∧ ∀ l, w854558 (G^[3 * (n + 1)] g) y (z l) := by
  induction n with
  | zero =>
    obtain ⟨o, z, hz, hPz, hzs⟩ := w819324 S hG hy (hx 0) (hs 0)
    refine ⟨o, z, hz, by simpa using hPz, fun l => (hzs l).mono ?_⟩
    exact hG'.w324033 (i := 1) (by norm_num) le_rfl
  | succ n ih =>
    obtain ⟨-, z, -, hz, hzs⟩ := ih (fun i => P i.castSucc) (fun i => x i.castSucc) (fun i => hx _) fun i => hs _
    have hm : g ≤ G^[3 * (n + 1)] g := hG'.w016201 _ g
    obtain ⟨o, w, hw, w106157, hws⟩ := v801555 S hG hG' hm hS hy hz (hx (Fin.last _)) hzs
      fun l => (hs _ l).mono hm
    refine ⟨o, w, hw, by rw [Fin.sum_univ_castSucc]; exact w106157, fun l => ?_⟩
    have e : 3 * (n + 1 + 1) = 3 + 3 * (n + 1) := by ring
    rw [e, Function.iterate_add_apply]
    exact hws l

theorem w370454 {G : ℕ → ℕ} (hG : v074912.v801307 G) (hG' : w767388 G) {g : ℕ} {θ : S.k}
    (hS : S.w534570 g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {n : ℕ} (hn : 0 < n)
    (P : Fin n → S.G.v294081 L) (x : Fin n → Fin (S.r + 1) → L) (hx : ∀ i, (P i).v753664 (x i))
    (hs : ∀ i l, w854558 g y (x i l)) :
    ∃ o z, S.ω.w402805 o z ∧ (∑ i, P i).v753664 z ∧ ∀ l, w854558 (G^[3 * n] g) y (z l) := by
  cases n with
  | zero => omega
  | succ n => exact w500072 S hG hG' hS hy n P x hx hs

theorem w388779 {G : ℕ → ℕ} (hG : v074912.v801307 G) (hG' : w767388 G) {g : ℕ} {θ : S.k}
    (hS : S.w534570 g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {m : ℕ} (hm : 0 < m) {P : S.G.v294081 L}
    {x : Fin (S.r + 1) → L} (hx : P.v753664 x) (hs : ∀ l, w854558 g y (x l)) :
    ∃ o z, S.ω.w402805 o z ∧ (m • P).v753664 z ∧ ∀ l, w854558 (G^[3 * m] g) y (z l) := by
  obtain ⟨o, z, h1, h2, h3⟩ := w370454 S hG hG' hS hy hm (fun _ => P) (fun _ => x) (fun _ => hx)
    fun _ => hs
  exact ⟨o, z, h1, by simpa using h2, h3⟩

theorem w987890 {G : ℕ → ℕ} (hG : v074912.v834387 G) (hG' : w767388 G) {g : ℕ} {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) (hτ : Fintype.card τ ≤ g) (x : Fin (S.r + 1) → L) (hr : S.r + 1 ≤ g)
    (hs : ∀ l, w854558 g y (x l)) :
    ∃ T : Finset (Fin (S.r + 1)), AlgebraicIndependent ℚ (fun t : T => x t) ∧
      ∀ l, w854558 (G g) (fun t : T => x t) (x l) := by
  classical
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun T : Finset (Fin (S.r + 1)) => AlgebraicIndepOn ℚ x (T : Set (Fin (S.r + 1))))
    Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [Finset.coe_empty]; exact algebraicIndependent_empty_type⟩⟩
  have hTi : AlgebraicIndepOn ℚ x (T : Set (Fin (S.r + 1))) := (Finset.mem_filter.1 hT).2
  refine ⟨T, hTi, fun l => ?_⟩
  by_cases hl : l ∈ T
  · refine ⟨X none - X (some ⟨l, hl⟩), sub_ne_zero.2 fun h => by simpa using X_injective h, ?_, by simp⟩
    exact ((w721313 _).v121055 (w721313 _)).mono (hG'.w188650 g |>.trans' (by omega))
  · refine hG { K := L, τ := τ, y := y, indep := hy } g (Option T) _ ⟨hτ, ?_, fun o => ?_⟩ fun hind => ?_
    · have : T.card ≤ S.r := by
        have := Finset.card_le_card (Finset.subset_univ T)
        have h2 : T ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ T, fun h => hl (h ▸ Finset.mem_univ l)⟩
        have := Finset.card_lt_card h2
        simp at this
        omega
      simp
      omega
    · rcases o with _ | t
      · exact hs l
      · exact hs t
    · have w592256 := (AlgebraicIndependent.option_iff.1 hind).2
      have w627888 : AlgebraicIndepOn ℚ x (insert l (T : Set (Fin (S.r + 1)))) :=
        hTi.insert (by rwa [Set.image_eq_range])
      have := hmax (insert l T) (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using w627888⟩)
      rw [Finset.card_insert_of_notMem hl] at this
      omega

theorem w588566 [Algebra S.E L] {n : Type} (x : n → L) :
    AlgebraicIndependent S.E x ↔ AlgebraicIndependent ℚ x := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  exact ⟨fun h => h.restrictScalars (algebraMap ℚ S.E).injective, fun h => h.extendScalars S.E⟩

end w387988.w430892.w192698
