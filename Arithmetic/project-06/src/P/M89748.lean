import P.M49271
import P.M37512
import P.M62920
import P.M23526
import P.M89437
import P.M62263
import P.M96831
import P.M24542

noncomputable section
namespace w439130.w906888.w487073.w451509
open NumberField Height MvPolynomial Module w439130.V
open w351061 (ht)
open w439130.V.w618655 (w767388 Lift v992012 w536890 w854558 w440010 v732650 w015344 v750023 w747220 w198150)
open w439130.V.w618655.Field (v686540 w133511)
open w439130.v262029.w374723.Field.v155653 (w183879 w610986 w973803 w541138 w167595 w025412
  w965172)
open Fintype (card)

private theorem w195268 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) (hg : g ≤ g') :
    v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem w244170 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : w854558 g y x)
    (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, w195268 hb hg, hx⟩

private theorem w986450 {τ F : Type} [CommRing F] {e e' : ℕ} {t : τ → F} (h : w536890 e t)
    (he : e ≤ e') : w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, w195268 hb he, hz⟩

private theorem w127561 {τ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : τ → F}
    (h : w739731 e r t) (he : e ≤ e') : w739731 e' r t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, hc, hz⟩

private theorem w592819 {g g' : ℕ} {X : v386368} {τ γ μ : Type} [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K}
    {c : γ → X.K} {w : μ → X.K} (h : v686540 g X y c w) (hg : g ≤ g') : v686540 g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => w244170 (h.size.1 j) hg,
    fun l => w244170 (h.size.2.1 l) hg, fun i => w244170 (h.size.2.2 i) hg⟩

private theorem w478010 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b * b + 2 * b ≤ G b := by
  calc b * b + 2 * b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem w016201 {G : ℕ → ℕ} (hG : w767388 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((by omega : G^[k] b ≤ G^[k] b * G^[k] b + 2 * G^[k] b).trans (w478010 hG _))

private theorem w324033 {G : ℕ → ℕ} (hG : w767388 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (w016201 hG k b'))

private theorem w616064 {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (w324033 hL.1 hi le_rfl).trans (hL.2 b)

private theorem w028071 {G : ℕ → ℕ} (hG : w767388 G) (k b : ℕ) : 2 * G^[k] b ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (by omega : 2 * G^[k] b ≤ G^[k] b * G^[k] b + 2 * G^[k] b).trans (w478010 hG _)

private theorem w717705 {G : ℕ → ℕ} (hG : w767388 G) {g : ℕ} {σ ν : Type} [Fintype σ] [DecidableEq σ]
    [Fintype ν] (B : Type) [Fintype B] (hB : card B ≤ card (σ → σ ⊕ ν)) (hg : card (σ ⊕ ν) ≤ g) :
    card σ + card B ≤ G g := by
  have hs : card σ ≤ g := by rw [Fintype.card_sum] at hg; omega
  have hP : card B ≤ (g + 2) ^ g := by
    refine hB.trans ?_
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hs)
  have h1 : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  calc card σ + card B ≤ g + (g + 2) ^ g := by omega
    _ ≤ (g + 2) ^ g * (g + 2) ^ 2 := by
      have h2 : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
      rw [h2]
      nlinarith [Nat.mul_le_mul_right g h1]
    _ = (g + 2) ^ (g + 2) := (pow_add _ _ _).symm
    _ ≤ G g := hG.2 g

private theorem w557432 {K F : Type} [Field K] [Field F] (z : v294081 K F) {a : K} (h : a ∈ z.A) :
    z.val a = z.φ ⟨a, h⟩ := by
  simp [v294081.val, h]

private theorem w812145 {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Field F] {x : ι → F}
    {v : σ → ι → F} {I : σ → ι} (h : w015344 x v I ≠ 0) (t : σ) : x (I t) ≠ 0 := by
  intro h0
  exact h (Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [h0])

private theorem w294624 {σ ι K F : Type} [Fintype σ] [DecidableEq σ] [Field K] [Field F] (z : v294081 K F)
    {x' : ι → K} {v' : σ → ι → K} {x : ι → F} {v : σ → ι → F} {I : σ → ι}
    (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (w573381 : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l)
    (hinv : ∀ t, (x' (I t))⁻¹ ∈ z.A) (w713276 : w015344 x v I ≠ 0) :
    w015344 x' v' I ≠ 0 ∧ z.val (w015344 x' v' I) = w015344 x v I := by
  let M : Matrix σ σ z.A := Matrix.of fun s t => ⟨v' s (I t) * (x' (I t))⁻¹, z.A.mul_mem (w573381 s (I t)).1 (hinv t)⟩
  have w557112 : w015344 x' v' I = (M.det : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    unfold w015344
    congr 1
    ext s t
    simp [M, div_eq_mul_inv]
  have w610844 : ∀ t, z.φ ⟨(x' (I t))⁻¹, hinv t⟩ = (x (I t))⁻¹ := by
    intro t
    have h0 : x' (I t) ≠ 0 := by
      intro h0
      have := (hx (I t)).2
      rw [h0, w557432 z z.A.zero_mem] at this
      exact w812145 w713276 t (by rw [← this]; exact map_zero z.φ)
    apply eq_inv_of_mul_eq_one_right
    rw [← (hx (I t)).2, w557432 z (hx (I t)).1, ← map_mul, ← map_one z.φ]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ h0)
  have w107972 : z.val (w015344 x' v' I) = w015344 x v I := by
    rw [w557112, w557432 z M.det.2, RingHom.map_det]
    unfold w015344
    congr 1
    ext s t
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M]
    rw [show (⟨v' s (I t) * (x' (I t))⁻¹, _⟩ : z.A) = ⟨v' s (I t), (w573381 s (I t)).1⟩ * ⟨(x' (I t))⁻¹, hinv t⟩ from rfl,
      map_mul, w610844, ← w557432 z (w573381 s (I t)).1, (w573381 s (I t)).2, div_eq_mul_inv]
  refine ⟨fun h0 => w713276 ?_, w107972⟩
  rw [← w107972, h0, w557432 z z.A.zero_mem]
  exact map_zero z.φ

private theorem w627024 {F B B' ι ι' : Type} [Field F] [NumberField F] {j : B → F} {u : B → ι → F}
    {a : InfinitePlace F → B} {b : FinitePlace F → B} {j' : B' → F} {u' : B' → ι' → F} {a' : InfinitePlace F → B'}
    {b' : FinitePlace F → B'} (ha : ∀ w, j (a w) = j' (a' w)) (hb : ∀ w, j (b w) = j' (b' w))
    (hu : ∀ w : FinitePlace F, (∃ i, w (u (b w) i) ≠ 1) ↔ ∃ i, w (u' (b' w) i) ≠ 1) :
    w449595 j u a b = w449595 j' u' a' b' := by
  unfold w449595
  congr 1
  · exact Finset.sum_congr rfl fun w _ => by rw [ha]
  · refine finsum_congr fun w => ?_
    rw [hb]
    congr 1
    classical
    exact if_congr (hu w) rfl rfl

private theorem w246151 {α β F : Type} [Field F] [NumberField F] {e : ℕ} {r : ℝ} (E : α ≃ β)
    {t : β → F} (h : w739731 e r (t ∘ E)) : w739731 e r t := by
  obtain ⟨H, hH, w795580, w774704, w000881⟩ := h
  refine ⟨rename E H, ?_, (totalDegree_rename_le _ _).trans w795580, fun d => ?_, ?_⟩
  · exact fun h0 => hH (rename_injective _ E.injective (h0.trans (map_zero _).symm))
  · have hd : (d.mapDomain E.symm).mapDomain E = d := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    rw [← hd, coeff_rename_mapDomain _ E.injective]
    exact w774704 _
  · rw [eval_rename]
    exact w000881

private theorem w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)


private theorem w040736 {γ τ K F : Type} [CommRing K] [CommRing F] {c' : γ → K} {x' : τ → K} {c : γ → F}
    {x : τ → F} (h : w440010 (Sum.elim c' x') (Sum.elim c x)) : w440010 x' x := by
  intro f hf
  have := h (rename Sum.inr f) (by rwa [aeval_rename, Sum.elim_comp_inr])
  rwa [aeval_rename, Sum.elim_comp_inr] at this

private theorem w635282 (w762939 : w249830) (G : ℕ → ℕ) (hG : w767388 G) (hL : w618655.v074912.v602443 G)
    (hSR : w395321 G) (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (S : v750023 σ) (X : v386368) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (v' : σ → σ ⊕ ν → X.K) (w065508 : Fin X.s ≃ S.T)
    (K₀ : Type) [Field K₀] [CharZero K₀] (ι : K₀ →+* X.K) (w107538 : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀))
    (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ) (hcard : card (σ ⊕ ν) ≤ g) (hT : ∀ i, X.T i = x' (.inl (w065508 i)))
    (hS : v686540 (G g) X (S.v456095 c' (x' ∘ .inl)) c' x')
    (w573381 : ∀ s l, w854558 (G^[5] g) (S.v456095 c' (x' ∘ .inl)) (v' s l))
    (w513829 : ∀ I, w854558 (G^[5] g) (S.v456095 c' (x' ∘ .inl)) (w015344 x' v' I))
    (hfg : (⊤ : IntermediateField ℚ K₀).FG) (hx₀ : ι ∘ x₀ = x')
    (hfr : ∀ I : σ → σ ⊕ ν, ι (w693344 w107538 (x₀ ∘ I ∘ e)) = w015344 x' v' I) :
    ∃ 𝒢 : Finset X.K, w133511 (G^[30] g) (S.v456095 c' (x' ∘ .inl)) 𝒢 ∧ (∀ s l, v' s l ∈ 𝒢) ∧
      ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
        ∀ (z : v294081 X.K F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), (∀ f ∈ 𝒢, f ∈ z.A) →
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) →
          (∀ s l, z.val (v' s l) = v s l) → w618655.w899219 g x v → v088870 (G^[60] g') F ≤ ∑ l, ht (x l) →
          (∀ j, G^[60] g' * ht (c j) ≤ ∑ l, ht (x l)) →
          w739731 (G^[60] g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i) := by
  classical
  have w147580 : G g ≤ G^[5] g := by simpa using w324033 hG (show 1 ≤ 5 by norm_num) (le_refl g)
  have hx' : ∀ l, x' l = ι (x₀ l) := fun l => (congrFun hx₀ l).symm
  let B := {I : σ → σ ⊕ ν // w015344 x' v' I ≠ 0}
  let u : B → Fin (card σ) → K₀ := fun I => x₀ ∘ I.1 ∘ e
  have w637405 : ∀ a i, ι (u a i) = x' (a.1 (e i)) := fun a i => (hx' _).symm
  have w909359 : ∀ a, ι (w693344 w107538 (u a)) = w015344 x' v' a.1 := fun a => hfr a.1
  have hT₀ : X.T = ι ∘ fun i => x₀ (.inl (w065508 i)) := funext fun i => by simp [hT, hx']
  have hnB : card σ + card B ≤ G^[5] g :=
    (w717705 hG B (Fintype.card_subtype_le _) hcard).trans w147580
  obtain ⟨w862875, w026968, hrel⟩ := hSR (G^[5] g) X (S.U ⊕ S.T) S.γ (σ ⊕ ν) (S.v456095 c' (x' ∘ .inl)) c' x'
    (w592819 hS w147580) K₀ hfg ι (card σ) w107538 (fun i => x₀ (.inl (w065508 i))) hT₀ B u hnB
    (fun a i => by rw [w637405]; exact w244170 (hS.size.2.1 _) w147580)
    (fun a => ⟨fun h0 => a.2 (by rw [← w909359, h0, map_zero]), by rw [w909359]; exact w513829 a.1⟩)
  let E : w198150 := { K := X.K, τ := S.U ⊕ S.T, y := S.v456095 c' (x' ∘ .inl), indep := hS.indep }
  have w691960 : ∀ l, w854558 (G^[6] g) (S.v456095 c' (x' ∘ .inl)) (x' l)⁻¹ := by
    intro l
    have h := (hL.1 E (G g) (x' l) (x' l) (hS.size.2.1 l) (hS.size.2.1 l)).2.2.2.1
    exact w244170 h (by simpa using w324033 hG (show 2 ≤ 6 by norm_num) (le_refl g))
  refine ⟨w862875 ∪ (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2) ∪ Finset.univ.image fun l => (x' l)⁻¹,
    ⟨?_, ?_⟩, fun s l => ?_, ?_⟩
  · have hs : card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
    have h1 := Finset.card_union_le (w862875 ∪ Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
      (Finset.univ.image fun l => (x' l)⁻¹)
    have h2 := Finset.card_union_le w862875 (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
    have h3 := Finset.card_image_le (s := (Finset.univ : Finset (σ × (σ ⊕ ν)))) (f := fun p => v' p.1 p.2)
    have h4 := Finset.card_image_le (s := (Finset.univ : Finset (σ ⊕ ν))) (f := fun l => (x' l)⁻¹)
    rw [Finset.card_univ, Fintype.card_prod] at h3
    rw [Finset.card_univ] at h4
    have h5 : card σ * card (σ ⊕ ν) + card (σ ⊕ ν) ≤ g * g + 2 * g :=
      by nlinarith [Nat.mul_le_mul hs hcard]
    have w911673 : g * g + 2 * g ≤ G^[6] g :=
      (w478010 hG g).trans (by  simpa using w324033 hG (show 1 ≤ 6 by norm_num) (le_refl g))
    have h7 : w862875.card ≤ G^[6] g := by
      have := w026968.1
      rwa [← Function.iterate_succ_apply' G 5] at this
    have w376869 : 2 * G^[6] g ≤ G^[7] g := w028071 hG 6 g
    have w004267 : G^[7] g ≤ G^[30] g := w324033 hG (by norm_num) le_rfl
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with (hf | ⟨p, rfl⟩) | ⟨l, rfl⟩
    · have := w026968.2 f hf
      rw [← Function.iterate_succ_apply' G 5] at this
      exact w244170 this (w324033 hG (by norm_num) le_rfl)
    · exact w244170 (w573381 p.1 p.2) (w324033 hG (by norm_num) le_rfl)
    · exact w244170 (w691960 l) (w324033 hG (by norm_num) le_rfl)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, l), Finset.mem_univ _, rfl⟩))
  intro F _ _ g' r hg' hr z x v c h𝒢 hx hc w920957 w021286 hdisc hcj
  obtain ⟨a₀, b₀, ha₀, hb₀, hlt⟩ := w021286
  have w360840 : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l := fun s l =>
    ⟨h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, l), Finset.mem_univ _, rfl⟩))),
      w920957 s l⟩
  have hinv : ∀ l, (x' l)⁻¹ ∈ z.A := fun l =>
    h𝒢 _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))
  have key : ∀ I, w015344 x v I ≠ 0 → w015344 x' v' I ≠ 0 ∧ z.val (w015344 x' v' I) = w015344 x v I :=
    fun I hI => w294624 z hx w360840 (fun t => hinv _) hI
  let a : InfinitePlace F → B := fun w => ⟨a₀ w, (key _ (ha₀ w)).1⟩
  let b : FinitePlace F → B := fun w => ⟨b₀ w, (key _ (hb₀ w)).1⟩
  set J := ∑ l, ht (x l) with w094489
  have w596599 : w449595 (fun β => z.val (ι (w693344 w107538 (u β)))) (fun β i => z.val (ι (u β i))) a b =
      w449595 (w015344 x v) (fun I s => x (I s)) a₀ b₀ := by
    refine w627024 (fun w => ?_) (fun w => ?_) (fun w => ?_)
    · rw [w909359]; exact (key _ (ha₀ w)).2
    · rw [w909359]; exact (key _ (hb₀ w)).2
    · simp only [w637405, (hx _).2]
      exact ⟨fun ⟨i, h⟩ => ⟨e i, h⟩, fun ⟨s, h⟩ => ⟨e.symm s, by simpa using h⟩⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL₁ : (finrank ℚ F : ℝ) * J = ∑ l, logHeight₁ (x l) := by
    rw [w094489, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by unfold ht; field_simp
  have w190606 : 0 ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have w199096 : (g : ℝ) ≤ G^[5] g := by exact_mod_cast w016201 hG 5 g
  have hineq : ∀ fs : ℝ, (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) < fs →
      (finrank ℚ F : ℝ) * J ≤ ((G^[5] g : ℕ) + 1 : ℝ) * fs := by
    intro fs w022506
    have hg1 : (0 : ℝ) < g + 1 := by positivity
    have hpos : 0 < fs := lt_of_le_of_lt (by positivity) w022506
    rw [hL₁]
    have : ∑ l, logHeight₁ (x l) < (g + 1) * fs := by
      rw [one_div, inv_mul_lt_iff₀ hg1] at w022506
      exact w022506
    nlinarith
  have w037644 : 0 ≤ J := Finset.sum_nonneg fun l _ => w552000 _
  have w967578 : 0 < r := by
    by_contra h
    replace h := not_lt.mp h
    have : (g' : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have w936681 : (G (G^[6] g') : ℝ) ≤ G^[60] g' := by
    rw [← Function.iterate_succ_apply' G 6]
    exact_mod_cast w324033 hG (by norm_num) le_rfl
  have w881007 := hrel F (G^[6] g') r ?_ ?_ z J (fun f hf => h𝒢 f (Finset.mem_union_left _ (Finset.mem_union_left _ hf)))
    (((w762939 F).2.1 _ _ (by exact_mod_cast w936681)).trans hdisc)
    (fun j => by rw [(hc j).2]; exact (mul_le_mul_of_nonneg_right w936681 (w552000 _)).trans (hcj j))
    (fun l => by rw [(hx l).2]; exact Finset.single_le_sum (fun i _ => w552000 (x i)) (Finset.mem_univ l))
    a b (by rw [w596599]; exact_mod_cast hineq _ hlt)
  · have w318454 : (fun i => z.val (X.T i)) = (fun i : S.T => x (.inl i)) ∘ w065508 :=
      funext fun i => by rw [hT]; exact (hx _).2
    rw [w318454, ← Function.iterate_succ_apply' G 5] at w881007
    obtain ⟨H, hH, w795580, w774704, w000881⟩ := w246151 w065508 w881007
    exact ⟨H, hH, w795580.trans (w324033 hG (by norm_num) le_rfl), w774704, w000881⟩
  · exact w324033 hG (by norm_num) hg'
  · have h1 : (g' : ℝ) ≤ G^[6] g' := by exact_mod_cast w016201 hG 6 g'
    nlinarith


theorem w627316 : w247632 := by
  intro w762939 w703352 G G' hL w080602 w082438 w252588 w755951 hSR g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c hT w552858 hV hdisc hc
  have hG := hL.1
  obtain ⟨X, c', x', w065508, w029736, w712974, hSp, w401770⟩ := w252588 g σ ν F ρ S x v c hcard hρ hS hT w552858
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · exact .inl (w986450 (w973803 G hG w080602 g σ ν F S X c' x' c x w712974 hSp hind)
      (w616064 hL (by norm_num) g))
  obtain ⟨v', hT', hv', w513829⟩ := w167595 G hG w080602 w082438 g σ ν ρ S X c' x' hcard hρ w712974 w401770
    (w610986 σ ν X.K F ρ x' x (w040736 hSp) hT.2.1)
  obtain ⟨K₀, _, _, ι, w107538, x₀, e, hFG, w169984, w083319⟩ := w965172 w183879 w703352 σ ν X.K ρ x' v' hT' hind
  obtain ⟨𝒢, w614938, w956333, hrel⟩ :=
    w635282 w762939 G hG w080602 hSR g σ ν S X c' x' v' w065508 K₀ ι w107538 x₀ e hcard w029736 w712974 hv' w513829 hFG w169984 w083319
  rcases w541138 G hG w080602 w755951 g σ ν S X c' x' 𝒢 w712974 w614938 F c x hSp with hE | ⟨z, w893298, w100591, hzx⟩
  · exact .inr (.inl (w986450 hE (w616064 hL (by norm_num) g)))
  have w107972 := w025412 w183879 σ ν X.K F ρ z x' v' x v hT' hT hzx fun s l => w893298 _ (w956333 s l)
  have hle : G^[60] g' ≤ G' g' := w616064 hL (by norm_num) g'
  refine .inr (.inr (w127561 (hrel F g' r hg' hr z x v c w893298 hzx w100591 w107972 hV ?_ ?_)
    (w616064 hL (by norm_num) g)))
  · exact ((w762939 F).2.1 _ _ hle).trans hdisc
  · exact fun j => (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (w552000 _)).trans (hc j)

end w439130.w906888.w487073.w451509
