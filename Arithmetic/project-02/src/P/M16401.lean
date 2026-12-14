module
public import P.M66245

@[expose] public section

noncomputable section
namespace w439130.V.w618655.Field
open w351061 NumberField Height MvPolynomial Module
open Fintype (card)

section Bounds
variable {G : ℕ → ℕ}

private theorem w424165 (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem w496146 (hG : w767388 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (hG.1.iterate i hb).trans (Function.monotone_iterate_of_id_le (w424165 hG) hij b')

private theorem w659456 {G' : ℕ → ℕ} (h : Lift G G') {k : ℕ} (hk : k ≤ 99) (b : ℕ) :
    G^[k] b ≤ G' b :=
  (w496146 h.1 hk le_rfl).trans (h.2 b)

private theorem w205599 (hG : w767388 G) {x y m : ℕ} (hx : x ≤ m) (hy : y ≤ m) :
    x + y ≤ G m := by
  have : x + y ≤ (m + 2) ^ 2 := by nlinarith
  exact this.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 m))

private theorem w634854 (hG : w767388 G) (g : ℕ) : g * g + g ≤ G g := by
  have : g * g + g ≤ (g + 2) ^ 2 := by nlinarith
  exact this.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g))

private theorem w489795 (hG : w767388 G) {g a b : ℕ} (ha : a ≤ g) (hb : b ≤ g) :
    a + b ^ a ≤ G g := by
  have h1 : b ^ a ≤ (g + 2) ^ g :=
    (Nat.pow_le_pow_left (by omega) a).trans (Nat.pow_le_pow_right (by omega) ha)
  have h2 : a ≤ (g + 2) ^ g :=
    (ha.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by omega) g)
  calc a + b ^ a ≤ 2 * (g + 2) ^ g := by omega
    _ ≤ (g + 2) ^ 2 * (g + 2) ^ g := Nat.mul_le_mul_right _ (by nlinarith)
    _ = (g + 2) ^ (g + 2) := by ring
    _ ≤ G g := hG.2 g

end Bounds

section w991617

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {a : K} {g g' : ℕ} (h : g ≤ g')
    (ha : w854558 g y a) : w854558 g' y a :=
  let ⟨H, h0, hb, hz⟩ := ha
  ⟨H, h0, w586498 h hb, hz⟩

private theorem w587752 {g g' : ℕ} (h : g ≤ g') {X : v386368} {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hs : v686540 g X y c w) :
    v686540 g' X y c w :=
  ⟨hs.indep, hs.base, hs.top, hs.card_le.trans h, fun j => w968506 h (hs.size.1 j),
    fun l => w968506 h (hs.size.2.1 l), fun i => w968506 h (hs.size.2.2 i)⟩

private theorem w260890 {τ κ K F : Type} [CommRing K] [CommRing F] {w : τ → K} {w' : τ → F}
    (h : w440010 w w') (f : κ → τ) : w440010 (w ∘ f) (w' ∘ f) := fun P hP => by
  rw [← aeval_rename] at hP ⊢
  exact h _ hP

private theorem w104209 {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : ι → R)
    (P : MvPolynomial ι ℤ) : f (aeval x P) = aeval (f ∘ x) P :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval (f := x) f.toIntAlgHom) P

private theorem w175696 {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → R) :
    (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det =
      aeval x (Matrix.of fun i j => pderiv (.inr j) (ρ i)).det := by
  rw [AlgHom.map_det]
  rfl

end w991617

section Point
variable {K F : Type} [Field K] [Field F]

private lemma w557432 (z : v294081 K F) {a : K} (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  unfold v294081.val
  simp [ha]

private lemma v767216 (z : v294081 K F) : z.val 0 = 0 := by
  rw [w557432 z (zero_mem z.A)]
  exact map_zero z.φ

private lemma v511997 (z : v294081 K F) : z.val 1 = 1 := by
  rw [w557432 z (one_mem z.A)]
  exact map_one z.φ

private lemma v245946 (z : v294081 K F) (m : ℤ) : z.val (m : K) = m := by
  rw [w557432 z (intCast_mem z.A m)]
  have : (⟨(m : K), intCast_mem z.A m⟩ : z.A) = (m : z.A) := Subtype.ext (by simp)
  rw [this, map_intCast]

private lemma v854966 (z : v294081 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [w557432 z (add_mem ha hb), w557432 z ha, w557432 z hb, ← map_add]
  rfl

private lemma v939105 (z : v294081 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [w557432 z (mul_mem ha hb), w557432 z ha, w557432 z hb, ← map_mul]
  rfl

private lemma v122144 (z : v294081 K F) {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp [v767216]
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [← v939105 z ha ha', mul_inv_cancel₀ h0, v511997]

private lemma v082918 (z : v294081 K F) {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v767216, zero_mem]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [v854966 z (hf a) ih.1, ih.2]⟩

private lemma w921950 (z : v294081 K F) {σ : Type} (w : σ → K) (hw : ∀ i, w i ∈ z.A)
    (P : MvPolynomial σ ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun i => z.val (w i)) P := by
  induction P using MvPolynomial.induction_on with
  | C m =>
    rw [aeval_C, aeval_C]
    simp only [algebraMap_int_eq, eq_intCast]
    exact ⟨intCast_mem z.A m, v245946 z m⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [v854966 z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hp.1 (hw i), by rw [v939105 z hp.1 (hw i), hp.2]⟩

private lemma w722807 (z : v294081 K F) {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (hM : ∀ i j, M i j ∈ z.A) : M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  let N : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hd : M.det = (N.det : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    rfl
  refine ⟨hd ▸ N.det.2, ?_⟩
  rw [hd, w557432 z N.det.2, RingHom.map_det]
  congr 1
  ext i j
  simp [N, w557432 z (hM i j)]

end Point

private theorem w083550 (F : Type) [Field F] [NumberField F] :
    0 < 1 + Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h1
  linarith

private theorem w552000 {F : Type} [Field F] [NumberField F] (a : F) : 0 ≤ ht a :=
  div_nonneg (zero_le_logHeight₁ a) (Nat.cast_nonneg _)

section Tangent
variable {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]

private theorem w653450 {K L : Type} [Field K] [Field L] (f : K →+* L)
    {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} {v : σ → σ ⊕ ν → K} (h : v732650 ρ x v) :
    v732650 ρ (f ∘ x) fun s l => f (v s l) := by
  obtain ⟨h0, w557112, w637352, hsum⟩ := h
  refine ⟨fun i => by rw [← w104209, h0, map_zero], ?_, fun s t => ?_, fun s i => ?_⟩
  · rw [w175696, ← w104209, ← w175696]
    exact (map_ne_zero f).2 w557112
  · beta_reduce
    rw [w637352]
    split_ifs <;> simp
  · simp_rw [← w104209, ← map_mul, ← map_sum, hsum, map_zero]

variable {K F : Type} [Field K] [Field F]

private theorem w660310 (z : v294081 K F) {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x' : σ ⊕ ν → K}
    {v' : σ → σ ⊕ ν → K} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} (hx : ∀ l, x' l ∈ z.A)
    (w573381 : ∀ s l, v' s l ∈ z.A) (hxv : ∀ l, z.val (x' l) = x l) (ht' : v732650 ρ x' v')
    (ht : v732650 ρ x v) :
    v732650 ρ x fun s l => z.val (v' s l) := by
  have hx' : (fun l => z.val (x' l)) = x := funext hxv
  refine ⟨ht.1, ht.2.1, fun s t => ?_, fun s i => ?_⟩
  · beta_reduce
    rw [ht'.2.2.1]
    split_ifs
    exacts [v511997 z, v767216 z]
  · have hP : ∀ l, aeval x' (pderiv l (ρ i)) ∈ z.A ∧
        z.val (aeval x' (pderiv l (ρ i))) = aeval x (pderiv l (ρ i)) := fun l => by
      rw [← hx']
      exact w921950 z x' hx _
    have hs := v082918 z Finset.univ (fun l => v' s l * aeval x' (pderiv l (ρ i)))
      fun l => mul_mem (w573381 s l) (hP l).1
    rw [ht'.2.2.2 s i, v767216] at hs
    rw [hs.2]
    exact Finset.sum_congr rfl fun l _ => by rw [v939105 z (w573381 s l) (hP l).1, (hP l).2]

private theorem w233452 (z : v294081 K F) {ι : Type} {x' : ι → K} {v' : σ → ι → K} {x : ι → F}
    {v : σ → ι → F} (hx : ∀ l, x' l ∈ z.A) (hinv : ∀ l, (x' l)⁻¹ ∈ z.A) (w573381 : ∀ s l, v' s l ∈ z.A)
    (hxv : ∀ l, z.val (x' l) = x l) (w920957 : ∀ s l, z.val (v' s l) = v s l) (I : σ → ι) :
    z.val (w015344 x' v' I) = w015344 x v I := by
  have hM : ∀ s t, (Matrix.of fun s t => v' s (I t) / x' (I t)) s t ∈ z.A := fun s t => by
    simp only [Matrix.of_apply, div_eq_mul_inv]
    exact mul_mem (w573381 _ _) (hinv _)
  rw [w015344, (w722807 z _ hM).2, w015344]
  congr 1
  ext s t
  simp only [Matrix.map_apply, Matrix.of_apply, div_eq_mul_inv]
  rw [v939105 z (w573381 _ _) (hinv _), v122144 z (hx _) (hinv _), hxv, w920957]

end Tangent

theorem w627316 : w247632 := by
  intro basis G G' hL w727006 quot fib point small g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v
    c w573381 hat w677666 hdisc hc
  classical
  have hG := hL.1
  obtain ⟨w496484, w129731, dependent, -, -, -, -, -, norm, -⟩ := w727006
  obtain ⟨X, c', x', T, hT, w240261, hspec, w579418⟩ := fib g σ ν F ρ S x v c hcard hρ hS w573381 hat
  let E : w198150 := { K := X.K, τ := S.U ⊕ S.T, y := S.v456095 c' (x' ∘ .inl), indep := w240261.indep }
  have hσ : card σ ≤ g := by
    have := Fintype.card_sum (α := σ) (β := ν)
    omega
  have w026236 : ∀ l, w854558 (G g) E.y (x' l) := w240261.size.2.1
  have w439582 := w240261.card_le
  have w839725 : g ≤ G g := w424165 hG g
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · left
    obtain ⟨H, w152520, w954584, w387121⟩ :=
      dependent E (G g) σ (x' ∘ .inl) ⟨by simp only [E]; omega, by omega, fun s => w026236 _⟩ hind
    exact ⟨H, w152520, w586498 (w659456 hL (k := 2) (by norm_num) g) w954584,
      w260890 hspec (Sum.inr ∘ Sum.inl) H w387121⟩
  let K₀ := gen x'
  let x'' : σ ⊕ ν → K₀ := fun l => ⟨x' l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  let ι : K₀ →+* X.K := algebraMap K₀ X.K
  have htop : gen x'' = ⊤ := K₀.lift_injective (by
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl)
  have hsx : w440010 x' x := w260890 hspec Sum.inr
  have w757466 : (Matrix.of fun i j => aeval x'' (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    intro h0
    apply w573381.2.1
    rw [w175696] at h0 ⊢
    refine hsx _ ?_
    have := congrArg ι h0
    rwa [w104209, map_zero] at this
  obtain ⟨w107538, htan⟩ := basis σ ν K₀ ρ x'' htop
    (fun i => ι.injective (by rw [w104209, map_zero]; exact w579418 i)) w757466
    (AlgebraicIndependent.of_comp K₀.val hind)
  have w169984 : ι ∘ x'' = x' := funext fun l => rfl
  let v' : σ → σ ⊕ ν → X.K := fun s l => ι (w107538 s (x'' l))
  have w867311 : v732650 ρ x' v' := w169984 ▸ w653450 ι htan
  obtain ⟨-, w008990, w602861⟩ := quot g σ ν X.K ρ x' v' hcard hρ w867311
  have w681677 : ∀ s l, w854558 (G (G g)) E.y (v' s l) :=
    fun s l => (w129731 E (G g) (σ ⊕ ν)).1 x' _ w026236 (w008990 s l)
  have w047370 : ∀ I, w854558 (G (G g)) E.y (w015344 x' v' I) :=
    fun I => (w129731 E (G g) (σ ⊕ ν)).1 x' _ w026236 (w602861 I)
  have w691960 : ∀ l, w854558 (G (G g)) E.y (x' l)⁻¹ :=
    fun l => (w496484 E (G g) _ _ (w026236 l) (w026236 l)).2.2.2.1
  let B := {I : σ → σ ⊕ ν // w015344 x' v' I ≠ 0}
  let e := Fintype.equivFin σ
  let w380100 := w107538.reindex e
  let u : B → Fin (card σ) → K₀ := fun β i => x'' (β.1 (e.symm i))
  have w083319 : ∀ β : B, ι (w693344 w380100 (u β)) = w015344 x' v' β.1 := by
    intro β
    rw [w693344, w015344, RingHom.map_det, ← Matrix.det_submatrix_equiv_self e.symm]
    congr 1
    ext a i
    simp [w380100, u, v', x'', ι, Basis.reindex_apply, map_div₀]
  have hB : card σ + card B ≤ G (G g) := by
    have h1 : card B ≤ card (σ ⊕ ν) ^ card σ :=
      (Fintype.card_subtype_le _).trans Fintype.card_fun.le
    have h2 := w489795 hG hσ hcard
    have h3 := w424165 hG (G g)
    omega
  have hFG : (⊤ : IntermediateField ℚ K₀).FG := by
    rw [← htop]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
  obtain ⟨𝒢, h𝒢, w740289⟩ := small (G (G g)) X (S.U ⊕ S.T) S.γ (σ ⊕ ν) E.y c' x'
    (w587752 (w424165 hG _) w240261) K₀ hFG ι (card σ) w380100 (fun i => x'' (.inl (T i)))
    (funext hT) B u hB
    (fun a i => w968506 (w424165 hG _) (w026236 _))
    fun a => ⟨fun h0 => a.2 (by rw [← w083319, h0, map_zero]), by rw [w083319]; exact w047370 _⟩
  let 𝒢' : Finset X.K := 𝒢 ∪ Finset.univ.image (fun p : σ × (σ ⊕ ν) => v' p.1 p.2) ∪
    Finset.univ.image fun l => (x' l)⁻¹
  have h1 : G g ≤ G (G g) := w424165 hG _
  have h2 : G (G g) ≤ G (G (G g)) := w424165 hG _
  have h3 : G (G (G g)) ≤ G (G (G (G g))) := w424165 hG _
  have w794032 : w133511 (G (G (G (G g)))) E.y 𝒢' := by
    refine ⟨?_, fun f hf => ?_⟩
    · have w456038 := Finset.card_union_le (𝒢 ∪ Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
        (Finset.univ.image fun l => (x' l)⁻¹)
      have w475049 := Finset.card_union_le 𝒢 (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
      have w303567 := Finset.card_image_le (s := (Finset.univ : Finset (σ × (σ ⊕ ν))))
        (f := fun p => v' p.1 p.2)
      have w824431 := Finset.card_image_le (s := (Finset.univ : Finset (σ ⊕ ν))) (f := fun l => (x' l)⁻¹)
      simp only [Finset.card_univ, Fintype.card_prod] at w303567 w824431
      have w353047 := Nat.mul_le_mul hσ hcard
      have w629055 := w634854 hG g
      have w839076 : 𝒢'.card ≤ G (G (G g)) + G (G (G g)) := by linarith [h𝒢.1]
      exact w839076.trans (w205599 hG le_rfl le_rfl)
    · simp only [𝒢', Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
      rcases hf with (hf | ⟨p, rfl⟩) | ⟨l, rfl⟩
      · exact w968506 h3 (h𝒢.2 f hf)
      · exact w968506 (h2.trans h3) (w681677 _ _)
      · exact w968506 (h2.trans h3) (w691960 _)
  have w887369 : E.w889322 (G (G (G (G g)))) (Sum.elim c' x') := by
    refine ⟨by simp only [E]; omega, by simp only [Fintype.card_sum] at w439582 ⊢; omega, ?_⟩
    rintro (j | l)
    · exact w968506 (h1.trans (h2.trans h3)) (w240261.size.1 j)
    · exact w968506 (h1.trans (h2.trans h3)) (w026236 l)
  obtain ⟨h, w513270, w767044, w167635⟩ := point E _ (S.γ ⊕ (σ ⊕ ν)) (Sum.elim c' x') 𝒢' w887369 w240261.top w794032
  by_cases hh : aeval (Sum.elim c x) h = 0
  ·
    right; left
    let w193074 : S.U ⊕ S.T → S.γ ⊕ (σ ⊕ ν) := Sum.elim (fun j => .inl j.1) fun i => .inr (.inl i.1)
    have hTm : Sum.elim c' x' ∘ w193074 = E.y := by
      funext j
      rcases j with j | j <;> rfl
    have hw : ∀ l, w854558 (G (G (G (G (G g))))) E.y (Sum.elim c' x' l) := by
      have h4 := w424165 hG (G (G (G (G g))))
      rintro (j | l)
      · exact w968506 (h1.trans (h2.trans (h3.trans h4))) (w240261.size.1 j)
      · exact w968506 (h1.trans (h2.trans (h3.trans h4))) (w026236 l)
    obtain ⟨H, w152520, w954584, hH⟩ := norm E _ _ (Sum.elim c' x') w193074 h hTm hw w513270 w767044
    refine ⟨H, w152520, w586498 (w659456 hL (k := 6) (by norm_num) g) w954584, ?_⟩
    have w559697 : Sum.elim c x ∘ w193074 = S.v456095 c (x ∘ .inl) := by
      funext j
      rcases j with j | j <;> rfl
    rw [← w559697]
    exact hH F (Sum.elim c x) hspec hh
  obtain ⟨z, w893298, hzw⟩ := w167635 F (Sum.elim c x) hspec hh
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hzw (.inr l)).1
  have hxv : ∀ l, z.val (x' l) = x l := fun l => (hzw (.inr l)).2
  have w144612 : ∀ j, z.val (c' j) = c j := fun j => (hzw (.inl j)).2
  have w057364 : ∀ s l, v' s l ∈ z.A := fun s l => w893298 _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (s, l)))))
  have w983910 : ∀ l, (x' l)⁻¹ ∈ z.A :=
    fun l => w893298 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  have w920957 : ∀ s l, z.val (v' s l) = v s l := fun s l => congrFun (congrFun
    ((quot g σ ν F ρ x v hcard hρ w573381).1 _ (w660310 z hxA w057364 hxv w867311 w573381)) s) l
  have w173450 : ∀ I, z.val (w015344 x' v' I) = w015344 x v I :=
    w233452 z hxA w983910 w057364 hxv w920957
  obtain ⟨a, b, ha, hb, hlt⟩ := w677666
  have w597214 : ∀ I, w015344 x v I ≠ 0 → w015344 x' v' I ≠ 0 :=
    fun I hI h0 => hI (by rw [← w173450, h0, v767216])
  let a' : InfinitePlace F → B := fun w => ⟨a w, w597214 _ (ha w)⟩
  let b' : FinitePlace F → B := fun w => ⟨b w, w597214 _ (hb w)⟩
  have hframe :
      w449595 (fun β => z.val (ι (w693344 w380100 (u β)))) (fun β i => z.val (ι (u β i))) a' b' =
      w449595 (w015344 x v) (fun I s => x (I s)) a b := by
    have w456038 : ∀ β : B, z.val (ι (w693344 w380100 (u β))) = w015344 x v β.1 :=
      fun β => by rw [w083319, w173450]
    have w475049 : ∀ (β : B) (w : FinitePlace F),
        (∃ i, w (z.val (ι (u β i))) ≠ 1) ↔ ∃ s, w (x (β.1 s)) ≠ 1 := fun β w => by
      change (∃ i, w (z.val (x' (β.1 (e.symm i)))) ≠ 1) ↔ _
      simp only [hxv]
      exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨s, hs⟩ => ⟨e s, by simpa using hs⟩⟩
    simp only [w449595, w456038, a', b']
    refine congrArg (fun t => _ + t) (finsum_congr fun w => ?_)
    by_cases hw : ∃ s, w (x (b w s)) ≠ 1
    · rw [ite_eq_left ((w475049 (b' w) w).2 hw), ite_eq_left hw]
    · rw [ite_eq_right (mt (w475049 (b' w) w).1 hw), ite_eq_right hw]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have w213934 : (finrank ℚ F : ℝ) * ∑ l, ht (x l) = ∑ l, logHeight₁ (x l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [ht]; field_simp
  have hxJ : ∀ l, ht (x l) ≤ ∑ l, ht (x l) :=
    fun l => Finset.single_le_sum (fun l _ => w552000 (x l)) (Finset.mem_univ l)
  generalize ∑ l, ht (x l) = J at hdisc hc w213934 hxJ ⊢
  have hfr : (finrank ℚ F : ℝ) * J ≤ ((G (G g) : ℕ) + 1 : ℝ) *
      w449595 (fun β => z.val (ι (w693344 w380100 (u β)))) (fun β i => z.val (ι (u β i))) a' b' := by
    rw [hframe, w213934]
    have w456038 : (0 : ℝ) ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
    have w475049 : (g : ℝ) + 1 ≤ (G (G g) : ℕ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (w839725.trans h1) 1
    have w303567 : ∑ l, logHeight₁ (x l) <
        ((g : ℝ) + 1) * w449595 (w015344 x v) (fun I s => x (I s)) a b := by
      rw [one_div, inv_mul_lt_iff₀ (by positivity)] at hlt
      exact hlt
    have w824431 : 0 ≤ w449595 (w015344 x v) (fun I s => x (I s)) a b := by
      by_contra hneg
      push Not at hneg
      nlinarith
    nlinarith
  have hr0 : 0 < r := by
    by_contra hneg
    push Not at hneg
    nlinarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have w048693 : G (G (G g) + g') ≤ G' g' := by
    have w456038 : G (G g) ≤ G (G g') := w496146 hG (i := 2) le_rfl (by omega)
    have w475049 : g' ≤ G (G g') := w496146 hG (i := 0) (j := 2) (by norm_num) le_rfl
    exact (hG.1 (w205599 hG w456038 w475049)).trans (w659456 hL (k := 4) (by norm_num) g')
  have w046593 : (G (G (G g) + g') : ℝ) ≤ G' g' := by exact_mod_cast w048693
  obtain ⟨H, w152520, w403624, w069535, w387121⟩ := w740289 F (G (G g) + g') r (by omega)
    (by push_cast; nlinarith [(Nat.cast_nonneg (G (G g)) : (0 : ℝ) ≤ _)]) z J
    (fun f hf => w893298 f (Finset.mem_union_left _ (Finset.mem_union_left _ hf)))
    ((mul_le_mul_of_nonneg_right w046593 (w083550 F).le).trans hdisc)
    (fun j => by rw [w144612]; exact (mul_le_mul_of_nonneg_right w046593 (w552000 _)).trans (hc j))
    (fun l => by rw [hxv]; exact hxJ l)
    a' b' hfr
  right; right
  refine ⟨rename T H, fun h0 => w152520 (rename_injective _ T.injective (by rw [h0, map_zero])),
    (totalDegree_rename_le T H).trans
      (w403624.trans (w659456 hL (k := 3) (by norm_num) g)),
    fun α => ?_, ?_⟩
  · obtain ⟨β, rfl⟩ : ∃ β, Finsupp.mapDomain T β = α := ⟨Finsupp.mapDomain T.symm α, by
      rw [← Finsupp.mapDomain_comp, T.self_comp_symm, Finsupp.mapDomain_id]⟩
    rw [coeff_rename_mapDomain T T.injective]
    exact w069535 β
  · rw [eval_rename]
    convert w387121 using 3
    funext i
    simp [hT, hxv]

end w439130.V.w618655.Field
