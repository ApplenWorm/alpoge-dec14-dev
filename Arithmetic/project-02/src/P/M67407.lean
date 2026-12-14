import P.M30599
import P.M81413

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w494574.w911996
open Cone v746865 w541206 w439130.w772194

section Points
variable {K : Type} [Field K] [CharZero K]

private abbrev w670460 {R : Subalgebra ℚ K} (φ : w703009 R) : R →ₐ[ℚ] ℂ := φ

private def v243971 {R R' : Subalgebra ℚ K} (hle : R ≤ R') (φ : w703009 R') : R →+* ℂ :=
  ((w670460 φ).comp (Subalgebra.inclusion hle)).toRingHom

private lemma w557432 {R : Subalgebra ℚ K} (φ : w703009 R) {a : K} (h : a ∈ R) : φ.val a = w670460 φ ⟨a, h⟩ := by
  simp only [w703009.val, h, ↓reduceDIte]

private lemma v523710 {R R' : Subalgebra ℚ K} (hle : R ≤ R') (φ : w703009 R') (a : R) :
    v243971 hle φ a = φ.val (a : K) := by
  rw [w557432 φ (hle a.2)]
  rfl

private lemma v422543 {R : Subalgebra ℚ K} (φ : w703009 R) {a : K} (ha : a ≠ 0) (hR : a ∈ R) (hR' : a⁻¹ ∈ R) :
    φ.val a ≠ 0 := by
  intro h0
  have e : (⟨a, hR⟩ : R) * ⟨a⁻¹, hR'⟩ = 1 := Subtype.ext (mul_inv_cancel₀ ha)
  have := congrArg (w670460 φ) e
  rw [map_mul, map_one, ← w557432 φ hR, h0, zero_mul] at this
  exact zero_ne_one this

private lemma v834441 {R : Subalgebra ℚ K} {N : ℕ} (x : Fin N → K) (hx : ∀ p, x p ∈ R)
    (r s : MvPolynomial (Fin N) ℚ) (hs : (MvPolynomial.aeval x s)⁻¹ ∈ R) (φ : w703009 R) :
    φ.val (MvPolynomial.aeval x r / MvPolynomial.aeval x s) =
      MvPolynomial.aeval (fun p => φ.val (x p)) r / MvPolynomial.aeval (fun p => φ.val (x p)) s := by
  let y : Fin N → R := fun p => ⟨x p, hx p⟩
  have hφ : (fun p => φ.val (x p)) = fun p => w670460 φ (y p) := funext fun p => w557432 φ (hx p)
  have w107972 : ∀ t : MvPolynomial (Fin N) ℚ, MvPolynomial.aeval x t = (MvPolynomial.aeval y t : K) := fun t => by
    rw [show (MvPolynomial.aeval y t : K) = R.val (MvPolynomial.aeval y t) from rfl, MvPolynomial.comp_aeval_apply]
    rfl
  rw [hφ, ← MvPolynomial.comp_aeval_apply, ← MvPolynomial.comp_aeval_apply, div_eq_mul_inv, div_eq_mul_inv]
  rw [w107972 s] at hs
  have hmem : (MvPolynomial.aeval x r) * (MvPolynomial.aeval x s)⁻¹ ∈ R := by
    rw [w107972, w107972]; exact R.mul_mem (MvPolynomial.aeval y r).2 hs
  rw [w557432 φ hmem]
  have e : (⟨_, hmem⟩ : R) = MvPolynomial.aeval y r * ⟨_, hs⟩ := Subtype.ext (by simp [w107972])
  rw [e, map_mul]
  congr 1
  by_cases h0 : (MvPolynomial.aeval y s : K) = 0
  · have h1 : MvPolynomial.aeval y s = 0 := Subtype.ext h0
    have h2 : (⟨_, hs⟩ : R) = 0 := Subtype.ext (by simp [h0])
    rw [h2, h1, map_zero, inv_zero]
  · have e' : MvPolynomial.aeval y s * ⟨_, hs⟩ = 1 := Subtype.ext (by simp [h0])
    have := congrArg (w670460 φ) e'
    rw [map_mul, map_one] at this
    exact eq_inv_of_mul_eq_one_right this

private lemma w176478 {R : Subalgebra ℚ K} {N : ℕ} (x : Fin N → K) (hx : ∀ p, x p ∈ R)
    (r s : MvPolynomial (Fin N) ℚ) (hs : (MvPolynomial.aeval x s)⁻¹ ∈ R) (φ φ' : w703009 R)
    (h : ∀ p, φ.val (x p) = φ'.val (x p)) :
    φ.val (MvPolynomial.aeval x r / MvPolynomial.aeval x s) =
      φ'.val (MvPolynomial.aeval x r / MvPolynomial.aeval x s) := by
  rw [v834441 x hx r s hs, v834441 x hx r s hs, funext h]

end Points

private lemma w140110 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} (h : R.FG) : Countable R := by
  obtain ⟨G, rfl⟩ := h
  rw [Algebra.adjoin_eq_range]
  exact Set.Countable.to_subtype (Set.countable_range (MvPolynomial.aeval Subtype.val))

private lemma w394246 {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n} {β β' : X → ℝ} (h : U.w618655 β)
    (hle : U.Le β β') : U.w618655 β' := by
  obtain ⟨k, hk, f, ⟨w938110, w579418, C, hC⟩, hf⟩ := h
  obtain ⟨B, hB⟩ := hle
  refine ⟨k, hk, f, ⟨w938110, w579418, max C 0 * Real.exp (k * B), fun x hx => ?_⟩, hf⟩
  have h1 : ((k : ℝ) • β) x ≤ k * B + ((k : ℝ) • β') x := by
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [hB x hx, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (((k : ℝ) • β) x) := hC x hx
    _ ≤ max C 0 * Real.exp (((k : ℝ) • β) x) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (k * B + ((k : ℝ) • β') x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) (le_max_right _ _)
    _ = max C 0 * Real.exp (k * B) * Real.exp (((k : ℝ) • β') x) := by rw [Real.exp_add, mul_assoc]

private lemma w124439 {Q : System} (hQ : Q.v602443) (c : ℕ) : 0 < Q.v538031 c :=
  Nat.mul_pos hQ.weights.1 (Nat.factorial_pos _)

private lemma w165284 {K : Type} [Field K] [CharZero K] (R : Subalgebra ℚ K) (g : ℕ) : IsUnit (small g : R) := by
  have h0 : (small g : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  refine isUnit_iff_exists_inv.2 ⟨⟨(small g : K)⁻¹, ?_⟩, Subtype.ext ?_⟩
  · simpa using R.algebraMap_mem ((small g : ℚ)⁻¹)
  · simp [h0]


private lemma w919503 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : v296206 R g n) (ρ : R →+* R')
    (q : v185394 n) : (M.map ρ).v493246 q = ρ (M.v493246 q) := by
  rcases q with q | q <;> rfl

private lemma w011185 (w727006 : w112589) {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} {M : v296206 R g n}
    {S : Finset ℕ} (hg : 0 < g) (h : M.w232148 S) (ρ : R →+* R') : (M.map ρ).w232148 S := by
  refine ⟨⟨BaseChange.w121456 ρ h.1.1, fun j w hw => ?_, BaseChange.w358382 ρ h.1.2.2.1, h.1.2.2.2⟩,
    ((w727006 R g n M hg h.2).2.2.2.2.2.2 R' ρ).1⟩
  show ρ (M.c j w) = 0
  rw [h.1.2.1 j w hw, map_zero]

private lemma w321750 (w727006 : w112589) (table : v193216) {g n : ℕ} {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → v185394 n}
    {cell : Fin Q.r → Finset ℕ} (hg : 0 < g) (hD : w012522 g n S₀ Q co cell) {K : Type} [Field K] [CharZero K]
    (x : Fin Q.N → K) (hx : Q.w884527 x) (R : Subalgebra ℚ K) (x' : Fin Q.N → R) (hx' : ∀ p, (x' p : K) = x p) :
    ∃ M : v296206 R g n, M.w232148 S₀ ∧ M.v493246 ∘ co = x' := by
  obtain ⟨M, hM, w006910⟩ := (hD.point K x).1 hx.1
  have hu : IsUnit (small g : R.toSubring) := by
    obtain ⟨⟨a, b, hab, hba⟩, ha⟩ := w165284 R g
    exact ⟨⟨⟨a.1, a.2⟩, ⟨b.1, b.2⟩, Subtype.ext (congrArg Subtype.val hab),
      Subtype.ext (congrArg Subtype.val hba)⟩, Subtype.ext (congrArg Subtype.val ha)⟩
  obtain ⟨M₀, w140021, w428092⟩ := ((table g n S₀ Q co cell hg hD K).1 M hM).2.1 R.toSubring hu
    fun p => by rw [show M.v493246 (co p) = (M.v493246 ∘ co) p from rfl, w006910, ← hx' p]; exact (x' p).2
  let e : R.toSubring →+* R :=
    { toFun := fun a => ⟨a.1, a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  refine ⟨M₀.map e, ?_, funext fun p => Subtype.ext ?_⟩
  · exact w011185 w727006 hg w140021 e
  · have := congrArg (fun E : v296206 K g n => E.v493246 (co p)) w428092
    simp only [w919503] at this
    rw [show M.v493246 (co p) = (M.v493246 ∘ co) p from rfl, w006910, ← hx' p] at this
    rw [Function.comp_apply, w919503]
    exact this

section w555688
variable {K : Type} [Field K] [CharZero K] {n : ℕ} {R : Subalgebra ℚ K} {U : w166840 (w703009 R) n} {ξ : Fin n → K}
  {D : Fin n → Derivation ℚ K K}

private lemma w584023 (φ : w703009 R) {len : ℕ} (v : Fin len → K) (w573381 : ∀ l, v l ∈ R ∧ (v l)⁻¹ ∈ R)
    (w713276 : ∃ l, v l ≠ 0) : 0 < w142498 (φ.v821038 v) := by
  obtain ⟨l, hl⟩ := w713276
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨l, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (v422543 φ hl (w573381 l).1 (w573381 l).2)) 2⟩

private lemma w979961 (hU : w126579 U ξ D) (P : v056680 K) (hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R)
    (w713276 : ∀ i, ∃ l, P.w i l ≠ 0) (i : Fin 5) : U.w026923 (P.v456095 i) :=
  ⟨P.len, fun l => w703009.val (P.w i l), fun l => hU.w998366 _ (hw i l).1,
    fun φ _ => ⟨w584023 φ (P.w i) (hw i) (w713276 i), rfl⟩⟩

private lemma w821029 (hU : w126579 U ξ D) (P : v056680 K) (hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R)
    (w713276 : ∀ i, ∃ l, P.w i l ≠ 0) (hdom : ∀ l, w685947 ℚ (P.w 2) (P.w 3 l)) : U.Le 0 P.θ := by
  choose B hB using fun l => hU.w483221 (Fin P.len) (P.w 2) (P.w 3 l) (fun j => (hw 2 j).1) (hw 3 l).1 (hdom l)
  refine ⟨|Real.log (∑ l, B l)|, fun φ _ => ?_⟩
  have h2 := w584023 φ (P.w 2) (hw 2) (w713276 2)
  have h3 := w584023 φ (P.w 3) (hw 3) (w713276 3)
  have hle : w142498 (φ.v821038 (P.w 3)) ≤ (∑ l, B l) * w142498 (φ.v821038 (P.w 2)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => hB l φ
  have hS : 0 < ∑ l, B l := pos_of_mul_pos_left (h3.trans_le hle) h2.le
  have := Real.log_le_log h3 hle
  rw [Real.log_mul hS.ne' h2.ne'] at this
  simp only [Pi.zero_apply, v056680.θ, Pi.sub_apply, v056680.v456095]
  linarith [le_abs_self (Real.log (∑ l, B l))]

end w555688

private lemma v767216 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} (φ : w703009 R) : φ.val (0 : K) = 0 := by
  unfold w703009.val
  split_ifs
  · exact map_zero (w670460 φ)
  · rfl

private lemma v855644 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} (φ : w703009 R) {a : K} (ha : a ∈ R)
    (k : ℕ) : φ.val (a ^ k) = φ.val a ^ k := by
  simp only [w703009.val, ha, pow_mem ha k, ↓reduceDIte]
  exact map_pow (w670460 φ) ⟨a, ha⟩ k

private lemma w378517 {g n : ℕ} {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → v185394 n}
    {cell : Fin Q.r → Finset ℕ} (hD : w012522 g n S₀ Q co cell) {R : Type} [CommRing R] {M : v296206 R g n}
    (hM : M.w232148 S₀) (hu : IsUnit (small g : R)) {L : Type} [Field L] [IsAlgClosed L] (ρ : R →+* L)
    (w167635 : Q.w884527 (ρ ∘ M.v493246 ∘ co)) : (M.map ρ).w355524 := by
  have hd := hD.discr R M Q.base hu hM.2 hM.1.2.2.1 (hM.1.2.2.2.trans hD.cells.1.symm)
  refine (hd L ρ).1 ?_
  obtain ⟨l, hl⟩ := w167635.2
  refine ⟨l, ?_⟩
  have key : ρ (MvPolynomial.aeval (M.v493246 ∘ co) (Q.δ Q.base l)) =
      MvPolynomial.aeval (ρ ∘ M.v493246 ∘ co) (Q.δ Q.base l) :=
    congrArg (fun F => F (Q.δ Q.base l)) (MvPolynomial.comp_aeval (R := ℤ) (f := M.v493246 ∘ co) ρ.toIntAlgHom)
  rw [key]
  exact hl

private lemma w092618 {g n : ℕ} {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → v185394 n}
    {cell : Fin Q.r → Finset ℕ} (hD : w012522 g n S₀ Q co cell) {K : Type} [Field K] [CharZero K]
    {R R' : Subalgebra ℚ K} (hle : R ≤ R') (M : v296206 R g n) (x : Fin Q.N → K)
    (hC : ∀ p, (M.v493246 (co p) : K) = x p) {len : ℕ} (v : Fin len → K)
    (w573381 : insert 0 (Set.range v) = insert 0 (Set.range (Q.pow x)))
    (w910205 : ∀ l, v l ∈ R' ∧ (v l)⁻¹ ∈ R') (w713276 : ∃ l, v l ≠ 0) :
    ∃ B, ∀ φ : w703009 R', Real.log (w142498 (φ.v821038 v)) ≤ Real.log (M.map (v243971 hle φ)).v296260 + B := by
  classical
  refine ⟨Real.log len, fun φ => ?_⟩
  have hnn : ∀ q ∈ (w740608 g n).filter (fun q => 0 < q.v668546),
      0 ≤ ‖(M.map (v243971 hle φ)).v493246 q‖ ^ (2 * (small g / q.v668546.toNat)) := fun _ _ => by positivity
  have w220495 : ∀ l, ‖φ.val (v l)‖ ^ 2 ≤ (M.map (v243971 hle φ)).v296260 := by
    intro l
    by_cases h0 : v l = 0
    · rw [h0, v767216, norm_zero, zero_pow two_ne_zero]
      exact Finset.sum_nonneg hnn
    have hmem : v l ∈ insert 0 (Set.range (Q.pow x)) := w573381 ▸ Set.mem_insert_of_mem _ ⟨l, rfl⟩
    rcases hmem with h | ⟨p, hp⟩
    · exact absurd h h0
    have hwt : 0 < Q.wt p := by
      by_contra hw
      apply h0
      simp only [← hp, System.pow, hw, ↓reduceIte]
    have hq : co p ∈ (w740608 g n).filter (fun q => 0 < q.v668546) := by
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · have : co p ∈ (w740608 g n : Set (v185394 n)) := hD.box.1 ▸ Set.mem_range_self p
        exact this
      · rw [← hD.box.2.1 p]; exact hwt
    have hc : (M.map (v243971 hle φ)).v493246 (co p) = φ.val (x p) := by
      rw [w919503, ← hC p, ← v523710 hle]
    have hxR : x p ∈ R' := hC p ▸ hle (M.v493246 (co p)).2
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn hq)
    simp only [hc, ← hp, System.pow, hwt, ↓reduceIte]
    rw [v855644 φ hxR, norm_pow, ← pow_mul, ← hD.box.2.1 p, hD.w849280.1, mul_comm]
  obtain ⟨l₀, hl₀⟩ := w713276
  have hpos : 0 < ‖φ.val (v l₀)‖ ^ 2 := by
    have := v422543 φ hl₀ (w910205 l₀).1 (w910205 l₀).2
    positivity
  have w654061 : w142498 (φ.v821038 v) = ∑ l, ‖φ.val (v l)‖ ^ 2 := rfl
  have w399561 : ‖φ.val (v l₀)‖ ^ 2 ≤ w142498 (φ.v821038 v) := by
    rw [w654061]
    exact Finset.single_le_sum (f := fun l => ‖φ.val (v l)‖ ^ 2) (fun l _ => by positivity)
      (Finset.mem_univ l₀)
  have w400025 : w142498 (φ.v821038 v) ≤ len * (M.map (v243971 hle φ)).v296260 := by
    rw [w654061]
    calc ∑ l, ‖φ.val (v l)‖ ^ 2 ≤ ∑ _l : Fin len, (M.map (v243971 hle φ)).v296260 :=
          Finset.sum_le_sum fun l _ => w220495 l
      _ = len * (M.map (v243971 hle φ)).v296260 := by simp
  have hM : 0 < (M.map (v243971 hle φ)).v296260 := lt_of_lt_of_le hpos (w220495 l₀)
  have hlen : (0 : ℝ) < len := Nat.cast_pos.2 (Fin.pos l₀)
  rw [add_comm, ← Real.log_mul hlen.ne' hM.ne']
  exact Real.log_le_log (lt_of_lt_of_le hpos w399561) w400025

theorem w589747 : w725404 := by
  intro w436464 w727006 table w343832 w030617 w910270 w719260 w427570 g n S₀ Q co cell hg hD K L _ _ _ _ c x hx
    hgen hsplit hc
  have hQ : Q.v602443 := w343832 g n S₀ Q co cell hg hD
  obtain ⟨R, x', len, w, w718016, hx', w489253, w336380⟩ := w030617 Q K L c x hQ hx hsplit hc
  obtain ⟨M, hMf, w448391⟩ := w321750 w727006 table hg hD x hx R x' hx'
  have hm := w124439 hQ c
  let P : v056680 K := ⟨len, fun i l => (w i l : K), Q.v538031 c⟩
  have hRK := w489253 K R.val.toRingHom
  have w713276 : ∀ i, ∃ l, P.w i l ≠ 0 := fun i => by
    obtain ⟨l, hl⟩ := hRK.2.1 i
    exact ⟨l, hl⟩
  have hdom : ∀ l, w685947 ℚ (P.w 2) (P.w 3 l) := fun l O _ => (hRK.2.2 O).1 l
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hcomp : (((algebraMap K L).comp R.val.toRingHom) ∘ x') = algebraMap K L ∘ x := by
    funext p; simp [hx']
  refine ⟨P, dvd_rfl, ?_, w336380, fun O _ => ?_⟩
  swap
  · have w333706 := ((w489253 L ((algebraMap K L).comp R.val.toRingHom)).2.2 O).2 (hcomp ▸ hsplit)
    rw [hcomp] at w333706
    exact ⟨fun a ha => (w333706.1 a).1 ha, fun hg => w333706.2.1 hg⟩
  classical
  have hu := w165284 R g
  have : Countable R := w140110 w718016
  have w657538 : w163708 Q (M.v493246 ∘ co) w (Q.v538031 c) := w448391 ▸ w489253
  have hsmooth : M.v374654 := fun L _ _ ρ hρ => by
    have : CharZero L := charZero_of_injective_ringHom hρ
    exact (w378517 hD hMf hu ρ (w657538 L ρ).1).1
  have hinj : Function.Injective M.val := by
    let ρ : R →+* AlgebraicClosure K := (algebraMap K (AlgebraicClosure K)).comp R.val.toRingHom
    have hA := (w378517 hD hMf hu ρ (w657538 _ ρ).1).2
    exact fun i j hij => hA (congrArg (fun v => ρ ∘ v) hij)
  obtain ⟨h, w767044, w102971⟩ := w719260 g n R M hg hMf.2 hsmooth hinj
  obtain ⟨G, hG⟩ := w718016
  refine ⟨hm, w713276, hdom, fun k ξ => ?_⟩
  have hξ : ∀ i, ∃ r s : MvPolynomial (Fin Q.N) ℚ,
      ξ i = MvPolynomial.aeval x r / MvPolynomial.aeval x s := fun i =>
    (IntermediateField.mem_adjoin_range_iff ℚ x (ξ i)).1 (show ξ i ∈ V.w618655.gen x from hgen ▸ IntermediateField.mem_top)
  choose r s hrs using hξ
  refine ⟨G ∪ insert (h : K)⁻¹ (Finset.univ.image fun i => (MvPolynomial.aeval x (s i))⁻¹),
    fun D R' U hU _ hTR w447218 => ?_⟩
  have hle : R ≤ R' := hG ▸ Algebra.adjoin_le fun a ha => hTR a (Finset.mem_union_left _ (Finset.mem_coe.1 ha))
  have w107972 : ∀ a : R, (fun φ => v243971 hle φ a) = w703009.val (a : K) :=
    fun a => funext fun φ => v523710 hle φ a
  have w245098 : ∀ a : R, U.w418478 fun φ => v243971 hle φ a := fun a => by
    rw [w107972]; exact hU.w998366 _ (hle a.2)
  have : Algebra.FiniteType ℚ R := (Subalgebra.fg_iff_finiteType R).1 ⟨G, hG⟩
  have w385467 := w910270 g n S₀ Q co cell hg hD R M len (Q.v538031 c) k w (w703009 R') U (v243971 hle) hMf hm
    w657538 hU.w023062.1 w245098
  have hwt : ∀ i, v668546 (v243971 hle) (w i) = P.v456095 i := fun i => funext fun φ => by
    simp only [v668546, v056680.v456095, v523710]
    rfl
  have hψ : ((Q.v538031 c : ℝ)⁻¹ • (v668546 (v243971 hle) (w 0) - v668546 (v243971 hle) (w 1))) = P.ψ := by
    rw [hwt, hwt]; rfl
  have hθ : v668546 (v243971 hle) (w 2) - v668546 (v243971 hle) (w 3) = P.θ := by
    rw [hwt, hwt]; rfl
  rw [hψ, hθ] at w385467
  have hcont : ∀ a : R, Continuous fun φ => v243971 hle φ a := fun a => by
    rw [w107972]
    exact (continuous_apply (a : K)).comp (continuous_induced_dom (f := fun (φ : w703009 R') (s : K) => φ.val s))
  have hh : ∀ φ, v243971 hle φ h ≠ 0 := fun φ => by
    rw [v523710]
    exact v422543 φ (fun h' => w767044 (Subtype.ext h')) (hle h.2) (hTR _ (by simp))
  obtain ⟨A, w836948, w557112⟩ := w102971 k (w703009 R') U (v243971 hle) P.ψ P.θ hcont hh hU.w023062 w245098 w385467
  have w248190 : ∀ i l, P.w i l ∈ R' ∧ (P.w i l)⁻¹ ∈ R' := w447218
  have w559697 := w979961 hU P w248190 w713276
  have w259773 : U.w021741 P.ψ := Submodule.smul_mem _ _
    (Submodule.sub_mem _ (Submodule.subset_span (w559697 0)) (Submodule.subset_span (w559697 1)))
  have w908130 : U.w021741 P.θ :=
    Submodule.sub_mem _ (Submodule.subset_span (w559697 2)) (Submodule.subset_span (w559697 3))
  have w365541 : ∀ φ, (M.map (v243971 hle φ)).w232148 S₀ ∧ IsIntegrallyClosed (M.map (v243971 hle φ)).ring :=
    fun φ => ⟨w011185 w727006 hg hMf _, (w378517 hD hMf hu _ (w657538 ℂ (v243971 hle φ)).1).1⟩
  have w639332 : ∀ q, U.w418478 fun φ => (M.map (v243971 hle φ)).v493246 q := fun q => by
    simp only [w919503]; exact w245098 (M.v493246 q)
  refine ⟨⟨A, w836948, w557112⟩, ?_, ?_⟩
  · intro Y _ V ι hV w839050 w730015 w224979 w619123
    have hb := w436464.bounded k (w703009 R') Y U V ι A P.ψ P.θ hU.w023062.1 hV.1 w839050 w730015 w224979 w259773 w908130
      (w821029 hU P w248190 w713276 hdom) w836948 w557112 w619123
    have w691869 := (w436464.w454279 k (w703009 R') U hU.w023062.1).2 1 Y V ι hV.1 w839050 w730015 w224979
    obtain ⟨E, hE⟩ := (w427570 g n 1 S₀ Y V (fun y => M.map (v243971 hle (ι y))) (P.ψ ∘ ι) hg hV
      (w691869.2.2.2 _ w259773) (fun q => w691869.2.1 _ (w639332 q)) (fun y _ => w365541 (ι y))
      (fun σ hσ => by
        obtain ⟨N, e, C', hC', -, w472461, -⟩ := (w385467 (ι ∘ σ) (w691869.1 σ hσ)).1
        exact ⟨N, e, C', hC', w472461⟩)).2 rfl hb.1 hb.2
    have w202044 : ∀ p, x p ∈ R' := fun p => hx' p ▸ hle (x' p).2
    have w160903 : ∀ y ∈ V.Ω, ∀ p, (ι y).val (x p) = E.v493246 (co p) := fun y hy p => by
      rw [← hE y hy, w919503, v523710, ← hx' p, ← w448391]; rfl
    by_cases hV0 : V.Ω.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hV0
      refine ⟨U.p (ι y₀), fun y hy => ?_⟩
      rw [hU.proj]
      funext i
      simp only [w703009.v821038, hrs]
      exact w176478 x w202044 (r i) (s i) (hTR _ (by simp)) _ _ fun p => by
        rw [w160903 y hy, w160903 y₀ hy₀]
    · exact ⟨0, fun y hy => (hV0 ⟨y, hy⟩).elim⟩
  · intro ε hε
    have hW := (w427570 g n k S₀ (w703009 R') U (fun φ => M.map (v243971 hle φ)) P.ψ hg hU.w023062 w259773 w639332
      (fun φ _ => w365541 φ) (fun σ hσ => by
        obtain ⟨N, e, C', hC', -, w472461, -⟩ := (w385467 σ hσ).1
        exact ⟨N, e, C', hC', w472461⟩)).1 ε hε
    obtain ⟨B, hB⟩ := w092618 hD hle M x (fun p => by rw [← hx' p, ← w448391]; rfl) (P.w 4) w336380 (w248190 4)
      (w713276 4)
    refine w394246 hW ⟨B, fun φ _ => ?_⟩
    have := hB φ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, hD.w849280.2, v056680.v456095]
    push_cast
    linarith

end w439130.w705092.w494574.w911996
