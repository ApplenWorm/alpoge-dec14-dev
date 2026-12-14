module
public import P.M34581
import P.M28704

@[expose] public section

noncomputable section
namespace w439130.V.w618655.w798481
open w351061 NumberField Height MvPolynomial Module w439130.V.w618655 w439130.V.w618655.Field
open Fintype (card)

namespace w998252

theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem w799702 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

theorem w745953 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : 2 * b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc 2 * b ≤ (b + 2) * (b + 2) := by nlinarith
    _ = (b + 2) ^ 2 := (sq _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w101150 {G : ℕ → ℕ} (hG : w767388 G) {b p q r s : ℕ} (hp : p ≤ b) (hq : q ≤ b) (hr : r ≤ b)
    (hs : s ≤ b) : p * q * r * s ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  refine (show p * q * r * s ≤ b * b * b * b by gcongr).trans ?_
  rcases Nat.lt_or_ge b 2 with hb | hb
  · interval_cases b <;> norm_num
  calc b * b * b * b ≤ (b + 2) ^ 4 := by
        rw [show (b + 2) ^ 4 = (b + 2) * (b + 2) * (b + 2) * (b + 2) by ring]
        gcongr <;> omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') := Function.id_le_iterate_of_id_le (w424165 hG) k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

theorem w877084 {G : ℕ → ℕ} (hG : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact le_trans (by omega) (w745953 hG (G^[i] b))

theorem w659456 {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (w496146 hL.1 hi le_rfl).trans (hL.2 b)

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e') (ht : w536890 e t) :
    w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, w586498 h hb, hz⟩

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x :=
  w211533 h hx


theorem w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  classical
  rw [show (1 : MvPolynomial σ ℤ) = monomial 0 1 from rfl, support_monomial]
  simp only [one_ne_zero, ite_false, Finset.sum_singleton, coeff_monomial, ite_true, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem w903527 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : v992012 g P) : v992012 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem w954167 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (i : σ) :
    v992012 (2 * g) (pderiv i P) := by
  refine ⟨(w439130.w966260.w930355.w161731.w585398 P i).trans (hP.1.trans (by omega)), ?_⟩
  have h := w439130.w966260.w930355.w161731.w312832 P i
  change w439130.w966260.w930355.w526300 (pderiv i P) ≤ 2 ^ (2 * g)
  have h2 : w439130.w966260.w930355.w526300 P ≤ 2 ^ g := hP.2
  calc w439130.w966260.w930355.w526300 (pderiv i P) ≤ P.totalDegree * w439130.w966260.w930355.w526300 P := h
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) h2
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

section Point
variable {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F)

theorem w557432 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold w439130.V.v294081.val
  simp [h]

theorem v511997 : z.val 1 = 1 := by
  rw [w557432 z (one_mem z.A)]
  exact map_one z.φ

theorem v767216 : z.val 0 = 0 := by
  rw [w557432 z (zero_mem z.A)]
  exact map_zero z.φ

theorem v939105 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [w557432 z (mul_mem hx hy), w557432 z hx, w557432 z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem v082918 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  have hs : (∑ i ∈ s, f i) = ((∑ i ∈ s, (⟨f i, hf i⟩ : z.A) : z.A) : K) := by
    rw [AddSubmonoidClass.coe_finsetSum]
  have hm : (∑ i ∈ s, f i) ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [w557432 z hm]
  simp_rw [w557432 z (hf _)]
  rw [← map_sum]
  congr 1
  exact Subtype.ext hs

theorem w921950 {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun i => z.val (w i)) P := by
  let w362677 : ι → z.A := fun i => ⟨w i, hw i⟩
  have hs : aeval w P = ((aeval w362677 P : z.A) : K) := by
    rw [← z.A.subtype_apply, ← RingHom.toIntAlgHom_apply, comp_aeval_apply]
    rfl
  have hm : aeval w P ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [w557432 z hm]
  have : (⟨aeval w P, hm⟩ : z.A) = aeval w362677 P := Subtype.ext hs
  rw [this, ← RingHom.toIntAlgHom_apply, comp_aeval_apply]
  congr 2
  funext i
  rw [RingHom.toIntAlgHom_apply, w557432 z (hw i)]

theorem w722807 {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (Matrix.of fun i j => z.val (M i j)).det := by
  let w961900 : Matrix ι ι z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hs : M.det = ((w961900.det : z.A) : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    rfl
  have hm : M.det ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [w557432 z hm]
  have : (⟨M.det, hm⟩ : z.A) = w961900.det := Subtype.ext hs
  rw [this, RingHom.map_det]
  congr 1
  ext i j
  simp [w961900, w557432 z (hM i j)]

theorem v122144 {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h1 : z.val y * z.val y⁻¹ = 1 := by rw [← v939105 z hy hy', mul_inv_cancel₀ h0, v511997]
  exact ⟨left_ne_zero_of_mul_eq_one h1, (eq_inv_of_mul_eq_one_right h1)⟩

end Point

theorem w936188 {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : D (a : K) = 0 := by
      rw [show (a : K) = algebraMap ℚ K (a : ℚ) by simp]
      exact D.map_algebraMap _
    simp [this]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) = D (x i) := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X i)) * D (x j) = x i * ∑ j, aeval x (pderiv j p) * D (x j) +
        aeval x p * ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [hsum, hX, ← hp, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem w510000 {F : Type} [Field F] [NumberField F] {M : ℕ} (X : Fin (M + 1) → F) (h0 : X 0 = 1)
    (m : Fin (M + 1)) : logHeight₁ (X m) ≤ logHeight X := by
  rw [logHeight₁_eq_logHeight]
  have : ![X m, 1] = X ∘ ![m, 0] := by
    funext i
    fin_cases i <;> simp [h0]
  rw [this]
  exact logHeight_comp_le _ _

theorem w552735 {F : Type} [Field F] [NumberField F] (x : F) :
    logHeight₁ x = finrank ℚ F * ht x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp

theorem w865134 (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

def v710062 {n : ℕ} {ν : Type} (p : ν) : Option (Fin n) → Fin n ⊕ ν := fun o => o.elim (Sum.inr p) Sum.inl

theorem w868765 {n : ℕ} {ν : Type} (p : ν) : Function.Injective (v710062 (n := n) p) := by
  intro a b h
  cases a <;> cases b <;> simp_all [v710062]

theorem w652208 {n : ℕ} {ν : Type} [DecidableEq ν] {p q : ν} (h : q ≠ p)
    (Q : MvPolynomial (Option (Fin n)) ℤ) : pderiv (Sum.inr q) (rename (v710062 p) Q) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hq => ?_
  obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename _ _ hq)
  cases o <;> simp_all [v710062]

theorem w164669 {K F : Type} [Field K] [CharZero K] [Field F] {n : ℕ} {ν : Type} [Fintype ν]
    [DecidableEq ν] (w107538 : Fin n → Derivation ℚ K K) (ξ : Fin n ⊕ ν → K) (ρ : ν → MvPolynomial (Fin n ⊕ ν) ℤ)
    (hρ : ∀ i, aeval ξ (ρ i) = 0) (w637352 : ∀ s t, w107538 s (ξ (Sum.inl t)) = if t = s then 1 else 0)
    (z : w439130.V.v294081 K F) (hξ : ∀ l, ξ l ∈ z.A) (w197245 : ∀ s l, w107538 s (ξ l) ∈ z.A)
    (w083319 : (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (ρ i))).det ≠ 0) :
    v732650 ρ (fun l => z.val (ξ l)) fun s l => z.val (w107538 s (ξ l)) := by
  refine ⟨fun i => ?_, w083319, fun s t => ?_, fun s i => ?_⟩
  · rw [← (w921950 z ξ hξ (ρ i)).2, hρ i, v767216]
  · show z.val (w107538 s (ξ (Sum.inl t))) = _
    rw [w637352 s t]
    by_cases h : s = t
    · subst h; simp [v511997]
    · simp [Ne.symm h, h, v767216]
  · have hp : ∀ l, aeval ξ (pderiv l (ρ i)) ∈ z.A := fun l => (w921950 z ξ hξ _).1
    have hm : ∀ l, aeval ξ (pderiv l (ρ i)) * w107538 s (ξ l) ∈ z.A := fun l => mul_mem (hp l) (w197245 s l)
    have key := v082918 z Finset.univ _ hm
    rw [← w936188, hρ i, map_zero, v767216] at key
    rw [key.2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [v939105 z (hp l) (w197245 s l), (w921950 z ξ hξ _).2, mul_comm]

theorem w158279 {K F : Type} [Field K] [Field F] {n : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν]
    (ξ : Fin n ⊕ ν → K) (Q : ν → MvPolynomial (Option (Fin n)) ℤ) (z : w439130.V.v294081 K F) (hξ : ∀ l, ξ l ∈ z.A)
    (hQ : ∀ p, z.val (aeval (ξ ∘ v710062 p) (pderiv none (Q p))) ≠ 0) :
    (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (rename (v710062 i) (Q i)))).det ≠ 0 := by
  have hdiag : (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (rename (v710062 i) (Q i)))) =
      Matrix.diagonal fun p => z.val (aeval (ξ ∘ v710062 p) (pderiv none (Q p))) := by
    ext i j
    by_cases h : i = j
    · subst h
      have he : (Sum.inr i : Fin n ⊕ ν) = v710062 i none := rfl
      rw [Matrix.of_apply, Matrix.diagonal_apply_eq, he, pderiv_rename (w868765 i), aeval_rename,
        (w921950 z (ξ ∘ v710062 i) (fun o => hξ _) _).2]
      rfl
    · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ h, w652208 (Ne.symm h), map_zero]
  rw [hdiag, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun p _ => hQ p

theorem w063314 {G : ℕ → ℕ} (hG : w767388 G) {b p q : ℕ} (hp : p ≤ b + 2) (hq : q ≤ b + 2) : p * q ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc p * q ≤ (b + 2) * (b + 2) := Nat.mul_le_mul hp hq
    _ = (b + 2) ^ 2 := (sq _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w353196 {K F ι : Type} [Field K] [CharZero K] [Field F] {n : ℕ} (w107538 : Fin n → Derivation ℚ K K) (ξ : ι → K)
    (z : w439130.V.v294081 K F) (I : Fin n → ι) (h0 : ∀ t, ξ (I t) ≠ 0) (hA : ∀ t, ξ (I t) ∈ z.A)
    (hinv : ∀ t, (ξ (I t))⁻¹ ∈ z.A) (w197245 : ∀ s t, w107538 s (ξ (I t)) ∈ z.A) :
    (Matrix.of fun i j => w107538 j (ξ (I i)) / ξ (I i)).det ∈ z.A ∧
      w015344 (fun l => z.val (ξ l)) (fun s l => z.val (w107538 s (ξ l))) I =
        z.val (Matrix.of fun i j => w107538 j (ξ (I i)) / ξ (I i)).det := by
  have hM : ∀ i j, (Matrix.of fun i j => w107538 j (ξ (I i)) / ξ (I i)) i j ∈ z.A := fun i j => by
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact mul_mem (w197245 j i) (hinv i)
  refine ⟨(w722807 z _ hM).1, ?_⟩
  rw [(w722807 z _ hM).2, w015344, ← Matrix.det_transpose]
  congr 1
  ext s t
  simp only [Matrix.transpose_apply, Matrix.of_apply, div_eq_mul_inv]
  rw [v939105 z (w197245 t s) (hinv s), (v122144 z (hA s) (hinv s) (h0 s)).2]

theorem w616846 {F ι : Type} [Field F] [NumberField F] [Fintype ι] {M : ℕ} (x : ι → F)
    (X : Fin (M + 1) → F) (w966046 : X 0 = 1) (c g g₀ : ℕ) (hx : ∀ l, ht (x l) ≤ c * (1 + ∑ m, ht (X m)))
    (hc : (g + 1) * card ι * c * (M + 1) ≤ g₀ + 1) :
    (1 / (g₀ + 1) : ℝ) * ∑ l, logHeight₁ (x l) ≤ (1 / (g + 1) : ℝ) * logHeight X + (finrank ℚ F : ℝ) := by
  set d : ℝ := (finrank ℚ F : ℝ)
  set H : ℝ := logHeight X
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hH : 0 ≤ H := logHeight_nonneg X
  have hX : ∑ m, ht (X m) ≤ (M + 1) * (H / d) := by
    have : ∀ m, ht (X m) ≤ H / d := fun m => by
      rw [ht]
      exact div_le_div_of_nonneg_right (w510000 X w966046 m) hd.le
    calc ∑ m, ht (X m) ≤ ∑ _m : Fin (M + 1), H / d := Finset.sum_le_sum fun m _ => this m
      _ = (M + 1) * (H / d) := by simp
  have hl : ∀ l, logHeight₁ (x l) ≤ c * d + c * (M + 1) * H := fun l => by
    rw [w552735]
    have h1 := hx l
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    calc d * ht (x l) ≤ d * (c * (1 + (M + 1) * (H / d))) := by gcongr; exact h1.trans (by gcongr)
      _ = c * d + c * (M + 1) * H := by field_simp
  have hsum : ∑ l, logHeight₁ (x l) ≤ card ι * (c * d + c * (M + 1) * H) := by
    calc ∑ l, logHeight₁ (x l) ≤ ∑ _l : ι, (c * d + c * (M + 1) * H) := Finset.sum_le_sum fun l _ => hl l
      _ = card ι * (c * d + c * (M + 1) * H) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcR : ((g : ℝ) + 1) * card ι * c * (M + 1) ≤ g₀ + 1 := by exact_mod_cast hc
  have hA : (card ι : ℝ) * c ≤ g₀ + 1 := by
    refine le_trans ?_ hcR
    have h0 : (0 : ℝ) ≤ card ι * c := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (g + 1) * (M + 1) by nlinarith) h0]
  have hpos : (0 : ℝ) < g₀ + 1 := by positivity
  rw [one_div, inv_mul_le_iff₀ hpos]
  refine hsum.trans ?_
  have hg : (0 : ℝ) < g + 1 := by positivity
  have e1 : (card ι : ℝ) * (c * d) ≤ (g₀ + 1) * d := by nlinarith
  have e2 : (card ι : ℝ) * (c * (M + 1) * H) ≤ (g₀ + 1) * (1 / (g + 1) * H) := by
    rw [← mul_assoc, one_div, ← div_eq_inv_mul, mul_div_assoc']
    rw [le_div_iff₀ hg]
    nlinarith [mul_le_mul_of_nonneg_right hcR hH]
  nlinarith

end w998252

open w998252 in
theorem w226809 : w724341 := by
  intro G G' w633919 hL hR hF g P T B _ u w982678 w241891 hB hu w513829
  classical
  obtain ⟨w395131, w495136, -, -, -, -, w875132, w065240, -⟩ := hL
  have hG : w767388 G := w633919.1
  let E : w198150 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := w982678.2.1 }
  have hx : ∀ b, w854558 g E.y (P.x b) := w982678.2.2.1
  have hT : Function.Injective T := w982678.2.1.injective.of_comp
  have hn : P.n ≤ g + 1 := by
    have h1 := Fintype.card_le_of_injective T hT
    have h2 := w982678.1
    simp only [Fintype.card_fin] at h1
    omega
  have hM : P.M ≤ g := by have := w982678.1; omega
  have hg2 : g + 2 ≤ G g := w799702 hG g
  have w504046 : G g + 2 ≤ G (G g) := w799702 hG (G g)
  have w444282 : G (G g) + 2 ≤ G (G (G g)) := w799702 hG (G (G g))
  have w359144 : G (G (G g)) + 2 ≤ G (G (G (G g))) := w799702 hG (G (G (G g)))
  have w625383 : ∀ β i, w854558 (G g) E.y (u β i) := fun β i =>
    (w495136 E g (Fin (P.M + 1))).1 P.x (u β i) hx (hu β i)
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 =>
    w513829 β (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  choose Q hQb w307765 w146387 using fun p : B × Fin P.n => w875132 E (G g) (u p.1 p.2) (w625383 p.1 p.2)
  let ξ : Fin P.n ⊕ B × Fin P.n → P.K := Sum.elim (fun t => P.x (T t)) fun p => u p.1 p.2
  have w901032 : ∀ p, ξ ∘ v710062 p = fun o : Option (Fin P.n) => o.elim (u p.1 p.2) E.y := fun p => by
    funext o
    cases o <;> rfl
  let ρ : B × Fin P.n → MvPolynomial (Fin P.n ⊕ B × Fin P.n) ℤ := fun p => rename (v710062 p) (Q p)
  have hρ : ∀ p, aeval ξ (ρ p) = 0 := fun p => by
    simp only [ρ, aeval_rename, w901032]
    exact w307765 p
  have hN : card (Fin P.n ⊕ B × Fin P.n) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    calc P.n + card B * P.n = P.n * (1 + card B) := by ring
      _ ≤ G g := w063314 hG (by omega) (by omega)
  have hN' : card B * P.n ≤ G g := by
    have h := hN
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    omega
  have w132971 : ∀ l, w854558 (G g) E.y (ξ l) := by
    rintro (t | p)
    · exact w968506 (w424165 hG g) (hx (T t))
    · exact w625383 p.1 p.2
  obtain ⟨w829693, w642583, w774704⟩ := hR E (G g) (Fin (P.M + 1)) P.x (Finset.univ.image ξ)
    ⟨show card (Fin P.n) ≤ G g by simp only [Fintype.card_fin]; omega, show card (Fin (P.M + 1)) ≤ G g by simp only [Fintype.card_fin]; omega,
      fun l => w968506 (w424165 hG g) (hx l)⟩
    ⟨Finset.card_image_le.trans (by simpa using hN), fun f hf => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hf
      exact w132971 l⟩
    (fun f _ => by
      rw [show gen P.x = ⊤ from P.w501751]
      exact IntermediateField.mem_top)

  have w643367 : ∀ {k : ℕ} {f : P.K}, k ≤ 99 → w854558 (G^[k] g) E.y f → w854558 (G' g) E.y f :=
    fun hk hf => w968506 (w659456 w633919 hk g) hf
  have hInv : ∀ {k : ℕ} {f : P.K}, w854558 k E.y f → w854558 (G k) E.y f⁻¹ :=
    fun hf => (w395131 E _ _ _ hf hf).2.2.2.1
  have w188932 : ∀ s (p : B × Fin P.n), w854558 (G (G (G g))) E.y (P.w107538 s (u p.1 p.2)) := by
    intro s p
    have hc : ∀ m : ℤ, m.natAbs ≤ 1 → w854558 (G (G g)) E.y (m : P.K) := fun m hm =>
      (w395131 E _ _ _ (w625383 p.1 p.2) (w625383 p.1 p.2)).2.2.2.2.2 m (hm.trans (Nat.one_le_two_pow))
    refine w065240 E (G (G g)) (P.w107538 s) (u p.1 p.2) ⟨show card (Fin P.n) ≤ G (G g) by
      simp only [Fintype.card_fin]; omega, show card (Fin P.n) ≤ G (G g) by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩ (w968506 (w424165 hG _) (w625383 p.1 p.2))
    show w854558 (G (G g)) E.y (P.w107538 s (P.x (T l)))
    rw [w241891 l s]
    split_ifs
    · simpa using hc 1 (by norm_num)
    · simpa using hc 0 (by norm_num)
  have w758730 : ∀ β, w854558 (G^[6] g) E.y (P.w965591 (u β))⁻¹ := by
    intro β
    have w023342 : ∀ i j, w854558 (G (G (G (G g)))) E.y (P.w107538 j (u β i) / u β i) := fun i j => by
      rw [div_eq_mul_inv]
      exact (w395131 E _ _ _ (w188932 j (β, i))
        (w968506 (w424165 hG _) (hInv (w625383 β i)))).2.1
    have w557112 := (w495136 E (G (G (G (G g)))) (Fin P.n)).2 (Matrix.of fun i j => P.w107538 j (u β i) / u β i)
      (by simp only [Fintype.card_fin]; omega) w023342
    exact hInv w557112
  have w403273 : ∀ p : B × Fin P.n, w854558 (G^[5] g) E.y (aeval (ξ ∘ v710062 p) (pderiv none (Q p)))⁻¹ := by
    intro p
    refine hInv ((w495136 E (G (G (G g))) (Option (Fin P.n))).1 (ξ ∘ v710062 p) _ (fun o => ?_)
      ⟨pderiv none (Q p), 1, w586498 (w745953 hG _) (w954167 (hQb p) none),
        w002415 _, by simp, by simp⟩)
    rw [w901032]
    cases o with
    | none => exact w968506 ((w424165 hG _).trans (w424165 hG _)) (w625383 p.1 p.2)
    | some t => exact w968506 (w496146 hG (Nat.zero_le 3) le_rfl) (hx (T t))
  let w209888 := Finset.univ.image fun p : B × Fin P.n => (u p.1 p.2)⁻¹
  let w608183 := Finset.univ.image fun q : Fin P.n × (B × Fin P.n) => P.w107538 q.1 (u q.2.1 q.2.2)
  let w248003 := Finset.univ.image fun β => (P.w965591 (u β))⁻¹
  let E6 := Finset.univ.image fun p : B × Fin P.n => (aeval (ξ ∘ v710062 p) (pderiv none (Q p)))⁻¹
  refine ⟨w829693 ∪ Finset.univ.image ξ ∪ w209888 ∪ w608183 ∪ w248003 ∪ E6, ⟨?_, ?_⟩, ?_⟩
  · have c1 := w642583.1
    have c2 : (Finset.univ.image ξ).card ≤ G g := Finset.card_image_le.trans (by simpa using hN)
    have w915672 : w209888.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have w905775 : w608183.card ≤ G (G g) := Finset.card_image_le.trans (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      exact w063314 hG (by omega) (by omega))
    have w383179 : w248003.card ≤ g := Finset.card_image_le.trans (by simpa using hB)
    have w550517 : E6.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have hsum : (w829693 ∪ Finset.univ.image ξ ∪ w209888 ∪ w608183 ∪ w248003 ∪ E6).card ≤
        w829693.card + (Finset.univ.image ξ).card + w209888.card + w608183.card + w248003.card + E6.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact Finset.card_union_le _ _
    have w911673 : 6 * G (G g) ≤ G (G (G g)) := w063314 hG (by omega) (by omega)
    have hfin : G (G (G g)) ≤ G' g := w659456 w633919 (by norm_num : 3 ≤ 99) g
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, w209888, w608183, w248003, E6] at hf
    rcases hf with ((((hf | ⟨l, rfl⟩) | ⟨p, rfl⟩) | ⟨q, rfl⟩) | ⟨β, rfl⟩) | ⟨p, rfl⟩
    · exact w643367 (k := 2) (by norm_num) (w642583.2 f hf)
    · exact w643367 (k := 1) (by norm_num) (w132971 l)
    · exact w643367 (k := 2) (by norm_num) (hInv (w625383 p.1 p.2))
    · exact w643367 (k := 3) (by norm_num) (w188932 q.1 q.2)
    · exact w643367 (by norm_num) (w758730 β)
    · exact w643367 (by norm_num) (w403273 p)

  intro F _ _ z hz
  have hmem : ∀ f, (f ∈ w829693 ∨ f ∈ Finset.univ.image ξ ∨ f ∈ w209888 ∨ f ∈ w608183 ∨ f ∈ w248003 ∨ f ∈ E6) → f ∈ z.A := by
    intro f hf
    apply hz
    simp only [Finset.mem_union]
    tauto
  have w892859 : ∀ l, ξ l ∈ z.A := fun l =>
    hmem _ (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have w983910 : ∀ p : B × Fin P.n, (u p.1 p.2)⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))
  have w976226 : ∀ s l, P.w107538 s (ξ l) ∈ z.A := by
    rintro s (t | p)
    · show P.w107538 s (P.x (T t)) ∈ z.A
      rw [w241891 t s]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact hmem _ (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (s, p)))))))
  have w257781 : ∀ β, (P.w965591 (u β))⁻¹ ∈ z.A := fun β =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have w556976 : ∀ p, (aeval (ξ ∘ v710062 p) (pderiv none (Q p)))⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))))
  have w715335 : ∀ p, z.val (aeval (ξ ∘ v710062 p) (pderiv none (Q p))) ≠ 0 := fun p =>
    (v122144 z (w921950 z (ξ ∘ v710062 p) (fun o => w892859 _) _).1 (w556976 p) (by rw [w901032]; exact w146387 p)).1
  have htan := w164669 (fun s => P.w107538 s) ξ ρ hρ (fun s t => w241891 t s) z w892859 w976226
    (w158279 ξ Q z w892859 w715335)
  have w700477 : ∀ p, v992012 (G (G (G g))) (ρ p) := fun p =>
    w903527 (w868765 p) (w586498 (w424165 hG _) (hQb p))
  rcases hF (G (G (G g))) (Fin P.n) (B × Fin P.n) ρ (by omega) w700477 F _ _ htan with hex | hineq
  · exact Or.inl (w211533 (w659456 w633919 (by norm_num : 4 ≤ 99) g) hex)
  right
  intro a b
  let I : B → Fin P.n → Fin P.n ⊕ B × Fin P.n := fun β t => Sum.inr (β, t)
  have hfr : ∀ β, (P.w965591 (u β)) ∈ z.A ∧ w015344 (fun l => z.val (ξ l))
      (fun s l => z.val (P.w107538 s (ξ l))) (I β) = z.val (P.w965591 (u β)) := fun β =>
    w353196 (fun s => P.w107538 s) ξ z (I β) (fun t => hu0 β t) (fun t => w892859 _) (fun t => w983910 (β, t))
      (fun s t => w976226 s _)
  have w713276 : ∀ β, w015344 (fun l => z.val (ξ l)) (fun s l => z.val (P.w107538 s (ξ l))) (I β) ≠ 0 := fun β => by
    rw [(hfr β).2]
    exact (v122144 z (hfr β).1 (w257781 β) (w513829 β)).1
  have key := hineq (I ∘ a) (I ∘ b) (fun w => w713276 (a w)) (fun w => w713276 (b w))
  have heq : w449595 (fun β => z.val (P.w965591 (u β))) (fun β i => z.val (u β i)) a b =
      w449595 (w015344 (fun l => z.val (ξ l)) (fun s l => z.val (P.w107538 s (ξ l))))
        (fun J s => z.val (ξ (J s))) (I ∘ a) (I ∘ b) := by
    have : (fun β => z.val (P.w965591 (u β))) =
        fun β => w015344 (fun l => z.val (ξ l)) (fun s l => z.val (P.w107538 s (ξ l))) (I β) :=
      funext fun β => ((hfr β).2).symm
    rw [this]
    rfl
  rw [heq]
  refine key.trans ?_
  have hc : (g + 1) * card (Fin P.n ⊕ B × Fin P.n) * G (G g) * (P.M + 1) ≤ G (G (G g)) + 1 :=
    (w101150 hG (by omega) (by omega) le_rfl (by omega)).trans (Nat.le_succ _)
  have hhx := w616846 (fun l => z.val (ξ l)) (fun i => z.val (P.x i))
    (by simp only [P.x_zero, v511997]) (G (G g)) g (G (G (G g)))
    (fun l => w774704 F z (fun f hf => hmem f (Or.inl hf)) (ξ l) (Finset.mem_image_of_mem _ (Finset.mem_univ l))) hc
  set d := finrank ℚ F
  have w188020 : d + G (G (G (G g)) + d) ≤ G' (g + d) := by
    have h1 : G (G (G g)) ≤ G^[3] (g + d) := w496146 hG (le_refl 3) (Nat.le_add_right g d)
    have h2 : d ≤ G^[3] (g + d) := w496146 hG (Nat.zero_le 3) (Nat.le_add_left d g)
    have h3 : G (G (G (G g)) + d) ≤ G^[5] (g + d) := by
      rw [Function.iterate_succ_apply']
      exact hG.1 (w877084 hG h1 h2)
    have h4 : d ≤ G^[5] (g + d) := w496146 hG (Nat.zero_le 5) (Nat.le_add_left d g)
    exact (w877084 hG h4 h3).trans (w659456 w633919 (by norm_num) _)
  have w687515 : (d : ℝ) + G (G (G (G g)) + d) ≤ G' (g + d) := by exact_mod_cast w188020
  have w831488 := w865134 F
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  simp only [w300917]
  nlinarith

end w439130.V.w618655.w798481
