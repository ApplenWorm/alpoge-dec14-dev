import P.M30023
import P.M57869
import P.M22530
import P.M62124

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w837530.v821721
open Matrix Complex w581521 w581521.L w175273 w175273.S w175273.w738394 w892357
open w810138 (w613553 v460876 w300491 w238469 w805591 w073643 w040329)
open w228282 (v602622 w601501 w772616 w599178 w819929 w694113 v708981 v918804)
open w175273.w675311 (v510590 w813652)
open w175273.w205455 (w723876 w743961)
variable {n g r : ℕ} {D : w194980 n} {μ₀ μ x y : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲) {A : w427199 n ℝ}

theorem w399631 : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
theorem w218382 (l : w810138.v804937) {τ τ' : w300491 g} (t : τ ∈ w810138.w499241 g) (t' : τ' ∈ w810138.w499241 g) {γ : v460876 g ℝ} (d : γ.det ^ 2 = 1)
    (h : v708981 γ * v708981 (w040329 τ') = v708981 (w040329 τ) * v708981 γ) :
    ‖(w805591 τ * v708981 γ * fromRows (1 : w300491 g) (0 : w300491 g)).det‖ ^ 2 * (τ'.map im).det = (τ.map im).det := by
  have c : ∀ τ ∈ w810138.w499241 g, v708981 (w040329 τ) * w073643 τ = I • w073643 τ := fun τ t => (((l g).1 τ t).2.2.2.2 _).2 rfl
  have z : w805591 τ * v708981 γ * w073643 τ' = 0 := by
    have := w353303 t.1 (w666946 ofRealHom ((l g).1 τ t).2.1)
    erw [c τ t, transpose_smul, Matrix.smul_mul, ← w219570 t.1] at this
    have k : w805591 τ * (v708981 (w040329 τ) * v708981 γ) * w073643 τ' = I • (w805591 τ * v708981 γ * w073643 τ') := by
      rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, c τ' t', Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc]
    erw [← Matrix.mul_assoc, this, Matrix.neg_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul, neg_eq_iff_add_eq_zero, ← add_smul,
      ← two_mul] at k
    exact (smul_eq_zero.1 k).resolve_left w399631
  generalize hm : w805591 τ * v708981 γ * fromRows (1 : w300491 g) (0 : w300491 g) = m
  have e1 : w805591 τ * v708981 γ = m * w805591 τ' := by
    rw [← fromCols_toCols (w805591 τ * v708981 γ)] at z hm ⊢
    rw [w073643, fromCols_mul_fromRows, Matrix.mul_one] at z
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at hm
    rw [w805591.eq_1 τ', mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← hm, eq_neg_of_add_eq_zero_right z]
  have o : ∀ τ : w300491 g, (w805591 τ).map (starRingEnd ℂ) = w805591 (τ.map (starRingEnd ℂ)) := fun τ => by
    ext i (j | j) <;> simp [w805591, one_apply]
  have e2 := congrArg (·.map (starRingEnd ℂ)) e1
  simp only [Matrix.map_mul, o, show (v708981 γ).map (starRingEnd ℂ) = v708981 γ from Matrix.ext fun _ _ => conj_ofReal _] at e2
  have dt : ∀ τ : w300491 g, (fromRows (w805591 τ) (w805591 (τ.map (starRingEnd ℂ)))).det = (2 * I) ^ g * (τ.map im).det := fun τ => by
    rw [w805591, w805591, fromRows_fromCols_eq_fromBlocks, det_fromBlocks_one₁₁, show _ - _ = (2 * I) • v708981 (τ.map im) from
      Matrix.ext fun i j => by simp [v708981, Complex.ext_iff, ← two_mul], det_smul, Fintype.card_fin]
    exact congrArg _ (ofRealHom.map_det _).symm
  have w694113 : fromRows (w805591 τ) (w805591 (τ.map (starRingEnd ℂ))) * v708981 γ =
      fromBlocks m 0 0 (m.map (starRingEnd ℂ)) * fromRows (w805591 τ') (w805591 (τ'.map (starRingEnd ℂ))) := by
    rw [fromRows_mul, e1, e2, fromBlocks_mul_fromRows]; simp
  have w033666 := congrArg (fun X => ‖det X‖) w694113
  simp only [det_mul, dt, det_fromBlocks_zero₂₁, norm_mul, norm_real, Real.norm_of_nonneg t.2.det_pos.le,
    Real.norm_of_nonneg t'.2.det_pos.le, show (v708981 γ).det = γ.det from (ofRealHom.map_det _).symm,
    show (m.map (starRingEnd ℂ)).det = starRingEnd ℂ m.det from ((starRingEnd ℂ).map_det _).symm, norm_conj,
    show ‖γ.det‖ = 1 from (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [← norm_pow, d, norm_one])] at w033666
  exact mul_left_cancel₀ (norm_ne_zero_iff.2 (pow_ne_zero g w399631)) (by linarith)

theorem w232501 {m : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : v708981 X *ᵥ star x = star (v708981 X *ᵥ x) := by ext; simp [v708981, mulVec, dotProduct]
theorem w707031 (m : μ ∈ v202846 D μ₀) : v132881 D ℂ *ᵥ (μ + star μ) = -v508012 ℂ D.w := by
  obtain ⟨y, v, s, h, w573381, hs, o⟩ := connectedComponentIn_subset _ _ m
  have := (w175670 h w573381 hs).1
  rw [← show μ = w539019 D y v s from o, ← w352864 ofRealHom] at this
  erw [mulVec_add, ← w352864 ofRealHom, w232501, this]
  ext; simp [v337716, w175273.v508012]; ring
theorem w802658 (h₀ : μ₀ ∈ w715738 D) (h : w323984 D μ₀ A) (o : v132881 D ℂ *ᵥ y = 0) : v132881 D ℂ *ᵥ v708981 A *ᵥ y = 0 := by
  have p := w707031 (mem_connectedComponentIn h₀)
  have p' := w707031 (w830728 h (mem_connectedComponentIn h₀))
  rw [← w232501, ← mulVec_add] at p'
  generalize μ₀ + star μ₀ = x at p p'
  have k : ∀ x z, v132881 D ℂ *ᵥ x = -v508012 ℂ D.w → v132881 D ℂ *ᵥ ad D.L ℂ x *ᵥ z = 0 := fun x z p => by
    rw [(w162415 x z).1, p, w846479, neg_mulVec, show ad D.L ℂ (v508012 ℂ D.w) *ᵥ _ = _ from v674970 z]; simp
  have d := v989340 (D := D) (ad D.L ℂ x *ᵥ w047994 D ℂ *ᵥ y)
  rw [k _ _ p, (w162415 x _).2.1, p, (w452417 (v881710 y)).1, (w452417 (v881710 y)).2.1, w846479, neg_mulVec,
    show ad D.L ℂ (v508012 ℂ D.w) *ᵥ _ = _ from v881710 y, mulVec_zero] at d
  have s := add_mem (w066881 (D := D) (ad D.L ℂ x *ᵥ w047994 D ℂ *ᵥ y)) (w066881 y)
  rw [show y = w260135 D ℂ *ᵥ ad D.L ℂ x *ᵥ w047994 D ℂ *ᵥ y + w260135 D ℂ *ᵥ y - ad D.L ℂ x *ᵥ w047994 D ℂ *ᵥ y by
    linear_combination (norm := module) o - d - v989340 (D := D) y, mulVec_sub, S.w986581 h.2.2.1 s, (w410487.1 h.2.1).w059037, mulVec_sub, k _ _ p',
      (w730162 s).1, sub_zero]
theorem w031806 : w246276 ℂ e.α *ᵥ x = 0 ↔ v132881 D ℂ * ad D.L ℂ x = 0 :=
  ⟨fun h => w577332 fun φ => by
    rw [← w362457, w222755, S.w194913, (w675311.w858388 e).1 (by rw [← w783970, h]; exact funext fun _ => map_zero φ), Matrix.map_zero _ (map_zero φ)],
  fun h => w967535 fun φ => by rw [w783970, w675311.w858388, ← S.w194913, ← w222755, w362457, h, Matrix.map_zero _ (map_zero φ)]⟩
theorem w262166 (x : w295602 n ℂ) : w246276 ℂ e.α * ad D.L ℂ x = ad B.D.L ℂ (w246276 ℂ e.α *ᵥ x) * w246276 ℂ e.α :=
  w231635 fun y => by simpa only [mulVec_mulVec] using w205455.w341922 e x y
theorem v809484 (h₀ : μ₀ ∈ w715738 D) (h : w323984 D μ₀ A) : ∃ δ δ' : w427199 B.D.n ℂ, w246276 ℂ e.α * v708981 A = δ * w246276 ℂ e.α ∧ δ * δ' = 1 ∧ w954675 B.D.L δ ∧ δᴴ = δᵀ := by
  obtain ⟨s, hs⟩ := w675311.v762676 e
  replace hs : w246276 ℂ e.α * w246276 ℂ s = 1 := by rw [← w675402, hs, w568596]
  obtain ⟨hm, i⟩ : w954675 D.L (v708981 A) ∧ v708981 A * v708981 A⁻¹ = 1 := w205455.w171211 h
  have al : w246276 ℂ e.α * v708981 A = w246276 ℂ e.α * v708981 A * w246276 ℂ s * w246276 ℂ e.α := w231635 fun v => by
    have := (w031806 e).1 (show w246276 ℂ e.α *ᵥ (v - w246276 ℂ s *ᵥ w246276 ℂ e.α *ᵥ v) = 0 by rw [mulVec_sub, mulVec_mulVec, hs, one_mulVec, sub_self])
    simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, w031806, hm.w819044 i]
    exact w231635 fun t => by
      simp only [← mulVec_mulVec, zero_mulVec]
      exact w802658 h₀ h (by rw [mulVec_mulVec, this, zero_mulVec])
  refine ⟨_, w246276 ℂ e.α * (v708981 A⁻¹ * w246276 ℂ s), al, ?_, fun y => ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← al, Matrix.mul_assoc, ← Matrix.mul_assoc (v708981 A), i, Matrix.one_mul, hs]
  · have := w262166 e (w246276 ℂ s *ᵥ y)
    rw [mulVec_mulVec, hs, one_mulVec] at this
    rw [← Matrix.mul_one (_ * ad _ _ y), ← hs, ← Matrix.mul_assoc, Matrix.mul_assoc _ (ad _ _ y), ← this, ← Matrix.mul_assoc, ← al,
      Matrix.mul_assoc _ (v708981 A), hm, ← Matrix.mul_assoc, w262166]
    simp only [Matrix.mul_assoc, mulVec_mulVec]
  · ext; simp [mul_apply, w246276, v708981]

def w427383 (x : w295602 n ℂ) : w772616 g r ℂ := of fun i j => (w246276 ℂ (v510590 e j) *ᵥ x) i
theorem w279770 {c a v S} (h : w723876 e ℂ x = v602622 c a v S) : w427383 e x = v := w577332 fun φ => Matrix.ext fun i j => by
  have := congrFun (w783970 φ (v510590 e j) x) i
  rw [w675311.w233229] at this
  exact this.trans ((congrFun₂ ((w205455.w917594 e φ.toAddMonoidHom x).trans (w205455.w860369 e _)) _ _).symm.trans (congrArg φ ((congrFun₂ h _ _).trans (w738394.w974510 ..))))
variable (a : w481439) (w988505 : ∀ {x}, v132881 D ℂ *ᵥ x = 0 → ∃ S, w723876 e ℂ x = v602622 0 0 (w427383 e x) S)
include a w988505
theorem w807980 (m : μ ∈ v202846 D μ₀) (o : v132881 D ℂ *ᵥ x = 0) (j) :
    v708981 (w040329 (v918804 (e.σ μ).1)) *ᵥ w246276 ℂ (v510590 e j) *ᵥ x = w246276 ℂ (v510590 e j) *ᵥ ((2 * I) • ad D.L ℂ μ *ᵥ x + I • x) := by
  obtain ⟨S, h⟩ := w988505 o
  have := (w743961 e ((2 * I) • μ) x).symm
  rw [map_smul, ← (w205455.v749107 e m).2.2.2, (a.l.w751528 g r _ (w205455.v749107 e m).1).2.2.1, h, ((a.l.w057649 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2
    (show w238469 (v708981 (w040329 (v918804 (e.σ μ).1))) from w666946 ofRealHom ((a.G.f.w079153 g).1 _ (w205455.v749107 e m).1.2).2.1) w728920, w758509, smul_mulVec] at this
  funext i
  have := congrFun₂ (w279770 e this.symm) i j
  simp only [Matrix.zero_mul, sub_zero, zero_smul, add_zero, Matrix.sub_apply, Matrix.smul_apply, w427383, of_apply, eq_sub_iff_add_eq] at this
  rw [mulVec_add, mulVec_smul _ I]
  exact this.symm
theorem w748279 (o : v132881 D ℂ *ᵥ x = 0) (o' : v132881 D ℂ *ᵥ y = 0) (j) : (w246276 ℂ (v510590 e j) *ᵥ x) ⬝ᵥ (-J (Fin g) ℂ) *ᵥ w246276 ℂ (v510590 e j) *ᵥ y =
    2⁻¹ * w723876 e ℂ (ad D.L ℂ x *ᵥ y) (w694113 g r (.inr (.inl j))) (w694113 g r (.inr (.inr j))) := by
  obtain ⟨S, h⟩ := w988505 o
  obtain ⟨S', h'⟩ := w988505 o'
  rw [w743961, h, h', ((a.l.w057649 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 w728920 w728920, show v602622 _ _ _ _ _ _ = w601501 (w427383 e x) (w427383 e y) j j by simp [v602622, w228282.w683382],
    w601501, Matrix.sub_apply, ← transpose_apply ((w427383 e y)ᵀ * _ * _), transpose_mul, transpose_mul, J_transpose, transpose_transpose,
    Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_mulVec, dotProduct_neg, Matrix.neg_apply]
  exact (show ∀ t : ℂ, -t = 2⁻¹ * (-t - t) from fun _ => by ring) _
theorem w868153 (h₀ : μ₀ ∈ w715738 D) (h : w323984 D μ₀ A) : ∃ γ : v460876 g ℝ, γ.det ^ 2 = 1 ∧ (∀ x, v132881 D ℂ *ᵥ x = 0 → w427383 e (v708981 A *ᵥ x) = v708981 γ * w427383 e x) ∧
    ∀ μ ∈ v202846 D μ₀, v708981 γ * v708981 (w040329 (v918804 (e.σ μ).1)) = v708981 (w040329 (v918804 (e.σ (v708981 A *ᵥ μ)).1)) * v708981 γ := by
  obtain ⟨F, hF⟩ := w675311.w439204 e a
  obtain ⟨γ, eγ⟩ : ∃ γ : v460876 g ℝ, v708981 γ = ∑ j, w246276 ℂ (v510590 e j) * v708981 A * w246276 ℂ (F j) :=
    ⟨∑ j, w246276 ℝ (v510590 e j) * A * w246276 ℝ (F j), by ext; simp [v708981, w246276, mul_apply, Matrix.sum_apply]⟩
  have f1 : ∑ j, w246276 ℂ (v510590 e j) * w246276 ℂ (F j) = 1 := by
    simp only [← w675402]
    exact (map_sum (Rat.castHom ℂ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])
  have f2 : ∀ i j, w246276 ℂ (F i) * w246276 ℂ (v510590 e j) = if i = j then w047994 D ℂ else 0 := fun i j => by
    rw [← w675402, hF.2.2]
    split_ifs
    exacts [w250084, Matrix.map_zero _ Rat.cast_zero]
  have w207706 : ∀ j v, w246276 ℂ (F j) *ᵥ v ∈ G D ℂ 1 := fun j v => by
    rw [show F j = w047994 D ℚ * F j from w231635 fun v => by rw [← mulVec_mulVec, (w452417 (hF.2.1 j v)).2.1], w675402, w250084, ← mulVec_mulVec]
    exact v881710 _
  have w816711 : ∀ j, w246276 ℂ (v510590 e j) * w047994 D ℂ = w246276 ℂ (v510590 e j) := fun j => by rw [← w250084, ← w675402, w675311.w613636 e a]
  have gc : ∀ j x, v132881 D ℂ *ᵥ x = 0 → v708981 γ *ᵥ w246276 ℂ (v510590 e j) *ᵥ x = w246276 ℂ (v510590 e j) *ᵥ v708981 A *ᵥ x := fun j x o => by
    conv_rhs => rw [← v989340 (D := D) x, o, zero_add, mulVec_add, S.w986581 h.2.2.1 (w066881 x), mulVec_add]
    rw [← w816711, ← mulVec_mulVec (w260135 D ℂ *ᵥ x), (w730162 (w066881 x)).2.1, mulVec_zero, add_zero, w816711, eγ, mulVec_mulVec, Matrix.sum_mul]
    rw [Finset.sum_eq_single j (fun k _ o => ?_) (by simp)] <;> rw [Matrix.mul_assoc, f2]
    exacts [by rw [if_pos rfl, mulVec_mulVec, mulVec_mulVec], by simp [o]]
  refine ⟨γ, ?_, fun x o => Matrix.ext fun i j => (congrFun (gc j x o) i).symm, fun μ m => w231635 fun v => ?_⟩
  swap
  · rw [← one_mulVec v, ← f1, sum_mulVec, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have o := (w452417 (w207706 j v)).1
    simp only [← mulVec_mulVec]
    rw [w807980 e a w988505 m o, gc _ _ o, w807980 e a w988505 (w830728 h m) (w802658 h₀ h o), gc _ _ (by
      rw [mulVec_add, mulVec_smul, mulVec_smul, (w162415 _ _).1, o]; simp), mulVec_add (v708981 A), mulVec_smul, mulVec_smul, (w410487.1 h.2.1).w059037]
  have m := mem_connectedComponentIn h₀
  generalize hK : ∑ j, (v510590 e j * F j)ᵀ * -J (Fin g) ℚ * (v510590 e j * F j) = K
  have pd : (w246276 ℝ K * w040329 (v918804 (e.σ μ₀).1)).PosDef := by
    convert w675311.w977770 (w675311.w336586 e a m) (E := fun j => w246276 ℝ (v510590 e j * F j))
      ((map_sum (Rat.castHom ℝ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])) using 1
    rw [← hK, show w246276 ℝ _ = _ from map_sum (Rat.castHom ℝ).mapMatrix _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change w246276 ℝ _ * _ = _
    rw [w675402 _ (v510590 e j * F j), w675402 _ (-J _ ℚ), w675311.w778659, mul_assoc, hF.w557006 a h₀ m]
    simp only [mul_assoc]
  have w450000 : (w246276 ℂ K).det ≠ 0 := by
    rw [← w310194 ofRealHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ofReal_ne_zero.2 (left_ne_zero_of_mul ((det_mul _ _).symm.trans_ne pd.det_pos.ne'))
  have w456038 : (v708981 γ)ᵀ * w246276 ℂ K * v708981 γ = w246276 ℂ K := by
    rw [← hK, show w246276 ℂ _ = _ from map_sum (Rat.castHom ℂ).mapMatrix _ _, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => w307637 fun x y => ?_
    have o := fun x => (w452417 (w207706 j x)).1
    have u : w246276 ℂ (v510590 e j) * w246276 ℂ (F j) * v708981 γ = w246276 ℂ (v510590 e j) * v708981 A * w246276 ℂ (F j) := by
      rw [eγ, Matrix.mul_assoc, Matrix.mul_sum]
      rw [Finset.sum_eq_single j (fun k _ o => ?_) (by simp)] <;> simp only [← Matrix.mul_assoc (w246276 ℂ (F j)), f2]
      exacts [by rw [if_pos trivial, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w816711], by simp [o.symm]]
    change _ ⬝ᵥ (_ * w246276 ℂ _ * _) *ᵥ _ = _ ⬝ᵥ w246276 ℂ _ *ᵥ _
    rw [w675402 _ (v510590 e j * F j), w675402 _ (-J _ ℚ), w675311.w778659, show w246276 ℂ (-J (Fin g) ℚ) = -w246276 ℂ (J (Fin g) ℚ) from
      Matrix.ext fun _ _ => Rat.cast_neg _, w675311.w935606, w675402, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc _ _ (v708981 γ), u]
    simp only [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
    rw [w748279 e a w988505 (o _) (o _), w748279 e a w988505 (w802658 h₀ h (o _)) (w802658 h₀ h (o _)), ← (w410487.1 h.2.1).w059037, S.w986581 h.2.2.1 (w154881 (w207706 j x) (w207706 j y))]
  replace w456038 := congrArg det w456038
  rw [det_mul, det_mul, det_transpose, show (v708981 γ).det = γ.det from (ofRealHom.map_det _).symm] at w456038
  exact_mod_cast mul_left_cancel₀ w450000 (show _ * (γ.det ^ 2 : ℂ) = _ * 1 by linear_combination w456038)
end w837530.v821721
