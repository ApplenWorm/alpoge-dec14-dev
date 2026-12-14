import P.M27531

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.w675311
open Matrix Complex w581521 w581521.L w175273.S
open w810138 (w613553 w238469 v460876 w040329 v886128 w467740 w143928)
open w228282 (v602622 w601501 w683382 v453658 w694113 w772616 w599178 v918804 v708981 w419489 v879467)
variable {n g r : ℕ} {D : w194980 n} {μ₀ μ μ' : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲)

theorem w022505 {a b : Type} {A A' : Matrix a b ℤ} (h : A.map (Int.castRingHom ℚ) = A'.map (Int.castRingHom ℚ)) : A = A' :=
  Matrix.map_injective Int.cast_injective h
theorem w950700 {u u' : w427199 n ℚ} (h : w231743 1 u) (h' : w231743 1 u') (i : u * u' = 1) : ∃ γ : w473129 n, w430843 γ = u := by
  obtain ⟨Z, rfl⟩ := h.lift
  obtain ⟨Z', rfl⟩ := h'.lift
  have : Z * Z' = 1 := w022505 (by rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]; exact i)
  exact ⟨⟨Z, Z', this, mul_eq_one_comm.1 this⟩, rfl⟩
theorem w458150 {β : v460876 (g + r) ℚ} (h : w231743 1 β) (p : v879467 β) : ∃ γ : w467740 (g + r), w419489 γ ∧ v886128 γ.1 = β := by
  obtain ⟨Z, rfl⟩ := h.lift
  have j : (J (Fin (g + r)) ℤ).map (Int.castRingHom ℚ) = J _ ℚ := by ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite]
  refine ⟨⟨Z, SymplecticGroup.mem_iff.2 (w022505 ?_)⟩, fun k => funext fun i => Int.cast_injective (α := ℚ) ?_, rfl⟩
  · rw [Matrix.map_mul, Matrix.map_mul, j]; exact SymplecticGroup.mem_iff.1 p.1
  · simpa [w228282.low, Pi.single_apply] using congrFun (p.2 k) i
theorem w329596 {E : w063846} {δ : w473129 E.n} (h : w954675 E.L (w430843 δ)) {y} (m : y ∈ E.X) (m' : v089970 δ y ∈ E.X) : w581521.w323984 E.L E.y₀ δ := by
  have sub : ∀ {δ : w473129 E.n}, w954675 E.L (w430843 δ) → ∀ y ∈ E.X, v089970 δ y ∈ E.X → v089970 δ '' E.X ⊆ E.X := fun {δ} h y m m' => by
    refine .trans ((isPreconnected_connectedComponentIn.image _ (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
      ⟨y, m, rfl⟩ ?_) (connectedComponentIn_eq m').ge
    rintro _ ⟨x, o, rfl⟩
    exact w954675.w715738 (by rw [w656176, ← w738304]; exact w125084.1 h) (w619373 δ).1 (connectedComponentIn_subset _ _ o)
  refine ⟨fun x => w022505 ?_, (sub h y m m').antisymm fun z o => ⟨v089970 δ⁻¹ z, sub (h.v308409 (w002485 δ).1) _ m' ?_ ⟨z, o, rfl⟩, ?_⟩⟩
  · have c : ∀ x, (ad E.L ℤ x).map (Int.castRingHom ℚ) = ad E.L ℚ (Int.castRingHom ℚ ∘ x) := fun x => by
      ext; simp only [ad, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]; simp
    rw [Matrix.map_mul, Matrix.map_mul, c, c, show Int.castRingHom ℚ ∘ (δ.1 *ᵥ x) = _ from funext (RingHom.map_mulVec _ _ _)]
    exact h _
  · rwa [v089970, v089970, mulVec_mulVec, (w619373 δ).2, one_mulVec]
  · rw [v089970, v089970, mulVec_mulVec, (w619373 δ).1, one_mulVec]
theorem w977770 {a ι : Type} [Fintype a] [DecidableEq a] [Fintype ι] {Q : Matrix a a ℝ} {E : ι → Matrix a a ℝ} (p : Q.PosDef)
    (h : ∑ j, E j = 1) : (∑ j, (E j)ᵀ * Q * E j).PosDef :=
  .of_dotProduct_mulVec_pos (show _ᵀ = _ by simp [transpose_sum, transpose_mul, w606358 p, mul_assoc]) fun x z => by
    simp only [sum_mulVec, dotProduct_sum, ← mulVec_mulVec, star_trivial, dotProduct_mulVec x, vecMul_transpose]
    obtain ⟨j, o⟩ := not_forall.1 fun c : ∀ j, E j *ᵥ x = 0 => z (by rw [← one_mulVec x, ← h, sum_mulVec]; simp [c])
    exact Finset.sum_pos' (fun j _ => p.posSemidef.dotProduct_mulVec_nonneg _) ⟨j, Finset.mem_univ _, p.dotProduct_mulVec_pos o⟩
theorem w972899 {a : Type} [Fintype a] [DecidableEq a] {K K' : Matrix a a ℚ} {θ} (s : Kᵀ = -K) (s' : K'ᵀ = -K') (p : (w246276 ℝ K * θ).PosDef)
    (p' : (w246276 ℝ K' * θ).PosDef) : w246276 ℝ (K⁻¹ * K') * θ = θ * w246276 ℝ (K⁻¹ * K') := by
  have k : w246276 ℝ K⁻¹ * w246276 ℝ K = 1 := by rw [← w675402, w786746 p, w568596]
  have t : ∀ {K : Matrix a a ℚ}, Kᵀ = -K → (w246276 ℝ K * θ).PosDef → w246276 ℝ K * θ = -(θᵀ * w246276 ℝ K) := fun s p => by
    rw [← w606358 p, transpose_mul, ← w778659, s, ← mul_neg]; exact congrArg _ (Matrix.ext fun _ _ => Rat.cast_neg _)
  rw [w675402]
  linear_combination (norm := noncomm_ring) w246276 ℝ K⁻¹ * t s' p' - w246276 ℝ K⁻¹ * t s p * w246276 ℝ K⁻¹ * w246276 ℝ K' + k * θ * w246276 ℝ K⁻¹ * w246276 ℝ K' +
    w246276 ℝ K⁻¹ * θᵀ * mul_eq_one_comm.1 k * w246276 ℝ K'
theorem v201174 (j : Fin r) (x y : w295602 n ℚ) : (v510590 e j *ᵥ x) ⬝ᵥ (-J (Fin g) ℚ) *ᵥ v510590 e j *ᵥ y = 2⁻¹ * w601501 (w165243 e x) (w165243 e y) j j := by
  rw [w601501, Matrix.sub_apply, ← transpose_apply ((w165243 e y)ᵀ * _ * _), transpose_mul, transpose_mul, J_transpose, transpose_transpose,
    Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_mulVec, dotProduct_neg, w233229, w233229, Matrix.neg_apply]
  exact (show ∀ t : ℚ, -t = 2⁻¹ * (-t - t) from fun _ => by ring) _

variable (D μ₀) in
structure w272274 (u : w427199 n ℚ) : Prop where
  hm : w954675 D.L u
  fix : ∀ s ∈ G D ℚ 2, u *ᵥ s = s
  hi : ∀ y, v132881 D ℚ *ᵥ y = 0 → v132881 D ℚ *ᵥ u *ᵥ y = 0
  w : v132881 D ℚ *ᵥ u *ᵥ D.w = D.w
  mem : w246276 ℂ u *ᵥ μ₀ ∈ v202846 D μ₀
theorem w857491 : v132881 D ℚ *ᵥ D.w = D.w := (w899749 w579066).1
theorem w518100 (x : w295602 n ℚ) : ad D.L ℚ D.w *ᵥ x = w047994 D ℚ *ᵥ x + (2 : ℚ) • w260135 D ℚ *ᵥ x := by
  conv_lhs => rw [← v989340 (D := D) x, mulVec_add, mulVec_add, show ad D.L ℚ D.w *ᵥ _ = _ from v674970 x, show ad D.L ℚ D.w *ᵥ _ = _ from v881710 x,
    show ad D.L ℚ D.w *ᵥ _ = _ from w066881 x]
  simp
def w858857 (F : Fin r → Matrix (Fin n) (w613553 g) ℚ) (u : w427199 n ℚ) : v460876 g ℚ := ∑ j, v510590 e j * u * F j
variable {u u' : w427199 n ℚ}
theorem w272274.w731930 (q : w272274 D μ₀ u) (i : u * u' = 1) (x : w295602 n ℚ) : w731930 D ℚ (u *ᵥ x) = w731930 D ℚ x := by
  have : w825663 D.L ℚ *ᵥ D.w = w825663 D.L ℚ *ᵥ u *ᵥ D.w := by
    have := congrArg (· *ᵥ (w047994 D ℚ *ᵥ u *ᵥ D.w + (2 : ℚ)⁻¹ • w260135 D ℚ *ᵥ u *ᵥ D.w)) (w535527 (D := D) (R := ℚ))
    simp only [← mulVec_mulVec, mulVec_add (W D ℚ), mulVec_smul (W D ℚ), w306240.1 (v881710 _), w306240.1 (w066881 _), smul_smul, zero_mulVec] at this
    rw [← v989340 (D := D) (u *ᵥ D.w), q.w, add_assoc, mulVec_add, left_eq_add]
    simpa using this
  rw [w284523, w284523, w457702, show (u *ᵥ x) ⬝ᵥ w825663 D.L ℚ *ᵥ D.w = _ by
    rw [this, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, q.hm.w825663 i]]
theorem w272274.v599770 (q : w272274 D μ₀ u) (i : u * u' = 1) {s : Matrix (Fin n) (Fin B.D.n) ℚ} (hs : e.α * s = 1) : e.α * u = e.α * u * s * e.α :=
  w231635 fun v => by
    have := (w858388 e).1 (show e.α *ᵥ (v - s *ᵥ e.α *ᵥ v) = 0 by rw [mulVec_sub, mulVec_mulVec, hs, one_mulVec, sub_self])
    simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, w858388, q.hm.w819044 i]
    exact w231635 fun t => by
      simp only [← mulVec_mulVec, zero_mulVec]
      exact q.hi _ (by rw [mulVec_mulVec, this, zero_mulVec])
variable (a : w481439) (h₀ : μ₀ ∈ w715738 D)
include a h₀
include e in
theorem w342685 {γ : w473129 n} (h : w323984 D μ₀ (γ.1.map Int.cast)) : w272274 D μ₀ (w430843 γ) := by
  rw [← w738304] at h
  generalize w430843 γ = u at h
  have m := mem_connectedComponentIn h₀
  have m' : w246276 ℂ u *ᵥ μ₀ ∈ v202846 D μ₀ := h.2.2.2.subset ⟨_, m, congrArg (· *ᵥ μ₀) (w310194 ofRealHom u)⟩
  have hm : w954675 D.L u := w125084.2 h.2.1
  have fix : ∀ s ∈ G D ℚ 2, u *ᵥ s = s := fun s o => funext fun i => Rat.cast_injective (α := ℝ)
    (congrFun ((w358567 u s).symm.trans (h.2.2.1 _ (w498036 (Rat.castHom ℝ) o))) i)
  obtain ⟨φ, q⟩ := w268028 e a
  have p := (q _ m _ rfl).2
  have p' := (q _ m' _ (by rw [← mulVec_smul, w783970])).2
  generalize φ ∘ ((2 * I) • μ₀) = x at p p'
  have k : ∀ x z, v132881 D ℚ *ᵥ x = -D.w → v132881 D ℚ *ᵥ ad D.L ℚ x *ᵥ z = 0 := fun x z p => by
    rw [(w162415 x z).1, p, w846479, neg_mulVec, show ad D.L ℚ D.w *ᵥ _ = _ from v674970 z]; simp
  have hi : ∀ y, v132881 D ℚ *ᵥ y = 0 → v132881 D ℚ *ᵥ u *ᵥ y = 0 := fun y o => by
    have d := v989340 (D := D) (ad D.L ℚ x *ᵥ w047994 D ℚ *ᵥ y)
    rw [k _ _ p, (w162415 x _).2.1, p, (w452417 (v881710 y)).1, (w452417 (v881710 y)).2.1, w846479, neg_mulVec, show ad D.L ℚ D.w *ᵥ _ = _ from v881710 y, mulVec_zero] at d
    have s := add_mem (w066881 (D := D) (ad D.L ℚ x *ᵥ w047994 D ℚ *ᵥ y)) (w066881 y)
    rw [show y = w260135 D ℚ *ᵥ ad D.L ℚ x *ᵥ w047994 D ℚ *ᵥ y + w260135 D ℚ *ᵥ y - ad D.L ℚ x *ᵥ w047994 D ℚ *ᵥ y by
      linear_combination (norm := module) o - d - v989340 (D := D) y, mulVec_sub, fix _ s, hm.w059037, mulVec_sub, k _ _ p', (w730162 s).1, sub_zero]
  refine ⟨hm, fix, hi, ?_, m'⟩
  have := hi (x + D.w) (by rw [mulVec_add, p, w857491, neg_add_cancel])
  rwa [mulVec_add, mulVec_add, p', neg_add_eq_zero, eq_comm] at this
section
variable {e} {F : Fin r → Matrix (Fin n) (w613553 g) ℚ} (hF : w813652 e F)
include hF
omit a h₀ in
theorem w813652.ext {A A' : v460876 g ℚ} (h : ∀ y, v132881 D ℚ *ᵥ y = 0 → A * w165243 e y = A' * w165243 e y) : A = A' := w231635 fun v => by
  rw [← one_mulVec v, ← hF.1, sum_mulVec, mulVec_sum, mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mulVec_mulVec, w233229]
  exact funext fun i => congrFun (congrFun (h _ (w452417 (hF.2.1 j v)).1) i) j
omit a h₀ in
theorem w813652.v271234 (j) : w858857 e F u * v510590 e j = v510590 e j * (u * w047994 D ℚ) := by
  rw [w858857, Matrix.sum_mul, Finset.sum_eq_single j (fun k _ o => ?_) (by simp)] <;> rw [Matrix.mul_assoc, hF.2.2]
  exacts [by rw [if_pos rfl, Matrix.mul_assoc], by simp [o]]
variable (q : w272274 D μ₀ u) (i : u * u' = 1)
include q
omit h₀ in
theorem w813652.w991681 (y) : w858857 e F u * w165243 e y = w165243 e (u *ᵥ w047994 D ℚ *ᵥ y) ∧ (v132881 D ℚ *ᵥ y = 0 → w858857 e F u * w165243 e y = w165243 e (u *ᵥ y)) := by
  have := (w844588 e (A := w858857 e F u) (x := y) (y := u *ᵥ w047994 D ℚ *ᵥ y)).2 fun j => by simp only [mulVec_mulVec, hF.v271234]
  refine ⟨this, fun o => ?_⟩
  conv_rhs => rw [← v989340 (D := D) y, o, zero_add, mulVec_add, q.fix _ (w066881 y), map_add, (v975481 e a (v113116 e a (w066881 y))).2.1, add_zero, ← this]
theorem w813652.w763547 : (w858857 e F u)ᵀ * (∑ j, (v510590 e j * F j)ᵀ * -J (Fin g) ℚ * (v510590 e j * F j)) * w858857 e F u =
    ∑ j, (v510590 e j * F j)ᵀ * -J (Fin g) ℚ * (v510590 e j * F j) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => w307637 fun x y => ?_
  have o := fun x => (w452417 (hF.2.1 j x)).1
  rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc _ _ (w858857 e F u), ← (hF.w471465 a).1 ⟨_, hF.v271234⟩]
  simp only [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, (w844588 e).1 ((hF.w991681 a q _).2 (o _)), v201174]
  rw [w356495 e a h₀ (o _) (o _), w356495 e a h₀ (q.hi _ (o _)) (q.hi _ (o _)), ← q.hm.w059037, q.fix _ (w361513 (hF.2.1 j x) (hF.2.1 j y))]
include i
theorem w813652.v413562 (x) : w858857 e F u * v180813 e x = v180813 e (u *ᵥ x) * w858857 e F u := hF.ext fun y o => by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, w691979 e a h₀ x o, (hF.w991681 a q y).2 o, w691979 e a h₀ _ (q.hi _ o), q.w731930 i, ← q.hm.w059037, ← mulVec_smul, ← mulVec_sub,
    (hF.w991681 a q _).2 (by rw [mulVec_sub, mulVec_smul, (w162415 x y).1, o]; simp)]
theorem w813652.rel (s : w858857 e F u ∈ symplecticGroup (Fin g) ℚ) (x) : e.ρ (u *ᵥ x) * v453658 (w858857 e F u) (-w165243 e (u *ᵥ D.w)) (-(2 : ℚ)⁻¹ • w603763 e (u *ᵥ D.w)) =
    v453658 (w858857 e F u) (-w165243 e (u *ᵥ D.w)) (-(2 : ℚ)⁻¹ • w603763 e (u *ᵥ D.w)) * e.ρ x := by
  have w := (v489398 e a h₀ (u *ᵥ D.w)).trans (((a.l.w057649 g r).1 ℚ _ (-1) 0 _ _ _ _ _ _).2.1.2 ⟨by
    rw [q.w731930 i]; exact (((a.l.w057649 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 ((v489398 e a h₀ _).symm.trans (w120991 e a))).1, rfl, rfl, rfl⟩)
  have k := fun x => (v975481 e a (w787984 e a w (v489398 e a h₀ (u *ᵥ x)))).2
  simp only [← q.hm.w059037, q.w731930 i, show v180813 e (u *ᵥ D.w) = 0 by rw [← (w462872 e a _).1, q.w, (v975481 e a (w120991 e a)).1], w518100, mulVec_add, mulVec_smul,
    q.fix _ (w066881 _), map_add, map_smul, (w462872 e a _).2.2, (v975481 e a (v113116 e a (w066881 _))).2.1, ← (hF.w991681 a q _).1] at k
  obtain ⟨w456038, w475049⟩ := k x
  have w303567 := (k (w047994 D ℚ *ᵥ x)).2
  rw [(w452417 (v881710 x)).2.1, (v975481 e a (v321794 e a (v881710 x))).2.2, w334558 (k := 0) (v881710 x), ← (hF.w991681 a q _).1] at w303567
  rw [v489398 e a h₀ x, w391106 a s _ _ _ _ _ (w479829 e a x).2.1, v489398 e a h₀ (u *ᵥ x), q.w731930 i, hF.v413562 a h₀ q i,
    mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det s)]
  replace w456038 : w165243 e (u *ᵥ x) = w858857 e F u * w165243 e x - v180813 e (u *ᵥ x) * -w165243 e (u *ᵥ D.w) + -w731930 D ℚ x • -w165243 e (u *ᵥ D.w) := by
    rw [Matrix.mul_neg]; rw [Matrix.zero_mul] at w456038; linear_combination (norm := module) -w456038
  rw [w456038] at w475049 ⊢
  congr 2
  simp only [w601501, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul, Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul,
    transpose_add, transpose_sub, transpose_neg, transpose_smul] at w475049 w303567 ⊢
  linear_combination (norm := module) -(2 : ℚ)⁻¹ • w475049 - (2 : ℚ)⁻¹ • w303567
end
theorem lift : ∃ N, 0 < N ∧ ∀ γ : w473129 n, w323984 D μ₀ (γ.1.map Int.cast) → w323984 D μ₀ (γ⁻¹.1.map Int.cast) → w217210 N γ.1 1 →
    ∃ (β : w467740 (g + r)) (δ : w473129 B.D.n), w419489 β ∧ w581521.w323984 B.D.L B.D.y₀ δ ∧ v667774 e (v886128 β.1) (w430843 δ) (w430843 γ) := by
  obtain ⟨F, hF⟩ := w439204 e a
  obtain ⟨s, hs⟩ := v762676 e
  generalize hK : ∑ j, (v510590 e j * F j)ᵀ * -J (Fin g) ℚ * (v510590 e j * F j) = K
  have pd : ∀ μ ∈ v202846 D μ₀, (w246276 ℝ K * w040329 (v918804 (e.σ μ).1)).PosDef := fun μ m => by
    convert w977770 (w336586 e a m) (E := fun j => w246276 ℝ (v510590 e j * F j))
      ((map_sum (Rat.castHom ℝ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])) using 1
    rw [← hK, show w246276 ℝ _ = _ from map_sum (Rat.castHom ℝ).mapMatrix _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change w246276 ℝ _ * _ = _
    rw [w675402 _ (v510590 e j * F j), w675402 _ (-J _ ℚ), w778659, mul_assoc, hF.w557006 a h₀ m]
    simp only [mul_assoc]
  have cm := fun μ (m : μ ∈ v202846 D μ₀) => w972899 (by simp [← hK, transpose_sum, mul_assoc, -transpose_mul, transpose_mul (_ : v460876 g ℚ)])
    (by simp) (pd μ m) (w336586 e a m)
  obtain ⟨M, hM, h⟩ := w804041 (w431114 K (K⁻¹ * -J (Fin g) ℚ))
  have w652651 : IsLinearMap ℚ (w858857 e F) := ⟨by simp [w858857, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib], by simp [w858857, Finset.smul_sum]⟩
  obtain ⟨N, hN, ⟨h1, h2⟩, h3, h4⟩ := w804041 (w258983 (w258983 (w033476 w652651 hM) (w033476 (f := fun X : w427199 n ℚ => e.α * X * s)
    ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ one_pos)) (w258983
    (w033476 (f := fun X : w427199 n ℚ => w165243 e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos)
    (w033476 (f := fun X : w427199 n ℚ => w603763 e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos)))
  refine ⟨N, hN, fun γ A A' c => ?_⟩
  have q := w342685 e a h₀ A
  have q' := w342685 e a h₀ A'
  obtain ⟨i, i'⟩ := w002485 γ
  have c : w231743 N (w430843 γ - 1) := w981454 c
  have c' : w231743 N (w430843 γ⁻¹ - 1) := by simpa [sub_mul, i] using (c.w093127 (B := w430843 γ⁻¹) (w881329 _)).v480196
  generalize w430843 γ = u, w430843 γ⁻¹ = u' at q q' i i' c c'
  have m := mem_connectedComponentIn h₀
  replace h1 : ∀ X, w231743 N (X - 1) → w231743 M (w858857 e F X - 1) ∧ w231743 1 (w858857 e F X) ∧ w231743 1 (e.α * X * s) := fun X c => by
    have := h1 _ c
    rw [w652651.map_sub, show w858857 e F 1 = 1 by simpa [w858857] using hF.1] at this
    exact ⟨this, by simpa using this.v122109.add w008213, by simpa [Matrix.mul_sub, Matrix.sub_mul, hs] using (h2 _ c).v122109.add w008213⟩
  have w403562 : w917840 (w246276 ℂ u *ᵥ μ₀) = w246276 ℝ u *ᵥ w917840 μ₀ := w124797 fun φ => by
    rw [w783970]
    exact .trans (by rw [mulVec_smul]; rfl) (w783970 (φ ∘ₗ reLm.restrictScalars ℚ) u ((2 * I) • μ₀))
  have sp : w858857 e F u ∈ symplecticGroup (Fin g) ℚ := SymplecticGroup.mem_iff'.2 (by
    have k := hK ▸ hF.w763547 a h₀ q
    have k' := mul_eq_one_comm.1 (w786746 (pd _ m))
    have := h _ _ _ _ (hF.ext fun y o => by
      rw [Matrix.mul_assoc, (hF.w991681 a q' y).2 o, (hF.w991681 a q _).2 (q'.hi _ o), mulVec_mulVec, i, one_mulVec, Matrix.one_mul])
      (h1 _ c).1 (h1 _ c').2.1 k (pd _ q.mem) (cm _ m) (cm _ q.mem)
      (w577332 fun φ => by rw [w222755, w565251, w137435 e a m, w137435 e a q.mem, w403562, w783970, hF.v413562 a h₀ q i])
    linear_combination (norm := noncomm_ring) (w858857 e F u)ᵀ * K * this + k * K⁻¹ * J (Fin g) ℚ + k' * J (Fin g) ℚ -
      (w858857 e F u)ᵀ * k' * J (Fin g) ℚ * w858857 e F u)
  have b := (h3 _ c).v480196
  have d := (h4 _ c).w942729 (-2⁻¹)
  rw [sub_mulVec, one_mulVec, map_sub] at b d
  rw [(v975481 e a (w120991 e a)).2.1, sub_zero] at b
  rw [(v975481 e a (w120991 e a)).2.2, sub_zero] at d
  obtain ⟨β, p, e1⟩ := w458150 (by simpa using w231743.add (w670045 (h1 _ c).1.v122109 b.v122109 ((b.v122109.v159054.w093127 w387731).w093127 (h1 _ c).2.1)
      ((d.mono (-1) (by simp)).v121055 ((((b.v159054.w093127 w387731).w093127 b.v122109).w942729 _).mono 1 (by simp)))) w008213)
    ((((a.l.w051665 g r).1 ℚ).1 _).2 ⟨_, sp, -w165243 e (u *ᵥ D.w), -(2 : ℚ)⁻¹ • w603763 e (u *ᵥ D.w), (w479829 e a _).2.2.smul _, rfl⟩)
  obtain ⟨δ, e2⟩ := w950700 (h1 _ c).2.2 (h1 _ c').2.2 (by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← q.v599770 e i hs, Matrix.mul_assoc e.α, i, Matrix.mul_one, hs])
  have R : v667774 e (v886128 β.1) (w430843 δ) u := ⟨e2 ▸ q.v599770 e i hs, e1 ▸ hF.rel a h₀ q i sp⟩
  refine ⟨β, δ, p, w329596 (fun x => w231635 fun y => ?_) (w023841 e m).1.2 ?_, R⟩
  · rw [← one_mulVec x, ← one_mulVec y, ← hs]
    simp only [← mulVec_mulVec, ← w262166, ← R.v599770, q.hm.w059037]
  · convert (w023841 e q.mem).1.2 using 1
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    simp only [v089970, ← w738304, ← mulVec_smul, ← w639108 e m, ← w639108 e q.mem, w403562, mulVec_mulVec, ← w675402, R.1]
end w175273.w675311
