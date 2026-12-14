import P.M47527

set_option autoImplicit false
noncomputable section
namespace w581521.w882884.w915899
open Matrix w581521.w397618 w581521.w243304 w581521.L
open w933418 (v921748 w940399 Eqv w524132 w277309 v083616 v159054 v261831)

theorem w101734 {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {H k k' : 𝔸} (h : H * H * H = H) (e : k' * k = 1)
    (r : H * (k * H * k') - k * H * k' * H = H - k * H * k') : L.w646443 H k ∧ L.w646443 H k' := by
  obtain ⟨a, b⟩ := w392085 h r
  obtain ⟨a', b'⟩ := w392085 (w938854 e h) (w169351 r)
  rw [w593613 e] at a a'
  rw [w667727 e] at b b'
  generalize hq : w415392 H = q at *
  generalize hr : w804872 H = s at *
  simp only [L.w646443, hq, hr]
  exact ⟨⟨by linear_combination (norm := noncomm_ring) q * k * q * e - a * k,
    by linear_combination (norm := noncomm_ring) s * k * s * e - k * s * e - b' * k⟩,
    by linear_combination (norm := noncomm_ring) e * q * k' * q - e * q * k' - k' * a',
    by linear_combination (norm := noncomm_ring) e * s * k' * s - k' * b⟩
def w689164 {n : ℕ} (L : w148367 n) {A : Type} [CommRing A] (t : A) (q a : w427199 n A) (ξ : w295602 n A) : A :=
  (q * (1 + ad L A (-ξ) + t • ad L A (-ξ) ^ 2) * a * q + (1 - q) * a * (1 - q)).det
theorem w732134 {n : ℕ} (L : w148367 n) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (t q a ξ) :
    f (w689164 L t q a ξ) = w689164 L (f t) (q.map f) (a.map f) (f ∘ ξ) := by
  have e : ∀ X : w427199 n A, f.mapMatrix (t • X) = f t • f.mapMatrix X := fun X => Matrix.ext fun i j => map_mul f _ _
  simp only [w689164, f.map_det, map_add, map_mul, map_sub, map_one, e, map_pow, w846479, map_neg]
  simp only [RingHom.mapMatrix_apply, w600122]
theorem w670393 {n : ℕ} {L : w148367 n} {A : Type} [CommRing A] {S : Subring A} {t : A} {ξ} (h : t ∈ S) (x : w493594 S ξ) :
    v327689 S (1 + ad L A ξ + t • ad L A ξ ^ 2) := (v327689.v122109.add (.ad x)).add (pow_two (ad L A ξ) ▸ ((v327689.ad x).mul (.ad x)).smul h)

variable {D : w063846} {c : w295602 D.n ℝ} {𝔱 : w508236 D.n} {p d d' d'' : ℕ} {v : v921748 p} {g g' δ : w427199 D.n ℚ} {ξ w005195 : w295602 D.n ℂ}
variable (c) in
def w596062 (g : w427199 D.n ℚ) : w295602 D.n ℂ := D.co c (v159054 g c)
theorem w246440 (m : c ∈ D.X) : v692636 D.L (v337716 c) := w906345 (connectedComponentIn_subset _ _ m)
theorem w725154 (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) : v926915 D.L (v337716 c) *ᵥ ξ = ξ := by
  conv_lhs => rw [← h, mulVec_mulVec, w992889, w055057 (w246440 m), ← w992889, h]
theorem w778835 (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) : ad D.L ℂ ξ ^ 3 = 0 := ((w337615 D).2.2 c m).2.1 ξ h
theorem w116488 (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) : D.e2 ξ * D.e2 (-ξ) = 1 := by
  rw [w063846.e2, w063846.e2, w846479]; exact w083234 (w778835 m h)
theorem w633736 (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) (h' : D.pm c *ᵥ w005195 = w005195) : D.e2 (ξ + w005195) = D.e2 ξ * D.e2 w005195 := by
  have k := congrArg (· *ᵥ w005195) (w661537 (L := D.L) (v337716 c) ξ)
  simp only [sub_mulVec, ← mulVec_mulVec, w725154 m h, w725154 m h', eq_sub_iff_add_eq] at k
  have u := congrArg (· *ᵥ ad D.L ℂ ξ *ᵥ w005195) (w246440 m)
  simp only [← mulVec_mulVec, ← k, mulVec_add] at u
  have z : ad D.L ℂ ξ *ᵥ w005195 = 0 := by linear_combination (norm := module) (6 : ℂ)⁻¹ • u
  have s := w343292 (L := D.L) ξ w005195
  rw [z, w611040, eq_comm, sub_eq_zero] at s
  have a := w778835 (ξ := ξ + w005195) m (by rw [mulVec_add, h, h'])
  have b := w778835 (ξ := ξ - w005195) m (by rw [mulVec_sub, h, h'])
  have a1 := w778835 m h
  have w747348 := w778835 m h'
  rw [w512220] at a
  rw [w550753] at b
  rw [w063846.e2, w063846.e2, w063846.e2, w512220]
  generalize ad D.L ℂ ξ = A at *
  generalize ad D.L ℂ w005195 = B at *
  have t1 : (6 : ℤ) • (A * B * B) = 0 := by
    linear_combination (norm := noncomm_ring) a + b - 2 * a1 + 4 * s * B + 2 * B * s
  have t2 : (6 : ℤ) • (A * A * B) = 0 := by
    linear_combination (norm := noncomm_ring) a - b - 2 * w747348 + 4 * A * s + 2 * s * A
  exact w451417 s (by linear_combination (norm := module) (6 : ℂ)⁻¹ • t1) (by linear_combination (norm := module) (6 : ℂ)⁻¹ • t2)
theorem w281695 (ch : N.w722121) (m : c ∈ D.X) (h : w940399 D D d g) : D.pm c *ᵥ w596062 c g = w596062 c g ∧
    (L.w646443 (v926915 D.L (v337716 c)) (v083616 g⁻¹ * D.e2 (w596062 c g)) ∧ L.w646443 (v926915 D.L (v337716 c)) (D.e2 (-w596062 c g) * v083616 g)) ∧
    (D.pm c * v083616 g⁻¹) *ᵥ w596062 c g = (D.pm c * v083616 g⁻¹) *ᵥ (Complex.I • v337716 c) ∧ w689164 D.L 2⁻¹ (D.pm c) (v083616 g⁻¹) 0 ≠ 0 := by
  obtain ⟨a, ⟨-, b⟩, e, -⟩ := ((ch D).1 c m).2 (v159054 g c) (h.2.1.2 c m)
  change D.pm c *ᵥ w596062 c g = w596062 c g at a
  rw [w957593, w124005] at b
  rw [w992889 D (v159054 g c), w124005, (w320326 h).v926915 (w233892 h), w593613 (w625542 h), ← w992889] at e
  have u := (w320326 (w991288 h)).up (w625542 h) b
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, w625542 h, one_mulVec] at u
  have i : v083616 g⁻¹ * D.e2 (w596062 c g) * (D.e2 (-w596062 c g) * v083616 g) = 1 := by
    rw [mul_assoc, ← mul_assoc (D.e2 _), w116488 m a, one_mul, w625542 h]
  have r := u.rel (w246440 m)
  rw [show v926915 D.L ((v083616 g⁻¹ * D.e2 (D.co c (v159054 g c))) *ᵥ v337716 c) = _ from ((w320326 (w991288 h)).mul (w226215 (w778835 m a))).v926915 i _] at r
  have k := w101734 (w246440 m) (mul_eq_one_comm.1 i) r
  refine ⟨a, k, ?_, fun z => e ?_⟩
  · have s := congrArg (· *ᵥ v337716 c) k.1.1
    have w := w725154 m a
    rw [v926915, smul_mulVec, w605519] at w
    have w' : ad D.L ℂ (w596062 c g) *ᵥ v337716 c = Complex.I • w596062 c g := by
      conv_rhs => rw [← w, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    have z : D.pm c *ᵥ v337716 c = 0 := by simp [w992889, w415392, v926915, smul_mulVec, add_mulVec, ← mulVec_mulVec, w567354]
    simp only [← mulVec_mulVec, sub_mulVec, z, sub_zero, one_mulVec, w063846.e2, add_mulVec, smul_mulVec, pow_two, w', mulVec_smul,
      w567354, smul_zero, add_zero, zero_mulVec, mulVec_add, ← w992889] at s ⊢
    rw [eq_neg_of_add_eq_zero_left s, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  · have := congrArg ((v083616 g).det * ·) z
    simp only [w689164, neg_zero, w611040, ← det_mul, mul_zero] at this
    rw [← this]
    refine congrArg _ ?_
    simp only [pow_two, mul_zero, smul_zero, add_zero, mul_one]
    linear_combination (norm := noncomm_ring) -(w233892 h * (1 - D.pm c))
theorem solve (hp : p.Prime) {T Y q : w427199 D.n ℂ} (t : v327689 (w254209 v) T) (y : v327689 (w254209 v) Y) (r : v327689 (w254209 v) q) (h : w493594 (w254209 v) w005195)
    (a : q *ᵥ ξ = ξ) (e : T *ᵥ ξ = T *ᵥ w005195) (n : ¬ v.V.valuation (T * q + Y * (1 - q)).det < 1) : w493594 (w254209 v) ξ := by
  have i := (t.mul r).add (y.mul (v327689.v122109.v121055 r))
  have u := (w389279 (w454151 i.det)).eq_of_not_lt n
  refine i.w333840 (w617407 hp i.det u) (inv_mul_cancel₀ fun z => by simp [z] at u) ?_
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, a, one_mulVec, sub_self, mulVec_zero, add_zero, e]
  exact t.v821038 h
theorem v187697 (ch : N.w722121) (m : c ∈ D.X) (hp : p.Prime) (h : w940399 D D d g) (h' : w940399 D D d' g') (r : v327689 (w254209 v) (D.pm c))
    (i : w493594 (w254209 v) (Complex.I • v337716 c)) (t : 2⁻¹ ∈ w254209 v) (a : v327689 (w254209 v) (v083616 g')) (x : w493594 (w254209 v) (w596062 c (g' * g)))
    (n : ¬ v.V.valuation (w689164 D.L 2⁻¹ (D.pm c) (v083616 g') (w596062 c (g' * g))) < 1) : w493594 (w254209 v) (w596062 c g) := by
  obtain ⟨b, -, e, -⟩ := w281695 ch m h
  have k := (w281695 ch m (w138600 h' h)).2.1.2.1
  refine solve hp ((r.mul (w670393 t fun i => neg_mem (x i))).mul a) ((v327689.v122109.v121055 r).mul a) r i b ?_ n
  rw [← w992889, w728465] at k
  have : D.pm c * D.e2 (-w596062 c (g' * g)) * v083616 g' = D.pm c * D.e2 (-w596062 c (g' * g)) * v083616 g' * v083616 g * (D.pm c * v083616 g⁻¹) := by
    linear_combination (norm := noncomm_ring) k * v083616 g⁻¹ - D.pm c * D.e2 (-w596062 c (g' * g)) * v083616 g' * w233892 h
  change (D.pm c * D.e2 (-w596062 c (g' * g)) * v083616 g') *ᵥ _ = (D.pm c * D.e2 (-w596062 c (g' * g)) * v083616 g') *ᵥ _
  rw [this, ← mulVec_mulVec, e, mulVec_mulVec]
theorem w118672 (ch : N.w722121) (m : c ∈ D.X) {S : Subring ℂ} (h : w940399 D D d g) (h' : w940399 D D d' g') (u : w940399 D D d'' δ) (t : 2⁻¹ ∈ S)
    (k : ∀ k, v327689 S k → L.w646443 (v926915 D.L (v337716 c)) k → v327689 S (v083616 δ⁻¹ * k * v083616 δ)) (a : v327689 S (v083616 g⁻¹)) (a' : v327689 S (v083616 g'))
    (x : w493594 S (w596062 c g)) (x' : w493594 S (w596062 c g')) (z : w493594 S (v083616 δ⁻¹ *ᵥ (-w596062 c g + w596062 c g'))) : v327689 S (v083616 (δ⁻¹ * (g⁻¹ * g') * δ)) := by
  obtain ⟨b, ⟨e, -⟩, -⟩ := w281695 ch m h
  obtain ⟨b', ⟨-, e'⟩, -⟩ := w281695 ch m h'
  have := ((k _ (a.mul (w670393 t x)) e).mul (w670393 (L := D.L) t z)).mul (k _ ((w670393 t fun i => neg_mem (x' i)).mul a') e')
  have s : D.e2 (v083616 δ⁻¹ *ᵥ (-w596062 c g + w596062 c g')) = v083616 δ⁻¹ * (D.e2 (-w596062 c g) * D.e2 (w596062 c g')) * v083616 δ := by
    rw [← w633736 m (by rw [mulVec_neg, b]) b', w063846.e2, w063846.e2, (w320326 (w991288 u)).w819044 (w625542 u)]
    simp only [mul_add, add_mul, mul_one, w625542 u, pow_two, mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [← mul_assoc (v083616 δ), w233892 u, one_mul]
  change v327689 S (v083616 δ⁻¹ * (v083616 g⁻¹ * D.e2 _) * v083616 δ * D.e2 _ * (v083616 δ⁻¹ * (D.e2 (-w596062 c g') * v083616 g') * v083616 δ)) at this
  have l : ∀ {A B : w427199 D.n ℂ}, A * B = 1 → ∀ X : w427199 D.n ℂ, A * (B * X) = X := fun e X => by rw [← mul_assoc, e, one_mul]
  simpa only [s, w728465, mul_assoc, l (w233892 u), l (w116488 m b), l (w116488 m b')] using this

theorem split (w072722 : w909851) (b : w524132 D c 𝔱) : ∃ (E E' : w427199 D.n ℂ) (w : Fin D.n → ℤ), E' * E = 1 ∧ v327689 w340002.toSubalgebra.toSubring E ∧
    v327689 w340002.toSubalgebra.toSubring E' ∧ (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ v926915 D.L (v337716 c) = E * diagonal (fun i => (w i : ℂ)) * E' ∧
    ∀ p (v : v921748 p) δ, w568236 v c 𝔱 δ → ∃ l : _ → ℂ, v083616 δ = E * diagonal l * E' ∧ ∀ i, v.V.valuation (l i) = v.V.valuation p ^ w i := by
  obtain ⟨-, -, e, al, k⟩ := w072722 D c 𝔱 b
  let E : w427199 D.n ℂ := of fun i j => e j i
  have i : e.toMatrix (Pi.basisFun ℂ _) * E = 1 := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have i' := mul_eq_one_comm.1 i
  have dg : ∀ (X : w427199 D.n ℂ) (l : _ → ℂ), (∀ i, X *ᵥ e i = l i • e i) → X = E * diagonal l * e.toMatrix (Pi.basisFun ℂ _) := fun X l h => by
    rw [show E * diagonal l = X * E from Matrix.ext fun a j => (mul_diagonal ..).trans ((mul_comm _ _).trans (congrFun (h j) a).symm),
      mul_assoc, i', mul_one]
  have q : v327689 w340002.toSubalgebra.toSubring E := fun i j => mem_algebraicClosure_iff.2 (al j i)
  have wt : ∀ i, ∃ w : ℤ, (w = -1 ∨ w = 0 ∨ w = 1) ∧ v926915 D.L (v337716 c) *ᵥ e i = (w : ℂ) • e i := fun i => by
    obtain ⟨l, h⟩ := (k i).1 (Complex.I • v337716 c) (Submodule.smul_mem _ _ (w101330.2 fun φ =>
      w990276.1 b.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    rw [w758509, ← v926915] at h
    have u := congrArg (· *ᵥ e i) (w246440 b.1.1)
    simp only [← mulVec_mulVec, h, mulVec_smul, smul_smul] at u
    have : (l - -1) * (l * (l - 1)) = 0 := by linear_combination smul_left_injective ℂ (e.ne_zero i) u
    simp only [mul_eq_zero, sub_eq_zero] at this
    rcases this with rfl | rfl | rfl
    exacts [⟨-1, by simp, by simpa using h⟩, ⟨0, by simp, by simpa using h⟩, ⟨1, by simp, by simpa using h⟩]
  choose w w247127 w187560 using wt
  refine ⟨E, _, w, i, q, fun a j => q.w333840 (x := fun a => e.toMatrix (Pi.basisFun ℂ _) a j) (w340002.inv_mem q.det)
    (inv_mul_cancel₀ (det_ne_zero_of_left_inverse i)) (fun a => ?_) a, w247127, dg _ _ w187560, fun p v δ ⟨⟨_, h⟩, f, _, t⟩ => ?_⟩
  · exact (i' ▸ v327689.v122109 : v327689 _ (E * _)) a j
  choose l h' using fun i => (k i).2 _ (w320326 h) fun x m => (Submodule.span_le (p := LinearMap.eqLocus (v083616 δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (w124005 δ _).symm.trans (congrArg v337716 ((w506176 δ a).trans (congrArg w729349 (f a m))))) m
  exact ⟨l, dg _ _ h', fun i => t _ _ _ (e.ne_zero i) (by rw [w758509]; exact w187560 i) (h' i)⟩
section
variable {E E' : w427199 D.n ℂ} {w : Fin D.n → ℤ} (i : E' * E = 1) (w247127 : ∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1)
  (e : v926915 D.L (v337716 c) = E * diagonal (fun i => (w i : ℂ)) * E')
include i w247127 e
theorem v236714 (m : c ∈ D.X) : ∃ (k : ℕ) (ε : Fin k → Fin D.n), k ≤ w293545 D.L D.y₀ ∧ E.submatrix id ε * E'.submatrix ε id = D.pm c := by
  let ε := (Fintype.equivFin {i // w i = 1}).symm
  have q : E.submatrix id (ε ·) * E'.submatrix (ε ·) id = D.pm c := by
    rw [w992889, e, w593613 i, w415392, diagonal_mul_diagonal, diagonal_add, ← diagonal_smul]
    ext a b
    simp only [mul_apply (N := E'), mul_apply (N := submatrix _ _ _), mul_diagonal, submatrix_apply, id]
    rw [ε.sum_comp fun s => E a s * E' s b, ← Finset.sum_subtype (Finset.univ.filter (w · = 1)) (by simp) fun s => E a s * E' s b,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases w247127 s with r | r | r <;> norm_num [r]
  refine ⟨_, _, ?_, q⟩
  have n : ∀ y ∈ D.X, D.w496948 ⊤ y := fun y a => ⟨a, fun _ _ _ _ => trivial, fun _ _ => w889875⟩
  have r : (D.pm c).rank ≤ w293545 D.L D.y₀ := by
    refine ((Submodule.finrank_mono (le_inf (fun _ _ => w101330.2 fun _ => Submodule.mem_top) le_rfl)).trans_eq (w301751 (n c m))).trans
      ((w098722 (n _ (mem_connectedComponentIn D.mem)) m).trans (Nat.div_le_div_right (Submodule.finrank_mono inf_le_right)))
  have o : E'.submatrix (ε ·) id * E.submatrix id (ε ·) = 1 := by
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, i]
    exact submatrix_one _ (Subtype.val_injective.comp ε.injective)
  refine le_trans ?_ ((rank_mul_le_left _ (E.submatrix id (ε ·))).trans ((rank_mul_le_right (E'.submatrix (ε ·) id) _).trans r))
  rw [← q, ← Matrix.mul_assoc, o, Matrix.one_mul, o, rank_one, Fintype.card_fin]
omit e in
theorem conj {H : w427199 D.n ℂ} (e : H = E * diagonal (fun i => (w i : ℂ)) * E') (hp : p.Prime) (a : v327689 v.V.toSubring E) (a' : v327689 v.V.toSubring E') (h : w940399 D D d δ) {l : _ → ℂ}
    (f : v083616 δ = E * diagonal l * E') (u : ∀ i, v.V.valuation (l i) = v.V.valuation p ^ w i) :
    v327689 v.V.toSubring ((p : ℂ) • v083616 δ) ∧ v327689 v.V.toSubring ((p : ℂ) • v083616 δ⁻¹) ∧
      ∀ k, v327689 v.V.toSubring k → L.w646443 H k → v327689 v.V.toSubring (v083616 δ⁻¹ * k * v083616 δ) := by
  have p0 : v.V.valuation p ≠ 0 := by simp [hp.ne_zero]
  have z : ∀ {x : ℂ} (k : ℤ), 0 ≤ k → v.V.valuation x = v.V.valuation p ^ k → x ∈ v.V := fun k o s =>
    w586507 (s.trans_le (zpow_le_one₀ (zero_lt_iff.2 p0) v.lt.le o))
  have f' : v083616 δ⁻¹ = E * diagonal (fun i => (l i)⁻¹) * E' := left_inv_eq_right_inv (w625542 h) (by
    rw [f, mul_assoc, mul_assoc E (diagonal fun i => (l i)⁻¹), ← mul_assoc E', i, one_mul, mul_assoc, ← mul_assoc (diagonal l), diagonal_mul_diagonal,
      show (fun i => l i * (l i)⁻¹) = fun _ => 1 from funext fun i => mul_inv_cancel₀ fun o => zpow_ne_zero _ p0 (by rw [← u, o, map_zero]),
      diagonal_one, one_mul, mul_eq_one_comm.1 i])
  have dg : ∀ l : Fin D.n → ℂ, (∀ i, p * l i ∈ v.V) → v327689 v.V.toSubring ((p : ℂ) • (E * diagonal l * E')) := fun l s => by
    rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    refine (a.mul fun x y => ?_).mul a'
    rw [diagonal_apply]; split_ifs; exacts [s x, zero_mem _]
  refine ⟨f ▸ dg _ fun x => z (1 + w x) (by have := w247127 x; omega) (by rw [map_mul, u, zpow_one_add₀ p0]),
    f' ▸ dg _ fun x => z (1 + -w x) (by have := w247127 x; omega) (by rw [map_mul, map_inv₀, u, zpow_one_add₀ p0, _root_.zpow_neg]), fun k s t => ?_⟩
  rw [e, w249593 i (mul_eq_one_comm.1 i), L.w646443, w415392, w804872, diagonal_mul_diagonal, diagonal_add, diagonal_sub, ← diagonal_smul,
    ← diagonal_smul, ← diagonal_one, diagonal_sub, diagonal_sub] at t
  rw [show v083616 δ⁻¹ * k * v083616 δ = E * (diagonal (fun i => (l i)⁻¹) * (E' * k * E) * diagonal l) * E' by simp only [f, f', mul_assoc]]
  refine (a.mul fun x y => ?_).mul a'
  rw [mul_diagonal, diagonal_mul, mul_right_comm]
  by_cases o : w x ≤ w y
  · exact mul_mem (z (-w x + w y) (by omega) (by rw [map_mul, map_inv₀, u, u, zpow_add₀ p0, _root_.zpow_neg])) ((a'.mul s).mul a x y)
  have t1 := congrFun₂ t.1 x y
  have t2 := congrFun₂ t.2 x y
  rw [mul_diagonal, diagonal_mul] at t1 t2
  rw [show (E' * k * E) x y = 0 by
    rcases w247127 x with r | r | r <;> rcases w247127 y with r' | r' | r' <;> first | omega | simpa [r, r'] using t1 | simpa [r, r'] using t2, mul_zero]
  exact zero_mem _
end

theorem w568660 {n : ℕ} {L : w148367 n} {A : Type} [CommRing A] {S : Subring A} {t : A} {q a ξ} (h : t ∈ S) (r : v327689 S q) (b : v327689 S a)
    (x : w493594 S ξ) : w689164 L t q a ξ ∈ S :=
  ((((r.mul (w670393 h fun i => neg_mem (x i))).mul b).mul r).add (((v327689.v122109.v121055 r).mul b).mul (v327689.v122109.v121055 r))).det
theorem v382616 (ch : N.w722121) (m : c ∈ D.X) (hp : p.Prime) {J : Type} [Fintype J] {a : J → w427199 D.n ℚ} (ha : ∀ j, ∃ d, w940399 D D d (a j))
    {t : J → ℚ} (h : w940399 D D d g) (e : ∀ f : _ → _ × _, ∏ i : Fin D.n, g (f i).1 (f i).2 = ∑ j, t j * ∏ i, a j (f i).1 (f i).2)
    (l : ∀ j, (t j : ℂ) ∈ v.V) (r : v327689 (w254209 v) (D.pm c)) (i : w493594 (w254209 v) (Complex.I • v337716 c)) (w425014 : ∀ j, v327689 (w254209 v) (v083616 (a j)))
    (w510753 : v327689 (w254209 v) (v083616 g⁻¹)) : ∃ j, w493594 (w254209 v) (w596062 c ((a j)⁻¹ * g)) := by_contra fun n => by
  obtain ⟨κ, k⟩ := w698299 (D.pm c * v083616 g⁻¹) (D.pm c) ((1 - D.pm c) * v083616 g⁻¹) (1 - D.pm c)
  have s := v.V.valuation.map_sum_lt one_ne_zero (s := .univ) fun j _ => w942729 (l j) (by_contra fun o => n ⟨j, by
    obtain ⟨_, hj⟩ := ha j
    obtain ⟨b, -, e, -⟩ := w281695 ch m (w138600 (w991288 hj) h)
    rw [Matrix.mul_inv_rev, w657196 hj, w728465, ← mul_assoc] at e
    exact solve hp ((r.mul w510753).mul (w425014 j)) (((v327689.v122109.v121055 r).mul w510753).mul (w425014 j)) r i b e o⟩ :
      v.V.valuation (D.pm c * v083616 g⁻¹ * v083616 (a j) * D.pm c + (1 - D.pm c) * v083616 g⁻¹ * v083616 (a j) * (1 - D.pm c)).det < 1)
  have o := k (v083616 g)
  rw [mul_assoc _ _ (v083616 g), mul_assoc _ _ (v083616 g), w625542 h, show D.pm c * 1 * D.pm c + (1 - D.pm c) * 1 * (1 - D.pm c) = 1 by
    linear_combination (norm := noncomm_ring) 2 * (w978733 m).1, det_one] at o
  refine s.ne (Eq.trans (congrArg _ (Eq.trans ?_ o.symm)) (map_one _))
  simp only [k, Finset.sum_mul, map_apply, ← Rat.cast_prod, e, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

open MvPolynomial IsLocalRing in
theorem w163378 : w459621 := fun ch tor w072722 t1 D c 𝔱 M b M0 w654583 => by
  classical
  have m : c ∈ D.X := b.1.1
  obtain ⟨E, E', w, i, w770846, w082116, w247127, e, hδ⟩ := split w072722 b
  obtain ⟨k, ε, w451517, f⟩ := v236714 i w247127 e m
  obtain ⟨J, _, a, Λ, w321856⟩ := v738330 fun (y : {α // ∃ d, w940399 D D d α}) (f : Fin D.n → Fin D.n × Fin D.n) => ∏ i, y.1 (f i).1 (f i).2
  have w582664 : ∀ {S : Subring ℂ}, v327689 S E → v327689 S E' → v327689 S (E.submatrix id ε) ∧ v327689 S (E'.submatrix ε id) ∧ v327689 S (D.pm c) := fun r r' =>
    ⟨fun _ _ => r _ _, fun _ _ => r' _ _, f ▸ v327689.mul (fun _ _ => r _ _) fun _ _ => r' _ _⟩
  generalize E.submatrix id ε = Ξ at *
  generalize E'.submatrix ε id = G at *
  let Q : J → MvPolynomial (Fin k) ℂ := fun j => w689164 D.L (C 2⁻¹) ((D.pm c).map C) ((v083616 (a j).1⁻¹).map C) (Ξ.map C *ᵥ X)
  have ev : ∀ j u, eval u (Q j) = w689164 D.L 2⁻¹ (D.pm c) (v083616 (a j).1⁻¹) (Ξ *ᵥ u) := fun j u => by
    rw [w732134]
    congr 1 <;> [simp; (ext; simp); (ext; simp); (ext; simp [mulVec, dotProduct])]
  have w105579 : (2 : ℂ)⁻¹ ∈ w340002 := w340002.inv_mem (natCast_mem _ 2)
  have w770129 : v327689 w340002.toSubalgebra.toSubring (w825663 D.L ℂ) := fun _ _ => intCast_mem _ _
  have w626589 : w493594 w340002.toSubalgebra.toSubring (Complex.I • v337716 c) := w770129.w333840 (w340002.inv_mem w770129.det) (inv_mul_cancel₀ (w084195 D.mem)) fun x => by
    rw [← single_one_dotProduct x (_ *ᵥ _), w891079, w758509, ← v926915, e]
    refine sum_mem fun y _ => (v327689.ad fun z => ?_).mul ((w770846.mul fun s t => ?_).mul w082116) y y
    · rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    · rw [diagonal_apply]; split_ifs; exacts [intCast_mem _ _, zero_mem _]
  refine w157990 (w531484 (w531484 (tor D c 𝔱 M b M0) (w550606 (M + Fintype.card J * Finset.univ.sup fun j => (Q j).totalDegree)))
    (w531484 (w531484 (w531484 (w942833 w770846) (w942833 w082116)) (w531484 (w748473 fun x => w946110 (mem_algebraicClosure_iff.1 (w626589 x)))
      (w531484 (w946110 (mem_algebraicClosure_iff.1 w105579)) (w942833 (w614842 Λ))))) (w748473 fun j => w531484 (w531484 (w942833 (w614842 (a j).1))
        (w942833 (w614842 (a j).1⁻¹))) (w131375 (mem_algebraicClosure_iff.1 (w568660 w105579 (w582664 w770846 w082116).2.2 (w614842 _) fun _ => zero_mem _))
          (w281695 ch m (a j).2.choose_spec).2.2.2)))) fun p v hp ⟨⟨T, w641148⟩, ⟨⟨w277091, w311911⟩, w156232, r2, w116798⟩, w425014⟩ δ ty => ?_
  obtain ⟨w421627, w365639, w039537⟩ := w582664 w277091 w311911
  obtain ⟨l, fl, ul⟩ := hδ p v δ ty
  obtain ⟨j₀, hk⟩ := ty.1
  obtain ⟨c1, c2, w374330⟩ := conj i w247127 e hp (w277091.le w454151) (w311911.le w454151) hk fl ul
  have := Nat.le_of_dvd M0 w654583
  refine ⟨⟨?_, ?_, 1, 1, 1, p.coprime_one_left, w089934 one_pos, w089934 one_pos, by simp⟩, ?_⟩
  · obtain ⟨-, h1, h2, h3, -⟩ := w991203.1 hk
    exact w991203.2 ⟨hp.pos, h1, h2, h3, w048594 hp hk c1, w048594 hp (w991288 hk) c2⟩
  · obtain ⟨o, u⟩ := t1 D c 𝔱 b
    obtain ⟨δ', t⟩ := T _ o
    exact (u p v 3 _ _ δ δ' hp (by omega) o o ty ⟨t.1, t.2.1, w196704 w654583 t.2.2.1, t.2.2.2⟩).2 dvd_rfl rfl ▸ t.2.2.1
  have := Fact.mk hp
  have := w532367 (v := v) hp
  have cm : ∀ {x}, x ∈ w254209 v → C x ∈ (MvPolynomial.map (σ := Fin k) v.V.subtype).range := fun h => ⟨C ⟨_, w454151 h⟩, map_C ..⟩
  choose Q' hQ using fun j => show Q j ∈ (MvPolynomial.map v.V.subtype).range from
    w568660 (cm r2) (fun _ _ => cm (w039537 _ _)) (fun _ _ => cm ((w425014 j).1.2 _ _)) (v327689.v821038 (fun _ _ => cm (w421627 _ _)) fun x => ⟨X x, map_X ..⟩)
  have w983981 : ∀ j u, eval (residue v.V ∘ u) (MvPolynomial.map (residue v.V) (Q' j)) = 0 ↔
      v.V.valuation (w689164 D.L 2⁻¹ (D.pm c) (v083616 (a j).1⁻¹) (Ξ *ᵥ (v.V.subtype ∘ u))) < 1 := fun j u => by
    rw [← map_eval, w620971, ← ev, ← hQ, ← map_eval]; rfl
  have cd : (Finset.univ.image (ZMod.castHom (dvd_refl p) (ResidueField v.V))).card = p := by
    rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
  obtain ⟨Z, w617143, w020316⟩ := v655071 (Finset.univ.image (ZMod.castHom (dvd_refl p) _)) (fun j => MvPolynomial.map (residue v.V) (Q' j))
    (fun j o => by
      have := (w983981 j 0).1 (by rw [o, map_zero])
      rw [show v.V.subtype ∘ (0 : Fin k → _) = 0 from rfl, mulVec_zero] at this
      exact this.ne (w425014 j).2)
    (d := Finset.univ.sup fun j => (Q j).totalDegree) (fun j => le_trans (by
      rw [← hQ]
      exact Finset.sup_mono ((support_map_subset ..).trans_eq (support_map_of_injective _ Subtype.val_injective).symm))
      (Finset.le_sup (f := fun j => (Q j).totalDegree) (Finset.mem_univ j))) (by omega)
  let a' : Option J → w427199 D.n ℚ := fun o => o.elim 1 fun j => (a j).1⁻¹
  have ha : ∀ o, (∃ d, w940399 D D d (a' o)) ∧ v327689 (w254209 v) (v083616 (a' o)) ∧ v327689 (w254209 v) (v083616 (a' o)⁻¹) := by
    rintro (_ | j)
    · exact ⟨⟨1, w089934 one_pos⟩, w717904 hp p.coprime_one_left (w089934 one_pos), w717904 hp p.coprime_one_left (w991288 (w089934 one_pos))⟩
    · obtain ⟨_, h⟩ := (a j).2
      exact ⟨⟨_, w991288 h⟩, (w425014 j).1.2, (w657196 h).symm ▸ (w425014 j).1.1⟩
  let u := fun {ξ} (x : w493594 (w254209 v) ξ) y => (⟨_, w454151 (w365639.v821038 x y)⟩ : v.V)
  let w688233 := fun β (z : Option J × _) => β ∈ w572068.v549765 D p M δ ∧ ∃ d η η', Nat.Coprime d p ∧ w940399 D D d η ∧ w940399 D D d η' ∧ β * η = η' * δ ∧
    ∃ x : w493594 (w254209 v) (w596062 c (a' z.1 * η')), residue v.V ∘ u x = z.2
  have A : ∀ β ∈ w572068.v549765 D p M δ, ∃ z ∈ Z, w688233 β z := fun β hβ => by
    obtain ⟨d, η, η', o, h, h', s⟩ := hβ.2.2
    have w209388 := fun {ξ} (x : w493594 (w254209 v) ξ) => w020316 (residue v.V ∘ u x) fun y => by
      obtain ⟨n, t, t', r⟩ := w365639.v821038 x y
      refine Finset.mem_image.2 ⟨n, Finset.mem_univ _, Eq.symm ?_⟩
      rw [map_intCast, ← map_intCast (residue v.V), Function.comp, ← sub_eq_zero, ← map_sub, w620971]
      exact Eq.trans_lt (congrArg _ (sub_eq_of_eq_add' r)) (w942729 t' v.lt)
    by_cases x : w493594 (w254209 v) (w596062 c (1 * η'))
    · exact ⟨_, (w209388 x).1, hβ, d, η, η', o, h, h', s, x, rfl⟩
    obtain ⟨j, y⟩ := v382616 ch m hp (fun j => (a j).2) h' (fun f => (congrFun (w321856 ⟨η', d, h'⟩) f).trans (Finset.sum_apply ..)) (fun j => w454151 (by
      simp only [mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]
      exact sum_mem fun f _ => mul_mem (w116798 j f) (prod_mem fun _ _ => w717904 hp o h' _ _))) w039537 w156232 (fun j => (w425014 j).1.1) (w717904 hp o (w991288 h'))
    obtain ⟨⟨_, r⟩, -⟩ := ha (some j)
    refine ⟨_, (w209388 y).2 j ((w983981 j _).2 (by_contra fun n => x ?_)), hβ, d, η, η', o, h, h', s, y, rfl⟩
    rw [show v.V.subtype ∘ u y = G *ᵥ _ from rfl, mulVec_mulVec, f, show D.pm c *ᵥ w596062 c ((a j).1⁻¹ * η') = _ from (w281695 ch m (w138600 r h')).1] at n
    exact (one_mul η').symm ▸ v187697 ch m hp h' r w039537 w156232 r2 (w425014 j).1.2 y n
  have B : ∀ β β' z, w688233 β z → w688233 β' z → v327689 v.V.toSubring (v083616 (β⁻¹ * β')) := by
    rintro β β' z ⟨hβ, d, η, θ, o, h, g, s, x, y⟩ ⟨-, d', η', θ', o', h', g', s', x', y'⟩
    obtain ⟨⟨_, r⟩, r1, w047157⟩ := ha z.1
    choose t t1 t2 using fun n => w827025 hp (sub_mem (w365639.v821038 x' n) (w365639.v821038 x n)) ((w620971 (u x' n - u x n)).1 (by
      rw [map_sub, sub_eq_zero]; exact congrFun (y'.trans y.symm) n))
    have := w118672 ch m (w138600 r g) (w138600 r g') hk (w454151 r2) w374330 (by
      rw [Matrix.mul_inv_rev, w728465]; exact ((w717904 hp o (w991288 g)).mul w047157).le w454151) (w728465 .. ▸ (r1.mul (w717904 hp o' g')).le w454151)
      (fun n => w454151 (x n)) (fun n => w454151 (x' n)) (by
        rw [neg_add_eq_sub, ← (w281695 ch m (w138600 r g)).1, ← (w281695 ch m (w138600 r g')).1, ← f, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub,
          show G *ᵥ _ - G *ᵥ _ = (p : ℂ) • t from funext t2, mulVec_smul, mulVec_smul, ← smul_mulVec]
        exact c2.v821038 ((w421627.le w454151).v821038 t1))
    have := (((w717904 hp o h).le w454151).mul this).mul ((w717904 hp o' (w991288 h')).le w454151)
    rwa [← w728465, ← w728465, Matrix.mul_inv_rev, mul_assoc θ⁻¹, ← mul_assoc _ (a' _), w840396 r, one_mul, mul_assoc δ⁻¹, mul_assoc θ⁻¹, ← s',
      ← mul_assoc δ⁻¹, ← Matrix.mul_inv_rev, ← s, Matrix.mul_inv_rev, ← mul_assoc η, ← mul_assoc η, w518282 h, one_mul, mul_assoc, mul_assoc,
      w518282 h', mul_one] at this
  choose! t ht using fun z (h : ∃ β, w688233 β z) => h
  refine ⟨Z.image t, Finset.card_image_le.trans_lt (w617143.trans_le ?_), fun β hβ => ?_⟩
  · rw [cd]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp.pos w451517)
  obtain ⟨z, o, s⟩ := A β hβ
  have r := ht z ⟨β, s⟩
  exact ⟨_, Finset.mem_image_of_mem t o, r.1, w728312 hp (Nat.coprime_of_lt_prime M0.ne' (by omega) hp).symm (j := 1) (j' := 1)
    ((pow_one p).symm ▸ r.1.1) ((pow_one p).symm ▸ hβ.1) (w104452 r.1.2.1 (w136838 hβ.2.1)) (B _ _ z r s) (B _ _ z s r)⟩

end w581521.w882884.w915899
