import P.M45589
import P.M94213
set_option autoImplicit false
noncomputable section
namespace w228282.w580425
open Matrix Complex w810138 NumberField
open w228282.w642562 (w870640 w958879 w851393 w022064 w886607 w775760 w903345 w908730 w997940 w794536 v019152 w941953 ht w654877 w337852 w521768 w703009 w860403 w930260 w704813 v261831 w892880 w693447)
open w228282.w205746 (w816339 w236842 Ext v998734 w524528 w502376 w362267 w707241)
open w228282.w642562.G (w292559 w756336 w983115 w713244 w230034 w593714 w249103 w922871 w960584 w396367 v385319 pp w642604)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {R : Type} [CommRing R]
def w683803 (c : R) (v : w228282.w772616 g r R) (S : w599178 r R) : v460876 (g + r) R := reindex (w694113 g r) (w694113 g r)
  (fromBlocks 0 (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) R)) 0) (fromBlocks (-c • 1) S 0 (c • 1)))
def w894888 (p q : w228282.w772616 g r R) : w599178 r R := qᵀ * J (Fin g) R * p - pᵀ * J (Fin g) R * q
def w835325 (A : v460876 (g + r) R) : w228282.w772616 g r R := A.submatrix (w694113 g r ∘ .inl) (w694113 g r ∘ .inr ∘ .inr)
def w785456 (A : v460876 (g + r) R) : w599178 r R := A.submatrix (w694113 g r ∘ .inr ∘ .inl) (w694113 g r ∘ .inr ∘ .inr)
def v644959 (P : Matrix (w613553 g × Fin r) (w613553 g × Fin r) R) : w228282.w772616 g r R →ₗ[R] w228282.w772616 g r R where
  toFun w := of fun i j => (P *ᵥ w427383 w) (i, j)
  map_add' a b := Matrix.ext fun i j => congrFun (mulVec_add P (w427383 a) (w427383 b)) (i, j)
  map_smul' c a := Matrix.ext fun i j => congrFun (mulVec_smul P c (w427383 a)) (i, j)
theorem w408068 (P Q : Matrix (w613553 g × Fin r) (w613553 g × Fin r) R) (w : w228282.w772616 g r R) : v644959 (P * Q) w = v644959 P (v644959 Q w) :=
  Matrix.ext fun i j => congrFun (mulVec_mulVec (w427383 w) P Q).symm (i, j)
theorem w084188 (c : R) (P : Matrix (w613553 g × Fin r) (w613553 g × Fin r) R) (w : w228282.w772616 g r R) : v644959 (c • P) w = c • v644959 P w :=
  Matrix.ext fun i j => congrFun (smul_mulVec c P (w427383 w)) (i, j)
theorem w663470 (u : v460876 g R) (w : w228282.w772616 g r R) : v644959 (w236842 (Fin r) u) w = u * w := by
  ext i j
  simp [-Fintype.sum_sum_type, v644959, w236842, mulVec, dotProduct, w427383, blockDiagonal_apply, Fintype.sum_prod_type, mul_apply]
variable {S : Type} [CommRing S] (f : R →+* S)
theorem w629108 (P : Matrix (w613553 g × Fin r) (w613553 g × Fin r) R) (w : w228282.w772616 g r R) : (v644959 P w).map f = v644959 (P.map f) (w.map f) :=
  Matrix.ext fun i j => RingHom.map_mulVec f P (w427383 w) (i, j)
theorem w579477 (p q : w228282.w772616 g r R) : (w894888 p q).map f = w894888 (p.map f) (q.map f) := by
  rw [w894888, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_J]; rfl
theorem w099437 (χ X : w599178 r R) : f (χ * X).trace = (χ.map f * X.map f).trace := by
  simp [trace, mul_apply]
theorem w751629 {m n : Type} (c : R) (X : Matrix m n R) : (c • X).map f = f c • X.map f := by ext; simp
theorem w591110 (c : R) (v : w228282.w772616 g r R) (X : w599178 r R) : (w683803 c v X).map f = w683803 (f c) (v.map f) (X.map f) := by
  ext x y
  obtain ⟨x, rfl⟩ := (w694113 g r).surjective x
  obtain ⟨y, rfl⟩ := (w694113 g r).surjective y
  simp only [w683803, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with x | x | x <;> rcases y with (y | y) | y | y <;> simp [one_apply, apply_ite f, J, mul_apply]
theorem w850252 {u : v460876 g R} {k : R} (h : uᵀ * J (Fin g) R * u = k • J (Fin g) R) (p q : w228282.w772616 g r R) :
    w894888 (u * p) (u * q) = k • w894888 p q := by
  have : ∀ p q : w228282.w772616 g r R, (u * q)ᵀ * J (Fin g) R * (u * p) = k • (qᵀ * J (Fin g) R * p) := fun p q => by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← h]; simp only [transpose_mul, Matrix.mul_assoc]
  rw [w894888, this, this, w894888, smul_sub]

theorem v694194 {u u' : v460876 (g + r) R} {k : R} (i : u' * u = 1)
    (row : ∀ j, u (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1)
    (m : uᵀ * J (Fin (g + r)) R * u = k • J (Fin (g + r)) R) : (w769232 u)ᵀ * J (Fin g) R * w769232 u = k • J (Fin g) R ∧
      (∃ u₁, w769232 u * u₁ = 1) ∧ ∀ A c v X, u' * w683803 c v X = A * u' →
        v - c • w835325 u = w769232 u * w835325 A ∧ X + w894888 v (w835325 u) - c • (w785456 u + (w785456 u)ᵀ) = k • w785456 A := by
  have i' := mul_eq_one_comm.1 i
  obtain ⟨n, w371077⟩ : ∃ n, u.submatrix (w694113 g r) (w694113 g r ∘ .inl) = fromRows (w769232 u) (fromRows n 0) :=
    ⟨u.submatrix (w694113 g r ∘ .inr ∘ .inl) (w694113 g r ∘ .inl), by
      ext ((x | x) | x | x) (y | y) <;> try rfl
      all_goals exact (congrFun (row x) _).trans (Pi.single_eq_of_ne (by simp [w694113, w134549]) _)⟩
  have u0 : u.submatrix (w694113 g r) (w694113 g r ∘ .inr ∘ .inr) = fromRows (w835325 u) (fromRows (w785456 u) 1) := by
    ext (x | x | x) y <;> try rfl
    exact (congrFun (row x) _).trans (by simp [w694113, Pi.single_apply, one_apply, eq_comm])
  have j : (J (Fin (g + r)) R).submatrix (w694113 g r) (w694113 g r) = fromBlocks (J (Fin g) R) 0 0 (fromBlocks 0 (-1) 1 0) := by
    ext ((x | x) | x | x) ((y | y) | y | y) <;> simp [w694113, J, one_apply, w134549, fun a b => (w134549 (g₀ := g) (g₁ := r) a b).symm]
  have w582664 : ∀ {p q : Type} (a : p → w613553 g ⊕ Fin r ⊕ Fin r) (b : q → w613553 g ⊕ Fin r ⊕ Fin r) (A' A : v460876 (g + r) R),
      A' * u = u * A → (u.submatrix (w694113 g r) (w694113 g r ∘ a))ᵀ * ((J (Fin (g + r)) R).submatrix (w694113 g r) (w694113 g r) *
        (A'.submatrix (w694113 g r) (w694113 g r) * u.submatrix (w694113 g r) (w694113 g r ∘ b))) =
      k • ((J (Fin (g + r)) R).submatrix (w694113 g r) (w694113 g r) * A.submatrix (w694113 g r) (w694113 g r ∘ b)).submatrix a id :=
    fun a b A' A e => by
      rw [submatrix_mul_equiv A' u _ (w694113 g r), submatrix_mul_equiv (J _ R) _ _ (w694113 g r),
        submatrix_mul_equiv (J _ R) A _ (w694113 g r), transpose_submatrix, submatrix_mul_equiv uᵀ _ _ (w694113 g r), e,
        ← mul_assoc, ← mul_assoc, m, smul_mul_assoc]
      rfl
  rw [j] at w582664
  have c0 : ∀ A : v460876 (g + r) R, ∃ x, A.submatrix (w694113 g r) (w694113 g r ∘ .inr ∘ .inr) = fromRows (w835325 A) (fromRows (w785456 A) x) :=
    fun A => ⟨A.submatrix (w694113 g r ∘ .inr ∘ .inr) (w694113 g r ∘ .inr ∘ .inr), by ext (x | x | x) y <;> rfl⟩
  have s1 : ∀ {q : Type} (a : Matrix (w613553 g) q R) (b : Matrix (Fin r ⊕ Fin r) q R), (fromRows a b).submatrix .inl id = a :=
    fun _ _ => rfl
  have s2 : ∀ {q : Type} (a : Matrix (w613553 g) q R) (b c : Matrix (Fin r) q R),
    (fromRows a (fromRows b c)).submatrix (.inr ∘ .inr) id = c := fun _ _ _ => rfl
  have h1 := w582664 .inl .inl 1 1 (by simp)
  have h2 := w582664 .inl (.inr ∘ .inr) 1 1 (by simp)
  rw [w371077, submatrix_one_equiv, show (1 : v460876 (g + r) R).submatrix (w694113 g r) (w694113 g r ∘ .inl) = fromRows 1 0 by
    ext (x | x) y <;> simp [one_apply]] at h1
  rw [w371077, u0, submatrix_one_equiv, show (1 : v460876 (g + r) R).submatrix (w694113 g r) (w694113 g r ∘ .inr ∘ .inr) =
    fromRows 0 (fromRows 0 1) by ext (x | x | x) y <;> simp [one_apply]] at h2
  simp only [fromBlocks_mul_fromRows, s1, transpose_fromRows, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, transpose_zero, smul_zero, Matrix.mul_neg,
    ← Matrix.mul_assoc] at h1 h2
  obtain ⟨k', hk⟩ : ∃ k' : R, w769232 u * (k' • (-J (Fin g) R * ((w769232 u)ᵀ * J (Fin g) R))) = 1 := by
    rcases isEmpty_or_nonempty (w613553 g) with _ | ⟨⟨x⟩⟩
    · exact ⟨0, Subsingleton.elim _ _⟩
    have a : k • (J (Fin (g + r)) R * (u' * (-J (Fin (g + r)) R * u'ᵀ))) = 1 := by
      rw [← smul_mul_assoc, ← m, mul_assoc, ← mul_assoc u, i', one_mul, mul_assoc, ← mul_assoc (J _ R), mul_neg, J_squared,
        neg_neg, one_mul, ← transpose_mul, i, transpose_one]
    have b := congrFun (congrFun a (w694113 g r (.inl x))) (w694113 g r (.inl x))
    rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_comm] at b
    exact ⟨_, mul_eq_one_comm.1 (by
      rw [smul_mul_assoc, mul_assoc, h1, mul_smul_comm, smul_smul, b, one_smul, neg_mul, J_squared, neg_neg])⟩
  refine ⟨h1, ⟨_, hk⟩, fun A c v X e => ?_⟩
  have e' : w683803 c v X * u = u * A := by
    rw [← one_mul (w683803 c v X), ← i', mul_assoc u, e, mul_assoc, mul_assoc, i, mul_one]
  have h3 := w582664 .inl (.inr ∘ .inr) _ _ e'
  have h4 := w582664 (.inr ∘ .inr) (.inr ∘ .inr) _ _ e'
  obtain ⟨x, hx⟩ := c0 A
  rw [u0, hx, w683803, reindex_apply, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] at h3 h4
  rw [w371077] at h3
  have fa : ∀ a b c d : w599178 r R, fromRows a b + fromRows c d = fromRows (a + c) (b + d) := fun _ _ _ _ => by
    ext (x | x) y <;> rfl
  simp only [fromBlocks_mul_fromRows, s1, s2, transpose_fromRows, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, transpose_zero, Matrix.mul_neg, Matrix.neg_mul, fromRows_mul, fa,
    transpose_one, Matrix.mul_smul, Matrix.smul_mul, neg_smul, ← Matrix.mul_assoc] at h3 h4
  refine ⟨sub_eq_zero.1 ?_, by clear * - h4; rw [← h4, w894888, smul_add]; module⟩
  clear * - h1 h2 h3 hk
  have z : (w769232 u)ᵀ * J (Fin g) R * (v - c • w835325 u - w769232 u * w835325 A) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, h1, Matrix.smul_mul, ← h3,
      eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h2)]
    module
  rw [← Matrix.one_mul (_ - _), ← hk, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_assoc, z]
  simp
end

theorem w356271 {x : ℚ} (h : ∀ N : ℕ, 0 < N → ∃ z : ℤ, x = N * z) : x = 0 := by
  obtain ⟨a, rfl⟩ := h 1 one_pos
  obtain ⟨z, e⟩ := h (a.natAbs + 1) (Nat.succ_pos _)
  have : a = ((a.natAbs + 1 : ℕ) : ℤ) * z := by
    rw [Nat.cast_one, one_mul] at e
    exact Int.cast_injective (α := ℚ) (by rw [Int.cast_mul, Int.cast_natCast, ← e])
  simp [Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨z, this⟩ (by omega)]
theorem w423749 {D : ℕ} {P : Matrix (w613553 g × Fin r) (w613553 g × Fin r) ℤ} {w : w228282.w772616 g r ℚ} :
    w409063 D P w ↔ v644959 (P.map (Int.castRingHom ℚ)) w = (D : ℚ) • w :=
  ⟨fun h => Matrix.ext fun i j => congrFun h (i, j), fun h => funext fun p => congrFun (congrFun h p.1) p.2⟩
theorem w455135 {D : ℕ} {P : Matrix (w613553 g × Fin r) (w613553 g × Fin r) ℤ} (h : P * P = (D : ℤ) • P) (w : w228282.w772616 g r ℚ) :
    w409063 D P (v644959 (P.map (Int.castRingHom ℚ)) w) := w423749.2 (by
  rw [← w408068, ← Matrix.map_mul, h, w751629, w084188, map_natCast])
theorem lift {m n : Type} (N : ℕ) (x : Matrix m n (ZMod N)) : ∃ y : Matrix m n ℤ, y.map (Int.castRingHom (ZMod N)) = x := by
  choose y h using fun i j => ZMod.intCast_surjective (x i j)
  exact ⟨of y, Matrix.ext h⟩
theorem w547785 (E : Ext) (T : w300491 (g + r)) : w240665 ⊥ T ≤ w228282.v804134 T := sup_le le_rfl fun A h => by
  obtain ⟨S, y, rfl⟩ := (w933283 E).1 h
  rw [(Submodule.mem_bot ℚ).1 y, w315849 E.w222759.1]
  exact zero_mem _

theorem w095186 (E : Ext) {σ : ℂ ≃+* ℂ} {T T' : w300491 (g + r)} {u} (mm : w219914 σ T T' u) {𝔨 B L} (t : w279396 𝔨 B L)
    (ad : w228282.w668408 (mk true 𝔨 B L) T) {D : ℕ} {P P' : Matrix (w613553 g × Fin r) (w613553 g × Fin r) ℤ} (pp : P * P = (D : ℤ) • P)
    (hB : ∀ w, w ∈ B ↔ w409063 D P w) (hP : ∀ N : ℕ, 0 < N → w527224.w385141 N (w236842 (Fin r) (w769232 (u N)) * P - P' * w236842 (Fin r) (w769232 (u N))))
    (N : ℕ) (w314287 : 0 < N) : (∀ χ : w599178 r ℤ, (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → ∀ x y,
      (N : ℤ) ∣ (χ * w894888 (v644959 P' x) (v644959 P' y)).trace) ∧ ∃ b n, ∀ c v X, v886128 (w683803 c v X) ∈ w240665 ⊥ T' →
      w527224.w385141 N ((D : ℤ) • (v - c • b) - v644959 P' (v - c • b)) ∧ ∀ χ : w599178 r ℤ,
        (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → (N : ℤ) ∣ (χ * (X + w894888 v b - c • n)).trace := by
  obtain ⟨u', w260374, w542239⟩ := ((E.w670872.2.1 g r).1 σ T T' u mm).1
  obtain ⟨k, -, hk⟩ := mm.mul N w314287
  let φ := Int.castRingHom (ZMod N)
  have w269440 : ∀ z : ℤ, (N : ℤ) ∣ z ↔ φ z = 0 := fun z => (ZMod.intCast_zmod_eq_zero_iff_dvd z N).symm
  obtain ⟨h1, ⟨u₁, h2⟩, h3⟩ := v694194 (u := (u N).map φ) (u' := (u' N).map φ) (k := φ k)
    (by
      have : (_ : v460876 _ ℤ).map φ = (_ : v460876 _ ℤ).map φ := w047994.w343131.1 (w542239 N w314287)
      rwa [Matrix.map_mul, Matrix.map_one _ (map_zero φ) (map_one φ)] at this)
    (fun j => funext fun x => by simp [mm.row, Pi.single_apply]) (by
      have : (_ : v460876 _ ℤ).map φ = (_ : v460876 _ ℤ).map φ := w047994.w343131.1 hk
      rwa [Matrix.map_mul, Matrix.map_mul, w751629, map_J] at this)
  have cm : ∀ w, v644959 (P'.map φ) (w769232 ((u N).map φ) * w) = w769232 ((u N).map φ) * v644959 (P.map φ) w := fun w => by
    have : (w236842 (Fin r) (w769232 (u N)) * P).map φ = (P' * w236842 (Fin r) (w769232 (u N))).map φ := Matrix.ext fun i j =>
      sub_eq_zero.1 ((map_sub φ _ _).symm.trans ((w269440 _).1 (hP N w314287 i j)))
    rw [Matrix.map_mul, Matrix.map_mul, w236842, blockDiagonal_map _ _ (map_zero φ)] at this
    rw [← w663470, ← w663470, ← w408068, ← w408068]
    exact congrArg (v644959 · w) this.symm
  have w476996 : ∀ χ X : w599178 r ℤ, (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → X.map (Int.castRingHom ℚ) ∈ L →
      (χ.map φ * (φ k • X.map φ)).trace = 0 := fun χ X h x => by
    rw [Matrix.mul_smul, trace_smul, ← w099437, show (χ * X).trace = 0 from
      (Int.cast_eq_zero (α := ℚ) (n := (χ * X).trace)).1 ((w099437 (Int.castRingHom ℚ) χ X).trans (h _ x)),
      map_zero, smul_zero]
  refine ⟨fun χ h x y => (w269440 _).2 ?_, w835325 (u N), w785456 (u N) + (w785456 (u N))ᵀ, fun c v X h => ?_⟩
  · obtain ⟨x', ex⟩ := lift N (u₁ * x.map φ)
    obtain ⟨y', w445233⟩ := lift N (u₁ * y.map φ)
    rw [w099437, w579477, w629108, w629108, ← Matrix.one_mul (x.map φ), ← Matrix.one_mul (y.map φ), ← h2, Matrix.mul_assoc,
      Matrix.mul_assoc, ← ex, ← w445233, cm, cm, w850252 h1, ← w629108, ← w629108, ← w579477]
    refine w476996 χ _ h ?_
    rw [w579477, w629108, w629108]
    exact t.2.2.2 _ ((hB _).2 (w455135 pp _)) _ ((hB _).2 (w455135 pp _))
  obtain ⟨A, ⟨hA, -⟩, e⟩ := (E.w670872.2.2 g r _ _ _ _ ⊥ w260374 fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero).2 N w314287
    (w683803 c v X) ⟨h, by
      rw [show v886128 (w683803 c v X) = v602622 _ 0 _ _ from w591110 (Int.castRingHom ℚ) c v X,
        ((E.w222759.1 g r).1 ℚ _ 0 0 0 0 _ 0 _ 0).2.2.1]
      exact zero_mem _⟩
  obtain ⟨c', -, a, -, w, hw, S, hS, eA⟩ := (mk_iff E t).1
    (((E.w222759.2.2.2.2.1 g r).2.2 T mm.src).2.1 _ ad.2.2 (w547785 E T hA))
  have e1 : (w835325 A).map (Int.castRingHom ℚ) = w := (congrArg w835325 eA).trans (Matrix.ext fun _ _ => w001122 ..)
  have e2 : (w785456 A).map (Int.castRingHom ℚ) = S := (congrArg w785456 eA).trans (Matrix.ext fun _ _ => w001122 ..)
  have w694113 : v644959 P (w835325 A) = (D : ℤ) • w835325 A := Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective (by
    beta_reduce
    rw [w629108, w751629, e1, map_natCast]; exact w423749.1 ((hB w).1 hw))
  obtain ⟨r1, r2⟩ := h3 (A.map φ) (φ c) (v.map φ) (X.map φ) (by
    have : (_ : v460876 _ ℤ).map φ = (_ : v460876 _ ℤ).map φ := w047994.w343131.1 e
    rwa [Matrix.map_mul, Matrix.map_mul, w591110] at this)
  have w080042 : (v - c • w835325 (u N)).map φ = w769232 ((u N).map φ) * (w835325 A).map φ := by
    rw [Matrix.map_sub _ (map_sub φ), w751629]; exact r1
  refine ⟨fun i j => (w269440 _).2 (congrFun (congrFun (show Matrix.map _ φ = 0 from ?_) i) j), fun χ h => (w269440 _).2 ?_⟩
  · rw [Matrix.map_sub _ (map_sub φ), w751629, w629108, w080042, cm, ← w629108, w694113, w751629, Matrix.mul_smul, sub_self]
  · rw [w099437, Matrix.map_sub _ (map_sub φ), Matrix.map_add _ (map_add φ), w751629, w579477,
      Matrix.map_add _ (map_add φ)]
    exact (congrArg (fun x => (χ.map φ * x).trace) r2).trans (w476996 χ _ h (e2 ▸ hS))
end w228282.w580425
