import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

namespace w494228

open w439130.V.w052580

section w725573

variable {F : Type} [Field F]

theorem w842010 {q : ℕ} (M N : Matrix (Fin (q + 1)) (Fin (q + 1)) F) (s : F)
    (t : Fin q → F) (h0 : ∀ r, N r 0 = s * M r 0 + ∑ k : Fin q, t k * M r k.succ)
    (hs : ∀ r (k : Fin q), N r k.succ = M r k.succ) : N.det = s * M.det := by
  let B : Matrix (Fin (q + 1)) (Fin (q + 1)) F := Matrix.of fun j l =>
    Fin.cases ((Fin.cons s t : Fin (q + 1) → F) j) (fun k : Fin q => if j = k.succ then 1 else 0) l
  have hN : N = M * B := by
    ext r l
    refine Fin.cases ?_ (fun k => ?_) l
    · rw [h0, Matrix.mul_apply, Fin.sum_univ_succ]
      simp [B, mul_comm]
    · rw [hs, Matrix.mul_apply]
      simp [B]
  have hB : B.det = s := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have h1 : B.submatrix Fin.succ Fin.succ = 1 := by
      ext j k
      simp [B, Matrix.one_apply]
    have h2 : ∀ x : Fin q, B 0 x.succ = 0 := fun x => by
      simp [B, Ne.symm (Fin.succ_ne_zero x)]
    have h3 : B 0 0 = s := by simp [B]
    have e : (Fin.succAbove 0 : Fin q → Fin (q + 1)) = Fin.succ := funext Fin.zero_succAbove
    simp only [e, h1, h2, h3, Matrix.det_one, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, pow_zero, one_mul, mul_one, Fin.val_zero]
  rw [hN, Matrix.det_mul, hB, mul_comm]

variable {L : Type} [Field L] [Algebra L F]

theorem w364329 (δ : Derivation L F F) {q : ℕ} (v : Fin q → F) (w573381 : ∀ k, v k ≠ 0) :
    δ (∏ k, v k) = (∏ k, v k) * ∑ k, δ (v k) / v k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Derivation.leibniz, ih _ (fun k => w573381 _)]
    simp only [smul_eq_mul]
    field_simp [w573381 0]
    ring

theorem w349965 {q : ℕ} (D : Fin (q + 1) → Derivation L F F) (g : F) (v : Fin q → F)
    (w573381 : ∀ k, v k ≠ 0) :
    v015178 D (Fin.cons (g / ∏ k, v k) v) = v015178 D (Fin.cons g v) / ∏ k, v k := by
  have hP : ∏ k, v k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => w573381 k
  unfold v015178
  refine Eq.trans (w842010 _ _ (∏ k, v k)⁻¹ (fun k => -(g / ∏ k, v k) / v k) ?_ ?_)
    (inv_mul_eq_div _ _)
  · intro r
    simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
    rw [Derivation.leibniz_div, w364329 _ v w573381]
    have hs : ∑ k, -(g / ∏ k, v k) / v k * D r (v k) =
        -(g / ∏ k, v k) * ∑ k, D r (v k) / v k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hs]
    simp only [smul_eq_mul]
    field_simp
    ring
  · intro r k
    simp

theorem w149856 {q : ℕ} (E : Fin (q + 1) → Derivation L F F) (π : F) (u : Fin q → F)
    (h0 : E 0 π = 1) (hs : ∀ r : Fin q, E r.succ π = 0) :
    v015178 E (Fin.cons π u) = v015178 (fun r : Fin q => E r.succ) u := by
  unfold v015178
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Matrix.of_apply, Fin.cons_zero, h0, hs, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, pow_zero, one_mul, Fin.val_zero]
  have e : (Fin.succAbove 0 : Fin q → Fin (q + 1)) = Fin.succ := funext Fin.zero_succAbove
  rw [e]
  rfl

theorem w083870 {q : ℕ} (E : Fin (q + 2) → Derivation L F F) (g π : F)
    (u : Fin q → F) (i : Fin (q + 2)) (hπ : ∀ a, E a π = if a = i then 1 else 0) :
    v015178 E (Fin.cons g (Fin.cons π u)) =
      (-1) ^ ((i : ℕ) + 1) * v015178 (fun a : Fin (q + 1) => E (i.succAbove a)) (Fin.cons g u) := by
  unfold v015178
  rw [Matrix.det_succ_column _ (0 : Fin (q + 1)).succ]
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.of_apply, Fin.cons_succ, Fin.cons_zero, hπ, ite_true, mul_one,
      Fin.val_succ, Fin.val_zero, zero_add]
    congr 1
    congr 1
    ext a k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp
    · simp
  · intro b _ hb
    simp [hπ, hb]
  · simp

end w725573


section w820043

variable {K κ : Type} [Field K] [Field κ] (O : ValuationSubring K) (φ : O →+* κ)

open Classical in
def ev (x : K) : κ := if h : x ∈ O then φ ⟨x, h⟩ else 0

theorem w464624 (x : K) (h : x ∈ O) : ev O φ x = φ ⟨x, h⟩ := by
  simp [ev, h]

theorem w245792 (w : O) : ev O φ w = φ w := w464624 O φ _ w.2

theorem w328476 : ev O φ 1 = 1 := by
  rw [w464624 O φ 1 O.one_mem]
  exact map_one φ

theorem w265443 {x y : K} (hx : x ∈ O) (hy : y ∈ O) : ev O φ (x + y) = ev O φ x + ev O φ y := by
  rw [w464624 O φ _ hx, w464624 O φ _ hy, w464624 O φ _ (add_mem hx hy), ← map_add]
  rfl

theorem w254328 {x y : K} (hx : x ∈ O) (hy : y ∈ O) : ev O φ (x * y) = ev O φ x * ev O φ y := by
  rw [w464624 O φ _ hx, w464624 O φ _ hy, w464624 O φ _ (mul_mem hx hy), ← map_mul]
  rfl

theorem w315079 {x : K} (hx : x ∈ O) : ev O φ (-x) = -ev O φ x := by
  rw [w464624 O φ _ hx, w464624 O φ _ (neg_mem hx), ← map_neg]
  rfl

theorem w799733 {ι : Type} [Fintype ι] (f : ι → K) (h : ∀ a, f a ∈ O) :
    ∑ a, f a ∈ O ∧ ev O φ (∑ a, f a) = ∑ a, ev O φ (f a) := by
  have e : (∑ a, f a) = Subtype.val (∑ a, (⟨f a, h a⟩ : O)) := by simp
  refine ⟨by rw [e]; exact (∑ a, (⟨f a, h a⟩ : O)).2, ?_⟩
  rw [e, w245792, map_sum]
  exact Finset.sum_congr rfl fun a _ => (w464624 O φ _ (h a)).symm

theorem w336985 {ι : Type} [Fintype ι] (f : ι → K) (h : ∀ a, f a ∈ O) :
    ∏ a, f a ∈ O ∧ ev O φ (∏ a, f a) = ∏ a, ev O φ (f a) := by
  have e : (∏ a, f a) = Subtype.val (∏ a, (⟨f a, h a⟩ : O)) := by simp
  refine ⟨by rw [e]; exact (∏ a, (⟨f a, h a⟩ : O)).2, ?_⟩
  rw [e, w245792, map_prod]
  exact Finset.prod_congr rfl fun a _ => (w464624 O φ _ (h a)).symm

theorem w083479 {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (h : ∀ r j, M r j ∈ O) :
    M.det ∈ O ∧ ev O φ M.det = (Matrix.of fun r j => ev O φ (M r j)).det := by
  let w078915 : Matrix (Fin n) (Fin n) O := Matrix.of fun r j => ⟨M r j, h r j⟩
  have e : M.det = Subtype.val w078915.det := by
    rw [show Subtype.val w078915.det = O.toSubring.subtype w078915.det from rfl, RingHom.map_det]
    rfl
  refine ⟨by rw [e]; exact w078915.det.2, ?_⟩
  rw [e, w245792, RingHom.map_det]
  congr 1
  ext r j
  simp [w078915, w464624 O φ _ (h r j)]

variable {O φ}

theorem w108987 (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) {x u : K} (hx : x ∈ O)
    (hu : O.valuation u = 1) :
    u ∈ O ∧ ev O φ u ≠ 0 ∧ x / u ∈ O ∧ ev O φ (x / u) = ev O φ x / ev O φ u := by
  have w204069 : u ∈ O := (O.valuation_le_one_iff u).1 hu.le
  have w713276 : ev O φ u ≠ 0 := by
    rw [w464624 O φ _ w204069]
    intro h0
    have := (hφ _).1 h0
    simp [hu] at this
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hxu : x / u ∈ O := (O.valuation_le_one_iff _).1 (by
    rw [map_div₀, hu, div_one]
    exact (O.valuation_le_one_iff x).2 hx)
  refine ⟨w204069, w713276, hxu, eq_div_of_mul_eq w713276 ?_⟩
  rw [← w254328 O φ hxu w204069, div_mul_cancel₀ x hu0]

theorem w406644 (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) {x : K} (hx : x ∈ O) :
    ev O φ x = 0 ↔ O.valuation x < 1 := by
  rw [w464624 O φ _ hx]
  exact hφ _

variable (O φ)

def comp (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) (V : ValuationSubring κ) :
    ValuationSubring K where
  carrier := {x | x ∈ O ∧ ev O φ x ∈ V}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨mul_mem ha hb, by rw [w254328 O φ ha hb]; exact mul_mem ha' hb'⟩
  one_mem' := ⟨O.one_mem, by rw [w328476]; exact V.one_mem⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨add_mem ha hb, by rw [w265443 O φ ha hb]; exact add_mem ha' hb'⟩
  zero_mem' := ⟨O.zero_mem, by rw [w464624 O φ 0 O.zero_mem]; exact (map_zero φ) ▸ V.zero_mem⟩
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨neg_mem ha, by rw [w315079 O φ ha]; exact neg_mem ha'⟩
  mem_or_inv_mem' := by
    intro x
    by_cases hx : x ∈ O
    · by_cases h0 : ev O φ x = 0
      · left
        exact ⟨hx, h0 ▸ V.zero_mem⟩
      · have w573381 : O.valuation x = 1 := by
          have h1 := (O.valuation_le_one_iff x).2 hx
          have h2 : ¬ O.valuation x < 1 := fun h => h0 ((w406644 hφ hx).2 h)
          exact le_antisymm h1 (not_lt.1 h2)
        have hx0 : x ≠ 0 := by
          rintro rfl
          simp at w573381
        have hinv : O.valuation x⁻¹ = 1 := by rw [map_inv₀, w573381, inv_one]
        have w852013 : x⁻¹ ∈ O := (O.valuation_le_one_iff _).1 hinv.le
        have he : ev O φ x⁻¹ = (ev O φ x)⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [← w254328 O φ w852013 hx, inv_mul_cancel₀ hx0, w328476]
        rcases V.mem_or_inv_mem (ev O φ x) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨w852013, he ▸ h⟩
    · right
      have w852013 : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
      refine ⟨w852013, ?_⟩
      have hlt : O.valuation x⁻¹ < 1 := by
        by_contra hc
        have h1 := (O.valuation_le_one_iff _).2 w852013
        have h2 : O.valuation x⁻¹ = 1 := le_antisymm h1 (not_lt.1 hc)
        apply hx
        rw [← O.valuation_le_one_iff, ← inv_inv x, map_inv₀, h2, inv_one]
      rw [(w406644 hφ w852013).2 hlt]
      exact V.zero_mem

theorem w585182 (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) (V : ValuationSubring κ)
    (x : K) : x ∈ comp O φ hφ V ↔ x ∈ O ∧ ev O φ x ∈ V := Iff.rfl

end w820043

section Append

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem w758027 {p s s' : ℕ} (c : Fin s → K) (y : Fin s → Fin p → K) (c' : Fin s' → K)
    (y' : Fin s' → Fin p → K) :
    v489398 L (Fin.append c c') (Fin.append y y') = v489398 L c y + v489398 L c' y' := by
  simp [v489398, Fin.sum_univ_add]

theorem w378595 {p s s' : ℕ} (Δ : Fin p → Derivation L K K) (c : Fin s → K)
    (y : Fin s → Fin p → K) (c' : Fin s' → K) (y' : Fin s' → Fin p → K) :
    ∑ a, Fin.append c c' a * v015178 Δ (Fin.append y y' a) =
      ∑ a, c a * v015178 Δ (y a) + ∑ a, c' a * v015178 Δ (y' a) := by
  simp [Fin.sum_univ_add]

theorem w807717 {p s s' : ℕ} (D : Fin (p + 1) → Derivation L K K) (c : Fin s → K)
    (y : Fin s → Fin p → K) (c' : Fin s' → K) (y' : Fin s' → Fin p → K) :
    v466245 D (Fin.append c c') (Fin.append y y') = v466245 D c y + v466245 D c' y' := by
  simp [v466245, Fin.sum_univ_add]

end Append

section w294455

variable {K κ : Type} [Field K] [Field κ] {p : ℕ}

theorem w656191 {O : ValuationSubring K} {u : K} (h : O.valuation u = 1) : u ∈ O :=
  (O.valuation_le_one_iff u).1 h.le

theorem w600678 {O : ValuationSubring K} {u : K} (h : O.valuation u = 1) : u ≠ 0 := by
  rintro rfl
  simp at h

theorem w100123 {O : ValuationSubring K} {s : ℕ} (u : Fin s → K)
    (h : ∀ k, O.valuation (u k) = 1) : O.valuation (∏ k, u k) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun k _ => h k

theorem w541359 {O : ValuationSubring K} {q : ℕ} {g : K} {u : Fin q → K} (hg : g ∈ O)
    (hu : ∀ k, u k ∈ O) : ∀ k, (Fin.cons g u : Fin (q + 1) → K) k ∈ O := fun k => by
  refine Fin.cases ?_ (fun k => ?_) k <;> simp [hg, hu]

variable [Algebra ℂ K] [Algebra ℂ κ]

structure v232698 (O : ValuationSubring K) (φ : O →+* κ) (D : Fin (p + 2) → Derivation ℂ K K)
    (D' : Fin (p + 1) → Derivation ℂ κ κ) (π : K) (i : Fin (p + 2)) : Prop where
  hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1
  hπ : ∀ a, D a π = if a = i then 1 else 0
  w452736 : π ≠ 0
  w997113 : π ∈ O
  w026012 : O.valuation π < 1
  w886360 : ∀ a, ∀ w ∈ O, D a w ∈ O
  hD' : ∀ a w, w ∈ O → D' a (ev O φ w) = ev O φ (D (i.succAbove a) w)

variable {O : ValuationSubring K} {φ : O →+* κ} {D : Fin (p + 2) → Derivation ℂ K K}
  {D' : Fin (p + 1) → Derivation ℂ κ κ} {π : K} {i : Fin (p + 2)}

theorem w654587 {q : ℕ} (E : Fin q → Derivation ℂ K K) (hE : ∀ a, ∀ w ∈ O, E a w ∈ O)
    (u : Fin q → K) (hu : ∀ k, u k ∈ O) : v015178 E u ∈ O := by
  let w078915 : Matrix (Fin q) (Fin q) O := Matrix.of fun r k => ⟨E r (u k), hE _ _ (hu k)⟩
  have e : v015178 E u = Subtype.val w078915.det := by
    unfold v015178
    rw [show Subtype.val w078915.det = O.toSubring.subtype w078915.det from rfl, RingHom.map_det]
    rfl
  rw [e]
  exact w078915.det.2

theorem w568248 (S : v232698 O φ D D' π i) {q : ℕ} (E : Fin q → Fin (p + 1)) (u : Fin q → K)
    (hu : ∀ k, u k ∈ O) :
    ev O φ (v015178 (fun r => D (i.succAbove (E r))) u) =
      v015178 (fun r => D' (E r)) (fun k => ev O φ (u k)) := by
  have h2 := (w083479 O φ (Matrix.of fun r k => D (i.succAbove (E r)) (u k))
    fun r k => S.w886360 _ _ (hu k)).2
  unfold v015178
  rw [h2]
  congr 1
  ext r k
  simp [S.hD' _ _ (hu k)]

theorem w563835 (S : v232698 O φ D D' π i) (w606282 : w521420) {t s s' : ℕ} (c : Fin t → K)
    (y : Fin t → Fin (p + 1) → K) (g : Fin s → K) (u : Fin s → Fin p → K) (g' : Fin s' → K)
    (u' : Fin s' → Fin (p + 1) → K) (hg : ∀ a, g a ∈ O ∧ ∀ k, O.valuation (u a k) = 1)
    (hg' : ∀ a, g' a ∈ O ∧ ∀ k, O.valuation (u' a k) = 1)
    (hω : v489398 ℂ c y = v489398 ℂ (fun a => g a / (π * ∏ k, u a k)) (fun a => Fin.cons π (u a)) +
      v489398 ℂ (fun a => g' a / ∏ k, u' a k) u') (J : Fin p → Fin (p + 1)) :
    ev O φ (π * ∑ a, c a * v015178 (fun r => D ((Fin.cons i (fun r => i.succAbove (J r)) :
        Fin (p + 1) → Fin (p + 2)) r)) (y a)) =
      ∑ a, ev O φ (g a) / (∏ k, ev O φ (u a k)) * v015178 (fun r => D' (J r))
        (fun k => ev O φ (u a k)) := by
  set Δ : Fin (p + 1) → Derivation ℂ K K := fun r => D ((Fin.cons i (fun r => i.succAbove (J r)) :
        Fin (p + 1) → Fin (p + 2)) r) with hΔ
  have happ := hω.trans (w758027 _ _ _ _).symm
  have w107972 := ((w606282 ℂ K (p + 1)).2 _ _ c y _ _).1 happ Δ
  rw [w107972, w378595, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hα : ∀ a, π * (g a / (π * ∏ k, u a k) * v015178 Δ (Fin.cons π (u a))) =
      g a / (∏ k, u a k) * v015178 (fun r => D (i.succAbove (J r))) (u a) := by
    intro a
    rw [w149856 Δ π (u a) (by simp [hΔ, S.hπ])
      (fun r => by simp [hΔ, S.hπ, Fin.succAbove_ne])]
    rw [← mul_assoc, mul_div_assoc', mul_div_mul_left _ _ S.w452736]
    rfl
  simp only [hα]
  have w204069 : ∀ a k, u a k ∈ O := fun a k => w656191 ((hg a).2 k)
  have w861684 : ∀ a k, u' a k ∈ O := fun a k => w656191 ((hg' a).2 k)
  have hA : ∀ a, g a / (∏ k, u a k) ∈ O ∧ ev O φ (g a / (∏ k, u a k)) =
      ev O φ (g a) / ∏ k, ev O φ (u a k) := by
    intro a
    obtain ⟨-, -, h1, h2⟩ := w108987 S.hφ (hg a).1 (w100123 _ (hg a).2)
    exact ⟨h1, by rw [h2, (w336985 O φ _ (w204069 a)).2]⟩
  have w152759 : ∀ a, v015178 (fun r => D (i.succAbove (J r))) (u a) ∈ O := fun a =>
    w654587 _ (fun r => S.w886360 _) _ (w204069 a)
  have hB : ∀ b, g' b / ∏ k, u' b k ∈ O := fun b =>
    (w108987 S.hφ (hg' b).1 (w100123 _ (hg' b).2)).2.2.1
  have w265939 : ∀ b, v015178 Δ (u' b) ∈ O := fun b => w654587 _ (fun r => S.w886360 _) _ (w861684 b)
  have hβ : ∀ b, π * ((g' b / ∏ k, u' b k) * v015178 Δ (u' b)) ∈ O ∧
      ev O φ (π * ((g' b / ∏ k, u' b k) * v015178 Δ (u' b))) = 0 := by
    intro b
    have h1 := mul_mem (hB b) (w265939 b)
    refine ⟨mul_mem S.w997113 h1, ?_⟩
    rw [w254328 O φ S.w997113 h1, (w406644 S.hφ S.w997113).2 S.w026012, zero_mul]
  have w683209 : ∀ a, g a / (∏ k, u a k) * v015178 (fun r => D (i.succAbove (J r))) (u a) ∈ O :=
    fun a => mul_mem (hA a).1 (w152759 a)
  rw [w265443 O φ (w799733 O φ _ w683209).1 (w799733 O φ _ fun b => (hβ b).1).1, (w799733 O φ _ w683209).2,
    (w799733 O φ _ fun b => (hβ b).1).2]
  simp only [fun b => (hβ b).2, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [w254328 O φ (hA a).1 (w152759 a), (hA a).2, w568248 S J (u a) (w204069 a)]

end w294455

end w494228

theorem w494228 : w265860 := by
  intro w840653 w606282 w212371 w892929 w027095 w845738 K _ _ X p t O D z c y i w330560 w592256 w883164 hD w490566 w886360
    hu w463900
  obtain ⟨w731079, w837908, w452736⟩ := w840653 ℂ K X O w883164
  have w026012 : O.valuation (z i) < 1 := (hu.2 (z i)).2 le_rfl
  have hdisc : v454792 O (z i) := by
    refine ⟨hu, fun a ha => ?_⟩
    obtain ⟨j, hj⟩ := w452736.2 a ha
    have h1 : O.valuation w837908 < 1 := (w452736.1.2 w837908).2 le_rfl
    have e : O.valuation w837908 = O.valuation (z i) :=
      le_antisymm ((hu.2 w837908).1 h1) ((w452736.1.2 (z i)).1 w026012)
    exact ⟨j, by rw [hj, e]⟩
  obtain ⟨κ, _, _, φ, D', -, hφ, w744408, w849866, w225571, w335737, hD'⟩ :=
    w845738 ℂ K X (p + 1) O D (fun l => ⟨z l, w490566 l⟩) i w886360 w592256 w883164 hD hu
  have S : w494228.v232698 O φ D D' (z i) i :=
    { hφ := hφ
      hπ := fun a => hD.1 a i
      w452736 := hu.1
      w997113 := w490566 i
      w026012 := w026012
      w886360 := w886360
      hD' := fun a w hw => by
        rw [w494228.w464624 O φ _ hw, w494228.w464624 O φ _ (w886360 _ _ hw)]
        exact hD' a ⟨w, hw⟩ }
  obtain ⟨s1, s1', g1, u1, w457809, w179229, hg1, w256002, w700684⟩ :=
    w027095 ℂ K p O O (z i) (v489398 ℂ c y) hdisc (w463900 O w731079)
  have w204069 : ∀ a k, u1 a k ∈ O := fun a k => w494228.w656191 ((hg1 a).2 k)
  have w739757 : w611105 (v489398 ℂ (fun a => w494228.ev O φ (g1 a) /
      ∏ k, w494228.ev O φ (u1 a k)) (fun a k => w494228.ev O φ (u1 a k))) := by
    intro V hV
    have w784561 : ∀ a : ℂ, algebraMap ℂ K a ∈ w494228.comp O φ hφ V := fun a =>
      ⟨w731079 a, by rw [w494228.w464624 O φ _ (w731079 a), w744408]; exact hV a⟩
    obtain ⟨s2, s2', g2, w780697, w972280, w345149, hg2, w886103, w310437⟩ :=
      w027095 ℂ K p O (w494228.comp O φ hφ V) (z i) (v489398 ℂ c y) hdisc
        (w463900 _ w784561)
    have w183104 : ∀ a, g2 a ∈ O ∧ ∀ k, O.valuation (w780697 a k) = 1 := fun a =>
      ⟨((w494228.w585182 O φ hφ V _).1 (hg2 a).1).1, (hg2 a).2⟩
    have w992504 : ∀ a, w972280 a ∈ O ∧ ∀ k, O.valuation (w345149 a k) = 1 := fun a =>
      ⟨((w494228.w585182 O φ hφ V _).1 (w886103 a).1).1, (w886103 a).2⟩
    have heq : v489398 ℂ (fun a => w494228.ev O φ (g1 a) /
        ∏ k, w494228.ev O φ (u1 a k)) (fun a k => w494228.ev O φ (u1 a k)) =
        v489398 ℂ (fun a => w494228.ev O φ (g2 a) / ∏ k, w494228.ev O φ (w780697 a k))
          (fun a k => w494228.ev O φ (w780697 a k)) := by
      refine ((w606282 ℂ κ p).2 s1 s2 _ _ _ _).2 (p + 1) D'
        (fun a => φ ⟨z (i.succAbove a), w490566 _⟩) w335737 (fun J _ => ?_)
      exact (w494228.w563835 S w606282 c y g1 u1 w457809 w179229 hg1 w256002 w700684 J).symm.trans
        (w494228.w563835 S w606282 c y g2 w780697 w972280 w345149 w183104 w992504 w310437 J)
    rw [heq]
    exact ⟨s2, fun a => w494228.ev O φ (g2 a), fun a k => w494228.ev O φ (w780697 a k),
      fun a => ((w494228.w585182 O φ hφ V _).1 (hg2 a).1).2, rfl⟩
  have w532132 := w330560 κ s1 _ _ D' (fun a => φ ⟨z (i.succAbove a), w490566 _⟩) w849866 w225571 w739757
    w335737
  have happ := w700684.trans (w494228.w758027 _ _ _ _).symm
  have hsrc : v466245 D c y = v466245 D (Fin.append (fun a => g1 a / (z i * ∏ k, u1 a k))
      (fun a => w457809 a / ∏ k, w179229 a k)) (Fin.append (fun a => Fin.cons (z i) (u1 a)) w179229) := by
    rw [← w892929 ℂ K (p + 1) t D z c y hD, ← w892929 ℂ K (p + 1) _ D z _ _ hD]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(w212371 ℂ K (p + 1) t D c y (z l)).1 _ _ _ happ]
  rw [hsrc, w494228.w807717]
  refine add_mem ?_ ?_
  · show ∑ a, v015178 D (Fin.cons (g1 a / (z i * ∏ k, u1 a k)) (Fin.cons (z i) (u1 a))) ∈ O
    have w220495 : ∀ a, v015178 D (Fin.cons (g1 a / (z i * ∏ k, u1 a k)) (Fin.cons (z i) (u1 a))) =
        (-1) ^ ((i : ℕ) + 1) * (v015178 (fun r => D (i.succAbove r)) (Fin.cons (g1 a) (u1 a)) /
          (∏ k, u1 a k) / z i) := by
      intro a
      have w573381 : ∀ k, (Fin.cons (z i) (u1 a) : Fin (p + 1) → K) k ≠ 0 := fun k => by
        refine Fin.cases ?_ (fun k => ?_) k
        · simpa using hu.1
        · simpa using w494228.w600678 ((hg1 a).2 k)
      have h := w494228.w349965 D (g1 a) _ w573381
      rw [Fin.prod_cons] at h
      rw [h, w494228.w083870 D (g1 a) (z i) (u1 a) i (fun b => hD.1 b i)]
      ring
    simp only [w220495]
    rw [← Finset.mul_sum, ← Finset.sum_div]
    refine mul_mem (pow_mem (neg_mem O.one_mem) _) ?_
    have hcons : ∀ a k, (Fin.cons (g1 a) (u1 a) : Fin (p + 1) → K) k ∈ O :=
      fun a => w494228.w541359 (hg1 a).1 (w204069 a)
    have w217731 : ∀ a, v015178 (fun r => D (i.succAbove r)) (Fin.cons (g1 a) (u1 a)) /
        (∏ k, u1 a k) ∈ O ∧
        w494228.ev O φ (v015178 (fun r => D (i.succAbove r)) (Fin.cons (g1 a) (u1 a)) /
          (∏ k, u1 a k)) =
        v015178 D' (Fin.cons (w494228.ev O φ (g1 a)) fun k => w494228.ev O φ (u1 a k)) /
          ∏ k, w494228.ev O φ (u1 a k) := by
      intro a
      obtain ⟨-, -, h1, h2⟩ := w494228.w108987 hφ
        (w494228.w654587 _ (fun r => w886360 _) _ (hcons a))
        (w494228.w100123 _ (hg1 a).2)
      refine ⟨h1, ?_⟩
      have h3 := w494228.w568248 S (fun r => r) _ (hcons a)
      beta_reduce at h3
      rw [h2, h3, (w494228.w336985 O φ _ (w204069 a)).2]
      congr 2
      funext k
      refine Fin.cases ?_ (fun k => ?_) k <;> simp
    have hsum := w494228.w799733 O φ _ fun a => (w217731 a).1
    have w579418 : w494228.ev O φ (∑ a, v015178 (fun r => D (i.succAbove r))
        (Fin.cons (g1 a) (u1 a)) / (∏ k, u1 a k)) = 0 := by
      rw [hsum.2, ← w532132]
      unfold v466245
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [(w217731 a).2]
      have w713276 : ∀ k, w494228.ev O φ (u1 a k) ≠ 0 := fun k =>
        (w494228.w108987 hφ O.one_mem ((hg1 a).2 k)).2.1
      exact (w494228.w349965 D' _ _ w713276).symm
    have hlt := (w494228.w406644 hφ hsum.1).1 w579418
    have hle := (hu.2 _).1 hlt
    rw [← O.valuation_le_one_iff, map_div₀]
    exact (div_le_one₀ ((Valuation.pos_iff _).2 hu.1)).2 hle
  · show ∑ b, v015178 D (Fin.cons (w457809 b / ∏ k, w179229 b k) (w179229 b)) ∈ O
    refine sum_mem fun b _ => ?_
    have w573381 : ∀ k, w179229 b k ≠ 0 := fun k => w494228.w600678 ((w256002 b).2 k)
    rw [w494228.w349965 D (w457809 b) (w179229 b) w573381]
    exact (w494228.w108987 hφ (w494228.w654587 D w886360 _
      (w494228.w541359 (w256002 b).1 fun k => w494228.w656191 ((w256002 b).2 k)))
      (w494228.w100123 _ (w256002 b).2)).2.2.1


end w439130.w691679
