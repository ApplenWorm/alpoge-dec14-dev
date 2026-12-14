import P.M37746
import P.M44329
import P.M05993

set_option autoImplicit false
noncomputable section
namespace w399838.w476069
open Matrix w581521 w581521.L w581521.w476069
open w692049 (w555103)
open v011509 (w112899 v174850 w189449)
variable {n N l l₀ R t d e k : ℕ} {H : w555103 N l} {H₀ : w555103 n l₀} {x y : ℤ}

section
variable (σ : Std H)
include σ
theorem v791119 {i} (a : 0 ≤ H.wt i) (z : H.wt i ≠ 0) : ∃ k b s j, H.wt b = Pi.single k 1 ∧ H.L.c i b s ≠ 0 ∧ H.wt j + H.wt s = 0 ∧
    H.wt i = H.wt j + H.wt b ∧ 0 ≤ H.wt j := by
  obtain ⟨_, _, ν, cr⟩ := σ.w672810 z
  obtain ⟨k, hk⟩ : ∃ k, 0 < H.wt i k * ν k := by
    by_contra! f
    have : H.wt i ⬝ᵥ ν ≤ 0 := Finset.sum_nonpos fun k _ => f k
    rw [cr.two] at this; omega
  have w456038 : 0 < ν k := pos_of_mul_pos_right hk (a k)
  have w475049 : 0 < H.wt i k := pos_of_mul_pos_left hk w456038.le
  obtain ⟨b, hb⟩ := σ.base.1 k
  obtain ⟨s, hs⟩ := v011509.v105279 cr (a := b) (by rw [hb]; simpa using w456038)
  obtain ⟨j, e⟩ := v011509.w224517 σ s
  have e2 : H.wt i = H.wt j + H.wt b := by rw [H.w779923 _ _ _ hs, eq_neg_of_add_eq_zero_right e]; abel
  refine ⟨k, b, s, j, hb, hs, (add_comm _ _).trans e, e2, fun u => ?_⟩
  have := congrFun e2 u
  have := a u
  by_cases f : u = k <;> simp_all
theorem w539208 {p : ℕ → Fin N → Prop} (h0 : ∀ i, H.wt i = 0 → p 0 i) (h : ∀ (M : ℕ) i k b s j, H.wt b = Pi.single k 1 → H.L.c i b s ≠ 0 →
    H.wt j + H.wt s = 0 → H.wt i = H.wt j + H.wt b → H.wt i ⬝ᵥ 1 = M + 1 → p M j → p (M + 1) i) (M : ℕ) :
    ∀ i, 0 ≤ H.wt i → H.wt i ⬝ᵥ 1 = M → p M i := by
  induction M with
  | zero => exact fun i a c => h0 i (by_contra fun z => (v011509.w414510 a z).ne' c)
  | succ M ih =>
    intro i a c
    obtain ⟨k, b, s, j, p1, p2, w042049, w182631, w682313⟩ := v791119 σ a fun z => by simp [z] at c; omega
    exact h M i k b s j p1 p2 w042049 w182631 c (ih j w682313 (by rw [w182631, add_dotProduct, p1] at c; simpa using c))
theorem w161048 (i) : (H.wt i ⬝ᵥ 1).natAbs < N ∧ ∀ k, (H.wt i k).natAbs < N := by
  have p : ∀ i, 0 ≤ H.wt i → (H.wt i ⬝ᵥ 1).natAbs < N ∧ ∀ k, (H.wt i k).natAbs < N := fun i a => by
    obtain ⟨M, c⟩ := Int.eq_ofNat_of_zero_le (dotProduct_nonneg_of_nonneg a zero_le_one)
    have := w539208 σ (p := fun M _ => Finset.range (M + 1) ⊆ Finset.univ.image fun j => (H.wt j ⬝ᵥ 1).natAbs)
      (fun i z => by simpa using ⟨i, by simp [z]⟩) (fun M i _ _ _ _ _ _ _ _ c ih => by
        rw [Finset.range_add_one]; exact Finset.insert_subset (Finset.mem_image.2 ⟨i, Finset.mem_univ _, by omega⟩) ih) M i a c
    have := (Finset.card_le_card this).trans Finset.card_image_le
    rw [Finset.card_range, Finset.card_univ, Fintype.card_fin] at this
    refine ⟨by omega, fun k => ?_⟩
    have q : H.wt i k * 1 ≤ H.wt i ⬝ᵥ 1 := Finset.single_le_sum (f := fun k => H.wt i k * 1) (fun k _ => by simpa using a k) (Finset.mem_univ k)
    have : 0 ≤ H.wt i k := a k
    omega
  refine (σ.base.2 i).elim (p i) fun a => ?_
  obtain ⟨j, e⟩ := v011509.w224517 σ i
  simpa [eq_neg_of_add_eq_zero_right e] using p j (eq_neg_of_add_eq_zero_right e ▸ neg_nonneg.2 a)
theorem w658758 {i} (c : H.wt i ⬝ᵥ 1 = 1) : ∃ k, H.wt i = Pi.single k 1 := by
  have a := (σ.base.2 i).resolve_right fun a => (c ▸ one_pos : 0 < H.wt i ⬝ᵥ 1).not_ge (Finset.sum_nonpos fun k _ => by simpa using a k)
  obtain ⟨k, b, s, j, p1, -, -, w182631, w682313⟩ := v791119 σ a fun z => by simp [z] at c
  rw [w182631, add_dotProduct, p1] at c
  exact ⟨k, by rw [w182631, p1, show H.wt j = 0 from by_contra fun z => (v011509.w414510 w682313 z).ne' (by simpa using c), zero_add]⟩
theorem v289906 : l ≤ N := σ.rank ▸ (Finset.card_filter_le _ _).trans (by simp)
theorem Sc.wt (s : Sc R H.L) (i k) : w654880 R 1 (H.wt i k) := by have := (w161048 σ i).2 k; have := s.1; rw [w654880, pow_one]; omega
end
section
variable (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R)
include σ s h
theorem v743440 : (w825663 H.L ℤ).det.natAbs + 3 ≤ w534253 R 3 := by
  have := (w770866 h s.1 s.w825663).w731930 (k := 2) h (by nlinarith)
  have : 99 * w534253 R 2 ≤ w534253 R 3 := w227787 h
  have := w765902 (k := 2) h
  omega
omit σ in
theorem w206267 {i j m ν} (c : w129986 H i j m ν) : m.natAbs ≤ w534253 R 3 := c.w470404 ▸ (s.w059037 h _ _ _ _).w731930 h ((by omega : 4 ≤ R).trans (Nat.le_self_pow (by omega) R))
theorem w723330 {c : ℕ} (e : w534253 R 3 ≤ c) (A : Type) [CommRing A] (u : IsUnit (c.factorial : A)) : w753623 H A ∧ w112899 H A ∧ w141995 H A := by
  have γ := σ.w113447 ((v743440 σ s h).trans e) u
  have ln := (v289906 σ).trans s.1
  have k : ∀ {d z}, w654880 R d z → d ≤ R ^ 2 → z ≠ 0 → IsUnit (z : A) := fun a b z => w841299 u z ((a.w731930 h b).trans ((w301140 h (by omega)).trans e))
  obtain ⟨μ, hμ⟩ := w941395 h ln 2
  refine ⟨⟨γ, σ, fun d => w841299 u d.ne ((w206267 s h d).trans e), μ, fun a b f => ?_⟩, ⟨γ, σ, fun i j a b => ?_,
    fun a b j => k ((s.wt σ a j).v121055 h (s.wt σ b j)) (by nlinarith), fun i a b => k (s.c i a b) (by nlinarith)⟩, fun f a b j =>
      k (((s.wt σ a j).le h).v121055 h (w137100 (by simpa using ln) fun i => (s.wt σ b i).mul (s.wt σ (f i) j))) (by nlinarith)⟩
  · obtain ⟨p, q⟩ := hμ (H.wt a - H.wt b) fun j => (s.wt σ a j).v121055 h (s.wt σ b j)
    rw [← sub_dotProduct]
    exact k q (by nlinarith) (mt p (sub_ne_zero.2 f))
  · obtain ⟨m, ν, d⟩ := σ.w255345 a b
    exact ⟨m, ν, d, w841299 u d.ne ((w206267 s h d).trans e)⟩
end

variable (H H₀) in
structure w536022 (r : Fin N → Fin n) {K : Type} [Field K] (Q : Matrix (Fin N) (Fin n) K) : Prop where
  w113447 : w112899 H K
  hm : ∀ x, Q * ad H₀.L K x = ad H.L K (Q *ᵥ x) * Q
  w022064 : ∀ i, H.wt i ≠ 0 → H₀.wt (r i) ≠ 0 ∧ Q i (r i) ≠ 0 ∧ (∀ a, a ≠ i → Q a (r i) = 0) ∧ ∀ j, j ≠ r i → Q i j = 0
  w095070 : ∀ a j, H.wt a = 0 → H₀.wt j ≠ 0 → Q a j = 0
  w225675 : ∀ i k, H.wt i = Pi.single k 1 → Q i (r i) = 1
section
variable {r : Fin N → Fin n} {K : Type} [Field K] {Q : Matrix (Fin N) (Fin n) K} (q : w536022 H H₀ r Q) {i j : Fin N}
include q
theorem w536022.w536605 {A : w427199 n K} {B : w427199 N K} (e : Q * A = B * Q) (a : H.wt i ≠ 0) (b : H.wt j ≠ 0) : Q i (r i) * A (r i) (r j) = B i j * Q j (r j) := by
  have := congrFun₂ e i (r j)
  rwa [mul_apply, mul_apply, Finset.sum_eq_single_of_mem (r i) (Finset.mem_univ _) fun c _ f => by rw [(q.w022064 i a).2.2.2 c f, zero_mul],
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun c _ f => by rw [(q.w022064 j b).2.2.1 c f, mul_zero]] at this
theorem w536022.E (a : H.wt i ≠ 0) : Q * (H₀.L.c (r i)).map (Int.cast : ℤ → K) = Q i (r i) • (H.L.c i).map (Int.cast : ℤ → K) * Q := by
  rw [← w689330, ← w689330, q.hm, ← w758509]
  exact congrArg (ad H.L K · * Q) (funext fun c => by by_cases f : c = i <;> simp [f, (q.w022064 i a).2.2.1 c])
theorem w536022.v847465 (a : H.wt i ≠ 0) (e : H.wt i + H.wt j = 0) : (((H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i : ℤ) : K) ≠ 0 ∧
    ((H₀.L.c (r i) * H₀.L.c (r j) - H₀.L.c (r j) * H₀.L.c (r i)) (r i) (r i) : ℤ) =
      Q i (r i) * Q j (r j) * ((H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i : ℤ) := by
  obtain ⟨m, ν, c, u⟩ := q.w113447.w255345 i j a e
  have := q.w536605 (A := (Int.castRingHom K).mapMatrix (H₀.L.c (r i) * H₀.L.c (r j) - H₀.L.c (r j) * H₀.L.c (r i)))
    (B := (Q i (r i) * Q j (r j)) • (Int.castRingHom K).mapMatrix (H.L.c i * H.L.c j - H.L.c j * H.L.c i)) (by
      simp only [map_sub, map_mul, RingHom.mapMatrix_apply, Int.coe_castRingHom, Matrix.mul_sub, ← Matrix.mul_assoc, q.E a, q.E c.v314753]
      simp only [Matrix.mul_assoc, q.E a, q.E c.v314753, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul]
      module) a a
  exact ⟨c.w470404 ▸ u.ne_zero, mul_left_cancel₀ (q.w022064 i a).2.1 (this.trans (mul_comm _ _))⟩
end
variable (H H₀) in
def w196953 (r : Fin N → Fin n) (t d : ℕ) (a : Fin N) (j : Fin n) : Prop := ∃ u v : ℤ, w654880 t d u ∧ w654880 t d v ∧
  ∀ (K : Type) [Field K] (Q : Matrix (Fin N) (Fin n) K), w536022 H H₀ r Q → (v : K) ≠ 0 ∧ v * Q a j = u
theorem w348245 (σ : Std H) (s : Sc R H.L) (s₀ : Sc R H₀.L) (h : 99 ≤ R) (r : Fin N → Fin n) (a j) : w196953 H H₀ r R (R ^ 2) a j := by
  have z : ∀ {d a j}, (∀ (K : Type) [Field K] (Q : Matrix (Fin N) (Fin n) K), w536022 H H₀ r Q → Q a j = 0) → w196953 H H₀ r R d a j := fun f =>
    ⟨0, 1, w639744, w590270 h, fun K _ Q q => by simp [f K Q q]⟩
  have p : ∀ i, 0 ≤ H.wt i → H.wt i ≠ 0 → w196953 H H₀ r R (5 * R) i (r i) := fun i a b => by
    obtain ⟨M, c⟩ := Int.eq_ofNat_of_zero_le (dotProduct_nonneg_of_nonneg a zero_le_one)
    obtain ⟨u, v, f1, f2, w207706⟩ := w539208 σ (p := fun M i => H.wt i ≠ 0 → w196953 H H₀ r R (5 * M) i (r i)) (fun i z f => (f z).elim)
      (fun M i k b s' j p1 p2 w042049 w182631 _ ih i0 => by
        by_cases w271445 : H.wt j = 0
        · exact ⟨1, 1, w590270 h, w590270 h, fun K _ Q q => by simp [q.w225675 i k (by rw [w182631, w271445, zero_add, p1])]⟩
        obtain ⟨u, v, f1, f2, w207706⟩ := ih w271445
        refine ⟨_, _, (f1.mul (s.w059037 h j s' j j)).mul (s₀.c (r i) (r b) (r s')), (f2.mul (s₀.w059037 h (r j) (r s') (r j) (r j))).mul (s.c i b s'),
          fun K _ Q q => ?_⟩
        obtain ⟨g1, g2⟩ := w207706 K Q q
        obtain ⟨w731638, w969539⟩ := q.v847465 w271445 w042049
        have w120277 := q.w536605 (q.E i0) (i := b) (by simp [p1]) (v011509.w885192 w042049 w271445)
        rw [q.w225675 b k p1, Matrix.smul_apply, map_apply, map_apply, smul_eq_mul, one_mul] at w120277
        simp only [Int.cast_mul, w969539, w120277, ← g2]
        exact ⟨mul_ne_zero (mul_ne_zero g1 (mul_ne_zero (mul_ne_zero (q.w022064 j w271445).2.1 (q.w022064 _ (v011509.w885192 w042049 w271445)).2.1) w731638))
          (q.w113447.str _ _ _ p2).ne_zero, by ring⟩) M i a c b
    have := (w161048 σ i).1
    have := s.1
    exact ⟨u, v, f1.le h, f2.le h, w207706⟩
  have w678882 : 5 * R + 4 ≤ R ^ 2 := by nlinarith
  by_cases a0 : H.wt a = 0
  · by_cases w271445 : H₀.wt j = 0
    swap
    · exact z fun K _ Q q => q.w095070 a j a0 w271445
    refine ⟨cramer (w825663 H.L ℤ) (fun b => ∑ i, H.L.c b i i * if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i)) a, (w825663 H.L ℤ).det,
      (w770866 (d := 4) h s.1 fun b c => ?_).le h, (w770866 h s.1 s.w825663).le h, fun K _ Q q => ⟨w947640 (H := H) (R := K) ▸ q.w113447.w825663.ne_zero, ?_⟩⟩
    · rw [updateCol_apply]
      split_ifs
      exacts [(w137100 (by simpa using s.1) fun i => (s.c b i i).mul (e := 1) (by split_ifs; exacts [w639744, s₀.c _ _ _])).le h, s.w825663 b c]
    have c : Q *ᵥ Pi.single j 1 ∈ w617979 H K {0} := fun i f => by simpa using (q.w022064 i f).2.2.2 j fun g => (q.w022064 i f).1 (g ▸ w271445)
    obtain ⟨t, e⟩ := σ.w605435 c
    have e2 : ∀ i, (((if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i) : ℤ)) : K) = v201174 H t i i := fun i => by
      split_ifs with f
      · simp [v201174, f]
      · have := q.w536605 (q.hm (Pi.single j 1)) f f
        rw [w689330, e, mul_comm] at this
        exact mul_right_cancel₀ (q.w022064 i f).2.1 this
    have w694113 := congrArg ((Int.castRingHom K) ∘ ·) (mulVec_cramer (w825663 H.L ℤ) fun b => ∑ i, H.L.c b i i * if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i))
    have := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 q.w113447.w825663) (a₁ := ((w825663 H.L ℤ).det : K) • Q *ᵥ Pi.single j 1)
      (a₂ := (Int.castRingHom K) ∘ cramer (w825663 H.L ℤ) fun b => ∑ i, H.L.c b i i * if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i)) (funext fun b => by
        rw [mulVec_smul, Pi.smul_apply, ← single_one_dotProduct b (w825663 H.L K *ᵥ Q *ᵥ _), w891079, e, w689330]
        refine Eq.trans ?_ ((congrFun w694113 b).symm.trans ((Int.castRingHom K).map_mulVec _ _ b))
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_sum, eq_intCast, e2]
        simp [v201174, trace])
    simpa using congrFun this a
  by_cases f : j = r a
  swap
  · exact z fun K _ Q q => (q.w022064 a a0).2.2.2 j f
  subst f
  rcases σ.base.2 a with b | b
  · exact let ⟨u, v, f1, f2, w207706⟩ := p a b a0; ⟨u, v, f1.le h, f2.le h, w207706⟩
  obtain ⟨i, e⟩ := v011509.w224517 σ a
  have i0 := v011509.w885192 e a0
  obtain ⟨u, v, f1, f2, w207706⟩ := p i (eq_neg_of_add_eq_zero_right e ▸ neg_nonneg.2 b) i0
  refine ⟨_, _, (f2.mul (s₀.w059037 h (r a) (r i) (r a) (r a))).le h, (f1.mul (s.w059037 h a i a a)).le h, fun K _ Q q => ?_⟩
  obtain ⟨g1, g2⟩ := w207706 K Q q
  obtain ⟨w731638, w969539⟩ := q.v847465 a0 e
  simp only [Int.cast_mul, w969539, ← g2]
  exact ⟨mul_ne_zero (mul_ne_zero g1 (q.w022064 i i0).2.1) w731638, by ring⟩
theorem den (σ : Std H) (s : Sc R H.L) (s₀ : Sc R H₀.L) (h : 99 ≤ R) (r : Fin N → Fin n) : ∃ (D : ℤ) (δ : Matrix (Fin N) (Fin n) ℤ),
    w654880 R (R ^ 5) D ∧ (∀ a j, w654880 R (R ^ 5) (δ a j)) ∧ ∀ (K : Type) [Field K] (Q : Matrix (Fin N) (Fin n) K), w536022 H H₀ r Q →
      (D : K) ≠ 0 ∧ δ.map (Int.cast : ℤ → K) = (D : K) • Q := by
  choose u v f1 f2 w207706 using fun p : Fin N × Fin n => w348245 σ s s₀ h r p.1 p.2
  have c : ∀ T : Finset (Fin N × Fin n), R ^ 2 + R ^ 2 * T.card ≤ R ^ 5 := fun T => by
    have a : T.card ≤ R * R := T.card_le_univ.trans (by simpa using Nat.mul_le_mul s.1 s₀.1)
    rw [← mul_one_add, pow_add R 2 3]
    exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul h h])
  refine ⟨∏ p, v p, of fun a j => u (a, j) * ∏ p ∈ Finset.univ.erase (a, j), v p, (w662275 f2).le h (le_of_add_le_right (c _)),
    fun a j => ((f1 _).mul (w662275 f2)).le h (c _), fun K _ Q q =>
      ⟨by rw [Int.cast_prod]; exact Finset.prod_ne_zero_iff.2 fun p _ => (w207706 p K Q q).1, Matrix.ext fun a j => ?_⟩⟩
  rw [map_apply, of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (a, j)), Int.cast_mul, Int.cast_mul, ← (w207706 (a, j) K Q q).2]
  exact mul_right_comm _ _ _
section
variable {K : Type} [Field K] {w : w189449 l} {g g' : w427199 N K} (σ : Std H) (ht : ∀ v, w v ⬝ᵥ 1 = v ⬝ᵥ 1) (s : w897359 H w g g')
include σ ht s
theorem w496265 : w897359 H w.symm g' g := ⟨mul_eq_one_comm.1 s.inv, s.hm.v308409 s.inv, s.mon.v308409 s.inv, fun a b k p q => by
  have e : H.wt b = w (H.wt a) := by rw [q, w.apply_symm_apply]
  obtain ⟨k', f⟩ := w658758 σ (i := a) (by rw [← ht, ← e, p]; simp)
  have := congrFun₂ (show g' * g = 1 from mul_eq_one_comm.1 s.inv) a a
  rwa [mul_apply, Finset.sum_eq_single_of_mem b (Finset.mem_univ _) fun c _ u => by rw [s.mon.v345744 (by simp [f]) e c u, mul_zero],
    s.w225675 b a k' f e, mul_one, one_apply_eq] at this⟩
theorem w808363 (δ : w112899 H K) {r} (e : ∀ a, H.wt a = w (H.wt (r a))) : w536022 H H r g := ⟨δ, s.hm, fun i a =>
    have z : H.wt (r i) ≠ 0 := fun z => a (by rw [e, z, map_zero])
    ⟨z, let ⟨b, f⟩ := v011509.w463425 s.inv (r i); not_not.1 (mt (s.mon.v345744 z (e i) b) f) ▸ f, s.mon.v345744 z (e i), fun j f => s.mon i j fun u =>
      f (H.one _ _ (w.injective ((e i).symm.trans u)) z).symm⟩,
  fun a j p q => s.mon a j fun u => q (w.map_eq_zero_iff.1 (u.symm.trans p)), fun i k p =>
    let ⟨k', f⟩ := w658758 σ (i := r i) (by rw [← ht, ← e, p]; simp); s.w225675 i _ k' f (e i)⟩
end
theorem w818715 (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R) {w : w189449 l} (d : w858046 H w) (c : ℕ) (e : w534253 R 6 ≤ c) : ∃ δ δ' : w427199 N ℤ,
    (∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : w427199 N k, w897359 H w g g') →
      ∀ (A : Type) [CommRing A] (r : A), c.factorial * r = 1 → w897359 H w (v081207 r δ) (v081207 r δ') := by
  choose r hr using d.2.1
  choose r' hr' using d.1
  obtain ⟨D, δ, a1, a2, a3⟩ := den σ s s h r
  obtain ⟨D', δ', w747348, w583709, w462446⟩ := den σ s s h r'
  refine ⟨((c.factorial : ℤ) / D) • δ, ((c.factorial : ℤ) / D') • δ', fun ⟨k, _, u, g, g', q⟩ A _ x hx => ?_⟩
  have γ := (w723330 σ s h ((w301140 h (by omega)).trans e) k u).2.1
  obtain ⟨c1, c2⟩ := a3 k g (w808363 σ d.2.2 q γ fun a => by rw [hr, w.apply_symm_apply])
  obtain ⟨w915672, w905775⟩ := w462446 k g' (w808363 σ (fun v => by rw [← d.2.2, w.apply_symm_apply]) (w496265 σ d.2.2 q) γ fun a => by
    rw [hr', w.symm_apply_apply])
  have w506625 : 2 * R ^ 5 + 9 ≤ R ^ 6 := by have := Nat.le_self_pow (n := 5) (by omega) R; rw [pow_succ R 5]; nlinarith
  have z : ∀ {x y : ℤ}, w654880 R (2 * R ^ 5 + 8) x → w654880 R (2 * R ^ 5 + 8) y → (x : k) = y → x = y := fun a b f => sub_eq_zero.1 (by_contra fun o =>
    (w841299 u o (((a.v121055 h b).w731930 h w506625).trans e)).ne_zero (by rw [Int.cast_sub, f, sub_self]))
  have i : ∀ D : ℤ, w654880 R (R ^ 5) D → (D : k) ≠ 0 → ∀ δ : w427199 N ℤ, ∃ y : A, y * D = 1 ∧ v081207 x (((c.factorial : ℤ) / D) • δ) = v081207 y δ := fun D a b δ =>
    ⟨x * ((c.factorial : ℤ) / D : ℤ), by
      rw [mul_assoc, ← Int.cast_mul, Int.ediv_mul_cancel (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial
        (Int.natAbs_pos.2 fun o => b (by rw [o, Int.cast_zero])) ((a.w731930 h (by omega)).trans e)))), Int.cast_natCast, mul_comm, hx],
      Matrix.ext fun i j => by simp only [v081207, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_mul, mul_assoc]⟩
  obtain ⟨y, w223984, y2⟩ := i D a1 c1 δ
  obtain ⟨y', w501625, w822701⟩ := i D' w747348 w915672 δ'
  have en : ∀ a b, (δ a b : k) = D * g a b := congrFun₂ c2
  have en' : ∀ a b, (δ' a b : k) = D' * g' a b := congrFun₂ w905775
  rw [y2, w822701]
  refine ⟨Matrix.ext fun a b => ?_, w033987 fun j => Matrix.ext fun a b => ?_, fun a b f => ?_, fun a b j p f => ?_⟩
  · have := congrArg (Int.cast : ℤ → A) (z ((w494552 s.1 a2 w583709 a b).le h) (((a1.mul w747348).mul (e := 0) (y := if a = b then 1 else 0) (by
      split_ifs; exacts [w590270 h, w639744])).le h) (by
        have := congrFun₂ q.inv a b
        simp only [mul_apply, one_apply] at this ⊢
        push_cast
        rw [← this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [en, en', mul_mul_mul_comm]))
    rw [v081207, v081207, smul_mul_smul_comm]
    simp only [Matrix.smul_apply, mul_apply, map_apply, one_apply, smul_eq_mul] at this ⊢
    push_cast at this
    rw [this, ← mul_assoc, mul_mul_mul_comm, w223984, w501625, one_mul, one_mul]
  · have := congrArg (Int.cast : ℤ → A) (z ((a1.mul (w494552 s.1 a2 (s.c j) a b)).le h) ((w494552 (A := of fun a i => ∑ t, δ t j * H.L.c t a i) s.1
      (fun a i => w137100 (by simpa using s.1) fun t => (a2 t j).mul (s.c t a i)) a2 a b).le h) (by
        have := congrFun₂ (q.hm (Pi.single j 1)) a b
        rw [w689330] at this
        simp only [ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
        push_cast
        simp only [en, mul_assoc, mul_left_comm _ (D : k), ← Finset.mul_sum, this]))
    rw [w689330]
    simp only [v081207, ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
    push_cast at this
    simp only [mul_assoc, mul_left_comm _ y, ← Finset.mul_sum, ← this]
    rw [← mul_assoc y D, w223984, one_mul]
  · simp [v081207, z ((a2 a b).le h) w639744 (by rw [en, q.mon a b f, mul_zero, Int.cast_zero])]
  · simpa [v081207, z ((a2 a b).le h) (a1.le h) (by rw [en, q.w225675 a b j p f, mul_one])] using w223984
theorem v576431 {M ι : Type} [Monoid M] [Fintype ι] {S : Set M} (f : M → ι) (i : Set.InjOn f (Submonoid.closure S)) {x}
    (m : x ∈ Submonoid.closure S) : ∃ L : List M, L.length ≤ Fintype.card ι ∧ (∀ y ∈ L, y ∈ S) ∧ L.prod = x := by
  obtain ⟨L, a, rfl⟩ := Submonoid.exists_list_of_mem_closure m
  induction e : L.length using Nat.strong_induction_on generalizing L with | _ n ih =>
  subst e
  by_cases! c : L.length ≤ Fintype.card ι
  · exact ⟨L, c, a, rfl⟩
  have t : ∀ j, (L.take j).prod ∈ Submonoid.closure S := fun j => list_prod_mem fun y u => Submonoid.subset_closure (a y (List.mem_of_mem_take u))
  obtain ⟨p, q, lt, e⟩ : ∃ p q : Fin L.length, p < q ∧ f (L.take p).prod = f (L.take q).prod := by
    obtain ⟨p, q, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin L.length => f (L.take j).prod) (by simpa using c)
    exact ne.lt_or_gt.elim (fun u => ⟨p, q, u, e⟩) fun u => ⟨q, p, u, e.symm⟩
  have e' : (L.take p ++ L.drop q).prod = L.prod := by rw [List.prod_append, i (t p) (t q) e, List.prod_take_mul_prod_drop]
  exact e' ▸ ih _ (by have := q.2; have : p.1 < q.1 := lt; simp; omega) _
    (fun y u => a y ((List.mem_append.1 u).elim List.mem_of_mem_take List.mem_of_mem_drop)) (e'.symm ▸ m) rfl
open v011509 in
theorem w277978 (σ : Std H) (Λ : v574918 l) (A : Type) [CommRing A] (B : Subring A) (γ : w112899 H B) : ∀ g ∈ w247045 H Λ B,
    w689164 H B (w828684 H B {i | H.wt i ∈ Λ}) (3 * (N + 1) ^ N) g := fun g ⟨a, w, b, ω, c, d⟩ => by
  classical
  obtain ⟨L, l1, w079641, rfl⟩ := v576431 (ι := Fin N → Option (Fin N)) (fun ω j => if u : ω (H.wt j) ∈ Set.range H.wt then some u.choose else none)
    (fun ω p ω' q e => LinearMap.pi_ext fun k z => by
      obtain ⟨j, f⟩ := σ.base.1 k
      have p' := (σ.w026641 p).1 _ ⟨j, rfl⟩
      have q' := (σ.w026641 q).1 _ ⟨j, rfl⟩
      have := congrFun e j
      simp only [dif_pos p', dif_pos q', Option.some.injEq] at this
      rw [← mul_one z, ← smul_eq_mul, Pi.single_smul, map_smul, map_smul, ← f, ← p'.choose_spec, ← q'.choose_spec, this]) c
  have k : ∀ L : List (w707904 l), (∀ y ∈ L, y ∈ w358701 H (· ∈ Λ)) → ∃ (g : w427199 N A) (w : w189449 l), v174850 H w g ∧ (∀ v, w v = L.prod v) ∧
      w689164 H B (w828684 H B {i | H.wt i ∈ Λ}) (3 * L.length) g := fun L u => by
    induction L with
    | nil => exact ⟨1, _, w115973 (one_mem (T H B)), fun _ => rfl, .tor (one_mem _)⟩
    | cons y L ih =>
      obtain ⟨g', w', w747348, w583709, w462446⟩ := ih fun y v => u y (List.mem_cons_of_mem _ v)
      obtain ⟨i, j, m, ν, c, h, rfl⟩ := u y List.mem_cons_self
      obtain ⟨m', _, c', u⟩ := γ.w255345 i j c.v579514 c.w224517
      obtain ⟨b, p, q⟩ := γ.w416230 c (by rwa [c.w470404, ← c'.w470404])
      have r : w828684 H B {i | H.wt i ∈ Λ} i 1 := ⟨c.v579514, h, one_mem _⟩
      have r' : w828684 H B {i | H.wt i ∈ Λ} j b := ⟨c.v314753, w532924 c.w224517 h, p⟩
      exact ⟨_, _, q.mul w747348, fun v => by rw [AddEquiv.trans_apply, w583709]; rfl, (w689164.mul v556037 (N := 3)
        ⟨[(i, 1), (j, b), (i, 1)], le_rfl, by simp [r, r'], 1, one_mem _, by simp [mul_assoc]⟩ w462446).mono (by simp; omega) fun _ _ => id⟩
  obtain ⟨w586492, w579066, p, q, r⟩ := k L w079641
  obtain ⟨t, t1, rfl⟩ := (γ.map B.subtype).v687809 γ.two a r.G (fun s t z => b s t (by rwa [d, ← q])) p
  exact (r.mul v556037 (.tor t1)).mono (by simpa using l1) fun _ _ => id

end w399838.w476069
