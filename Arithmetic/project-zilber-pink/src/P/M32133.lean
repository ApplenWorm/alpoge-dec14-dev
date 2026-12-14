import P.M36237

set_option autoImplicit false
noncomputable section
namespace w810138.w250134
open Polynomial

theorem w997405 {x : ℂ} {c : ℕ → ℂ} {n : ℕ} {B R : ℝ} (hB : 1 ≤ B) (hR : 1 ≤ R)
    (h : ∑ k ∈ Finset.range n, c k * x ^ k + x ^ n = 0) (hc : ∀ k < n, ‖c k‖ ≤ B * R ^ (n - k)) : ‖x‖ ≤ n * B * R := by
  by_contra hn
  rw [not_le] at hn
  obtain rfl | ⟨m, rfl⟩ := n.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ m, n = m + 1)
  · simp at h
  have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) * B := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos m) hB
  have h2 : R ≤ ‖x‖ := (le_mul_of_one_le_left (by linarith) h1).trans hn.le
  have h3 : ‖x‖ ^ (m + 1) ≤ (m + 1 : ℕ) * (B * R * ‖x‖ ^ m) := by
    rw [← norm_pow, ← neg_eq_of_add_eq_zero_right h, norm_neg, ← nsmul_eq_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_).trans_eq (by rw [Finset.card_range]))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    have := hc k (by omega)
    rw [show k + j + 1 - k = j + 1 by omega] at this
    rw [norm_mul, norm_pow]
    calc _ ≤ B * R ^ (j + 1) * ‖x‖ ^ k := by gcongr
      _ = B * R * (R ^ j * ‖x‖ ^ k) := by ring
      _ ≤ B * R * (‖x‖ ^ j * ‖x‖ ^ k) := by gcongr
      _ = _ := by ring
  have h4 : 0 < ‖x‖ ^ m := pow_pos (by linarith) m
  rw [pow_succ] at h3
  nlinarith

variable {σ L : Type} [Field L] {T : σ → L}

theorem w357067.v665726 {D : ℕ} {B : ℝ} (h : 0 ≤ B) : w357067 T 0 D B :=
  ⟨zero_mem _, fun φ ρ h1 _ => by rw [v767216, norm_zero]; positivity⟩

theorem w130864 (t : L) {D : ℕ} {B : ℝ} (hB : 1 ≤ B) (s : Multiset L) (h : ∀ r ∈ s, w357067 T (t * r) D B) (k : ℕ) :
    w357067 T (t ^ (s.card - k) * (s.map fun r => X - C r).prod.coeff k) ((s.card - k) * D) ((2 * B) ^ s.card) := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simpa using w357067.v122109
    | succ k => simpa [coeff_one] using w357067.v665726 (T := T) (D := 0) zero_le_one
  | cons r s ih =>
    have ih := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have hr := h r (Multiset.mem_cons_self _ _)
    have p0 : 0 < (2 * B) ^ s.card := by positivity
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comm (X - C r), pow_succ (2 * B)]
    cases k with
    | zero =>
      have := ((ih 0).mul hr).v480196.mono (D' := (s.card + 1 - 0) * D) (B' := (2 * B) ^ s.card * (2 * B))
        (le_of_eq (by simp [Nat.succ_mul])) (by nlinarith)
      convert this using 1
      simp; ring
    | succ k =>
      rw [coeff_mul_X_sub_C, Nat.add_sub_add_right]
      by_cases hk : k + 1 ≤ s.card
      · have e : s.card - k = s.card - (k + 1) + 1 := by omega
        have := ((ih k).v121055 (((ih (k + 1)).mul hr).mono (le_of_eq (by rw [e, Nat.succ_mul])) le_rfl)).mono le_rfl
          (B' := (2 * B) ^ s.card * (2 * B)) (by nlinarith)
        convert this using 1
        rw [e]; ring
      · rw [coeff_eq_zero_of_natDegree_lt (n := k + 1) (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega),
          zero_mul, sub_zero]
        exact (ih k).mono le_rfl (by nlinarith)

theorem w142950 {a : L} {D : ℕ} {B : ℝ} (hB : 1 ≤ B) {p : L[X]} (hp : p.Monic) (h0 : p.eval a = 0)
    (h : ∀ k < p.natDegree, w357067 T (p.coeff k) ((p.natDegree - k) * D) B) : w357067 T a D (p.natDegree * B) := by
  have ha : a ∈ w455416 T := w691011 hp (fun k => by
    rcases lt_trichotomy k p.natDegree with l | rfl | l
    · exact (h k l).1
    · rw [hp.coeff_natDegree]; exact one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt l]; exact zero_mem _) h0
  refine ⟨ha, fun φ ρ h1 h2 => w997405 (c := fun k => val φ (p.coeff k)) hB (one_le_pow₀ h1) ?_ fun k hk => ?_⟩
  · have m : ∀ k ∈ Finset.range p.natDegree, p.coeff k * a ^ k ∈ w377109 T := fun k hk =>
      mul_mem (h k (Finset.mem_range.1 hk)).w564880 (pow_mem (w727165 ha) k)
    have := congrArg (val φ) h0
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul, v767216,
      v854966 φ (sum_mem m) (pow_mem (w727165 ha) _), v082918 φ _ m, v855644 φ (w727165 ha)] at this
    rw [← this]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by
      rw [v939105 φ (h k (Finset.mem_range.1 hk)).w564880 (pow_mem (w727165 ha) k), v855644 φ (w727165 ha)]
  · rw [← pow_mul, mul_comm D]; exact (h k hk).2 φ ρ h1 h2

variable [Fintype σ] [CharZero L] [IsAlgClosed L]

theorem w550974 (h0 : v019152) (hT : IsTranscendenceBasis ℚ T) {f : MvPolynomial σ ℤ} {D : ℕ} {B : ℝ}
    (h : w357067 T (w059768 T f) D B) : w418758 f D B := fun t ρ h1 h2 => by
  obtain ⟨φ, hφ⟩ := (h0 σ L T hT ℂ).1 t
  have := h.2 φ ρ h1 fun i => hφ i ▸ h2 i
  rw [w576856, w921950 φ (w113124 T)] at this
  simpa only [hφ] using this

theorem w178173 {K : Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L] (a : L) : ∃ s : Multiset L,
    s.card = (minpoly K a).natDegree ∧ (minpoly K a).map (algebraMap K L) = (s.map fun r => X - C r).prod ∧
      ∀ r ∈ s, ∃ g : L ≃ₐ[K] L, g a = r := by
  have := w732734 (K := K) (L := L)
  have hi : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have hm := (minpoly.monic hi).map (algebraMap K L)
  refine ⟨_, by rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map],
    (IsAlgClosed.splits _).eq_prod_roots_of_monic hm, fun r hr => minpoly.exists_algEquiv_of_root' hi.isAlgebraic ?_⟩
  rw [← eval_map_algebraMap]; exact (mem_roots hm.ne_zero).1 hr

theorem v790030 (h0 : v019152) (hT : IsTranscendenceBasis ℚ T) {a : L} (ha : a ∈ w455416 T) :
    ∃ p : (MvPolynomial σ ℤ)[X], p.Monic ∧ p.natDegree = v957260 T a ∧
    p.map (w059768 T) = (minpoly (v436134 T) a).map (algebraMap (v436134 T) L) ∧ ∀ (t : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ), 1 ≤ B →
      w357067 T (w059768 T t * a) D B → ∀ k, w418758 (t ^ (v957260 T a - k) * p.coeff k) ((v957260 T a - k) * D) ((2 * B) ^ v957260 T a) := by
  have := hT.isAlgebraic_field
  have hF := w042532 hT.1
  obtain ⟨p, e, hd, hm⟩ := lifts_and_natDegree_eq_and_monic (f := w059768 T) ((lifts_iff_coeff_lifts _).2 fun k => by
    rw [coeff_map]
    exact hF.w298752 (w925199.1 (v616541 (w455416 T) (fun g => w961592 (g : L →+* L) (w521144 g) ha) k)))
    ((minpoly.monic (Algebra.IsIntegral.isIntegral (R := v436134 T) a)).map (algebraMap (v436134 T) L))
  refine ⟨p, hm, by rw [hd, natDegree_map]; rfl, e, fun t D B hB h k => w550974 h0 hT ?_⟩
  obtain ⟨s, s1, s2, w624511⟩ := w178173 (K := v436134 T) a
  rw [map_mul, map_pow, ← coeff_map, e, s2, v957260, ← s1]
  refine w130864 _ hB s (fun r hr => ?_) k
  obtain ⟨g, rfl⟩ := w624511 r hr
  have := h.v905798 g
  rwa [map_mul, hF.v905798] at this

theorem w642883 (h0 : v019152) : w478572 := by
  intro σ L _ _ _ _ T hT a ha
  obtain ⟨p, h1, h2, h3, h4⟩ := v790030 h0 hT ha
  exact ⟨p, h1, h2, h3, fun D B hB h k => by simpa using h4 1 D B hB (by simpa using h) k⟩

theorem w030781 (h0 : v019152) (w042049 : w645496) : w836303 := by
  intro σ L _ _ _ _ T hT a D B hB
  refine ⟨fun hK h => ?_, fun p hp e h => w142950 hB hp e h, fun i m ha h => ?_⟩
  · obtain ⟨f, hf⟩ := (w042532 hT.1).w298752 (b := ⟨a, hK⟩) (w925199.1 h.1)
    exact ⟨f, hf, w550974 h0 hT (hf ▸ h)⟩
  · obtain ⟨p, h1, h2, h3, h4⟩ := v790030 h0 hT ha
    have hd : (p.map (w059768 T)).natDegree = v957260 T a := (h1.natDegree_map _).trans h2
    have := w142950 (T := T) (a := a) (D := D) (B := (2 * B) ^ v957260 T a) (one_le_pow₀ (by linarith)) (h1.map (w059768 T))
      (by rw [h3, eval_map_algebraMap, minpoly.aeval]) fun k _ => by
        have := h4 (MvPolynomial.X i ^ m) D B hB (by simpa using h) k
        rw [← pow_mul] at this
        rw [hd, coeff_map]
        exact w357067.v185148 ((w042049 σ _ _ _ i).2.1 _ this)
    rwa [hd] at this

end w810138.w250134
