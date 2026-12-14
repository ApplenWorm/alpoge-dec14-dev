module

public import P.M90368
public import P.M81457

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N T : Finset (OnePoint K)} {z z' : OnePoint K → w559729 M} {n n' : ℝ} {w w' : w250134 p M}

structure w435863 (N : Finset (OnePoint K)) (z : OnePoint K → w559729 M) (n : ℝ) : Prop where
  w224517 : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → w560912.w880964 (z a) (z b)
  norm : ∀ a ∈ N, w225675 (z a) = n
omit [Infinite K] in
theorem w435863.mono (h : w435863 N z n) (hT : T ⊆ N) : w435863 T z n :=
  ⟨fun a ha b hb => h.w224517 a (hT ha) b (hT hb), fun a ha => h.norm a (hT ha)⟩

theorem w435863.w791524 (h : w435863 N z n) (h2 : 2 ≤ N.card) : w225675 (v090231 p N z) ≤ (N.card - 2) * n := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card from h2)
  have sub : ({a, b} : Finset (OnePoint K)) ⊆ N := by simp [Finset.insert_subset_iff, ha, hb]
  set u : OnePoint K → w559729 M := fun v => if v ∈ ({a, b} : Finset (OnePoint K)) then z v else 0 with hu
  have zero : w926984 p N u a = 0 := by
    rw [w144377 p u a sub fun v _ w573381 => ite_eq_right w573381, w357515 p u a hab]
    simpa [hu, w560912.w880964] using h.w224517 a ha b hb hab
  have w994276 := w228926 p N z u a
  rw [zero, ← Finset.sum_sdiff sub] at w994276
  have h₁ : ∑ v ∈ N \ {a, b}, dist (z v) (u v) = (N.card - 2) * n := by
    rw [Finset.sum_congr rfl (g := fun _ => n) fun v w573381 => ?_, Finset.sum_const, Finset.card_sdiff_of_subset sub,
      Finset.card_pair hab, nsmul_eq_mul, Nat.cast_sub h2, Nat.cast_ofNat]
    rw [Finset.mem_sdiff] at w573381
    rw [hu]
    exact (congrArg (dist (z v)) (ite_eq_right w573381.2)).trans (h.norm v w573381.1)
  have h₂ : ∑ v ∈ ({a, b} : Finset (OnePoint K)), dist (z v) (u v) = 0 :=
    Finset.sum_eq_zero fun v w573381 => dist_eq_zero.2 (ite_eq_left w573381).symm
  rw [w722065 p N z a]
  change dist _ _ ≤ _
  linarith

theorem w906791 {a b : OnePoint K} (hab : a ≠ b) {x y : w559729 M} (h : w560912.w880964 x y) {ξ : w250134 p M}
    (hξ : ξ.w106031) : w628217.v748064 a x ξ + w628217.v748064 b y ξ ≤ ξ.v201174 := by
  have h₁ := w145365 p hab x y hξ
  have h₀ : w628217.w220534 (w143928.v254319 K p) (0 : w559729 M) = 0 := by
    simpa using w628217.w591086 (Λ := w143928.v254319 K p) (0 : w559729 M) 0
  rw [show x ⊞₂ y = 0 from h, h₀, w087532] at h₁
  linarith

theorem w169963 (s : OnePoint K) (x : w559729 M) (ξ : w250134 p M) : w628217.v748064 s x ξ ≤ w225675 x * w225675 ξ :=
  (w628217.w863831 ξ s x).trans ((le_abs_self _).trans (w628217.w528274 ξ s ▸ w248048 _ _))

theorem w503833 (a : ℝ≥0) (ξ : w250134 p M) : w628217.v201174 (a • ξ) = a * ξ.v201174 := by
  rw [w628217.v201174, w628217.w366098, ENNReal.toReal_mul, ENNReal.coe_toReal, w628217.v201174]

structure w470615 (N : Finset (OnePoint K)) (z : OnePoint K → w559729 M) (n : ℝ) (w : w250134 p M) : Prop where
  fin : w.w106031
  norm : w225675 w = n
  con : ∀ v ∈ N, w628217.v748064 v (z v) w = n ^ 2
  dg : w.v201174 = 2 * n ^ 2
theorem w470615.mono (h : w470615 N z n w) (hT : T ⊆ N) : w470615 T z n w :=
  ⟨h.fin, h.norm, fun v w573381 => h.con v (hT w573381), h.dg⟩
theorem w470615.v957260 (h : w470615 N z n w) : w628217.w943908 N z w = (N.card - 2) * n ^ 2 := by
  rw [w628217.w943908, Finset.sum_congr rfl h.con, Finset.sum_const, nsmul_eq_mul, h.dg]
  ring
theorem w470615.v892529 (h : w470615 N z n w) {v} (w573381 : v ∈ N) (hn : w225675 (z v) = n) : w.v892529 v = z v := by
  have h₁ := w628217.w863831 w v (z v)
  have h₂ := v758105 (z v) (w.v892529 v)
  rw [h.con v w573381] at h₁
  rw [w628217.w528274, hn, h.norm] at h₂
  exact (dist_le_zero.1 (by nlinarith [dist_nonneg (x := z v) (y := w.v892529 v)])).symm

private theorem w435863.w821795 (h : w435863 N z n) (h3 : 3 ≤ N.card) (hS : w225675 (v090231 p N z) = (N.card - 2) * n)
    {v} (w573381 : v ∈ N) : w628217.v748064 v (z v) (v090231 p N z) = n * w225675 (v090231 p N z) := by
  classical
  have H := w518792 p N z
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < (N.erase v).card by
    rw [Finset.card_erase_of_mem w573381]; omega)
  have haN := Finset.mem_of_mem_erase ha
  have w369194 := Finset.mem_of_mem_erase hb
  have sub : ({a, b} : Finset (OnePoint K)) ⊆ N := by simp [Finset.insert_subset_iff, haN, w369194]
  have le : ∀ u ∈ N \ {a, b}, w628217.v748064 u (z u) (v090231 p N z) ≤ n * w225675 (v090231 p N z) := fun u hu =>
    h.norm u (Finset.mem_sdiff.1 hu).1 ▸ w169963 u (z u) _
  have pair := w906791 hab (h.w224517 a haN b w369194 hab) H.fin
  have eq := H.eq
  rw [w628217.w943908, ← Finset.sum_sdiff sub, Finset.sum_pair hab] at eq
  have card : ((N \ {a, b}).card : ℝ) = N.card - 2 := by
    rw [Finset.card_sdiff_of_subset sub, Finset.card_pair hab, Nat.cast_sub (by omega), Nat.cast_ofNat]
  refine (Finset.sum_eq_sum_iff_of_le le).1 (le_antisymm (Finset.sum_le_sum le) ?_) v ?_
  · rw [Finset.sum_const, nsmul_eq_mul, card, ← mul_assoc, ← hS]
    nlinarith
  · simp [w573381, (Finset.ne_of_mem_erase ha).symm, (Finset.ne_of_mem_erase hb).symm]

theorem w435863.w686374 (h : w435863 N z n) (h3 : 3 ≤ N.card) (hS : (N.card - 2) * n ≤ w225675 (v090231 p N z)) :
    ∃ w : w250134 p M, w470615 N z n w := by
  have H := w518792 p N z
  have w459056 := le_antisymm (h.w791524 (p := p) (by omega)) hS
  have pos : (0 : ℝ) < N.card - 2 := by
    have : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
    linarith
  have con := fun v w573381 => h.w821795 h3 w459056 (v := v) w573381
  have dg : (v090231 p N z).v201174 = 2 * n * w225675 (v090231 p N z) := by
    have eq := H.eq
    rw [w628217.w943908, Finset.sum_congr rfl con, Finset.sum_const, nsmul_eq_mul, w459056] at eq
    rw [w459056]
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = ((N.card : ℝ) - 2)⁻¹ := ⟨⟨_, inv_nonneg.2 pos.le⟩, rfl⟩
  refine ⟨c • v090231 p N z, H.fin.smul c, ?_, fun v w573381 => ?_, ?_⟩
  · rw [w889675, w459056, hc]; field_simp
  · rw [w628217.w148742, con v w573381, w459056, hc]; field_simp
  · rw [w503833, dg, w459056, hc]; field_simp

theorem w588111 {ξ : w250134 p M} (hξ : ξ.w106031) (c : ℝ≥0) {r : ℝ} (h₁ : w225675 ξ ^ 2 ≤ r)
    (h₂ : c * r ≤ w628217.w943908 N z ξ) : c ^ 2 * r ≤ w225675 (v090231 p N z) ^ 2 := by
  have h := (w518792 p N z).w822533 (hξ.smul c)
  rw [w628217.w443476, w889675] at h
  nlinarith [mul_le_mul_of_nonneg_left h₂ c.2, mul_le_mul_of_nonneg_left h₁ (sq_nonneg (c : ℝ)),
    sq_nonneg (dist (c • ξ) (v090231 p N z))]

theorem w470615.w457472 (hw : w470615 N z n w) (h : w435863 N z n) (h2 : 2 ≤ N.card) :
    v090231 p N z = ((N.card - 2 : ℕ) : ℝ≥0) • w := by
  have hc : (((N.card - 2 : ℕ) : ℝ≥0) : ℝ) = N.card - 2 := by rw [NNReal.coe_natCast, Nat.cast_sub h2, Nat.cast_ofNat]
  refine ((w518792 p N z).v561332 (hw.fin.smul _) ?_).symm
  rw [w628217.w443476, w889675, hc, hw.v957260, hw.norm]
  nlinarith [h.w791524 (p := p) h2, w603083 (v090231 p N z)]

theorem w470615.w617739 (hw : w470615 N z n w) {v} (w573381 : v ∈ N) (hn : w225675 (z v) = n) (h0 : 0 < n) {θ : ℝ≥0}
    (hθ : θ ≤ 1) (η : w250134 p M) : (1 - θ) * w530770 w η ≤ w628217.v748064 v (z v) η - w628217.v748064 v (θ • z v) η := by
  have w425588 : (θ : ℝ) ≤ 1 := hθ
  have hd : dist (θ • z v) (z v) = (1 - θ) * n := by
    have := w373261 θ 1 (z v)
    rwa [one_smul, NNReal.coe_one, abs_sub_comm, abs_of_nonneg (by linarith), ← w225675, hn] at this
  have h₁ := w169963 v (θ • z v) w
  rw [w889675, hn, hw.norm] at h₁
  have h₂ := w628217.w743235 w η v (θ • z v) (z v) (by rw [hd, hw.norm, hw.con v w573381]; linarith)
  rw [hd, hw.norm] at h₂
  exact le_of_mul_le_mul_left (by linarith) h0

theorem w470615.w491569 (hw : w470615 N z n w) (h : w435863 N z n) (h2 : 2 ≤ N.card) (h0 : 0 < n) {θ : ℝ≥0}
    (hθ : θ ≤ 1) {η : w250134 p M} (hη : η.w106031) :
    w628217.w943908 N (fun v => θ • z v) η ≤ (N.card * θ - 2) * w530770 w η := by
  have h₁ := (w518792 p N z).le η hη
  rw [hw.w457472 h h2, w659468, NNReal.coe_natCast, Nat.cast_sub h2, Nat.cast_ofNat, w044525] at h₁
  have h₂ := Finset.sum_le_sum fun v w573381 => hw.w617739 w573381 (h.norm v w573381) h0 hθ η
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib] at h₂
  rw [w628217.w943908] at h₁ ⊢
  linarith

theorem w435863.w478051 (h : w435863 N z n) (h3 : 3 ≤ N.card) (hS : (N.card - 2) * n ≤ w225675 (v090231 p N z))
    {θ : ℝ≥0} (hθ : (N.card : ℝ) * θ = 2) : w225675 (v090231 p N fun v => θ • z v) = 0 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  rcases (h.norm a ha ▸ w603083 (z a) : 0 ≤ n).eq_or_lt with h0 | h0
  · refine le_antisymm ?_ (w603083 _)
    rw [w722065 p N _ a]
    refine (w575052 p N _ a).trans (Finset.sum_eq_zero fun v w573381 => ?_).le
    rw [w889675, h.norm v w573381, ← h0, mul_zero]
  obtain ⟨w, hw⟩ := h.w686374 h3 hS
  have w663229 : θ ≤ 1 := by
    have : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
    have : (θ : ℝ) ≤ 1 := by nlinarith [θ.2]
    exact_mod_cast this
  have H := w518792 p N fun v => θ • z v
  have h₁ := hw.w491569 h (by omega) h0 w663229 H.fin
  rw [H.eq, hθ, sub_self, zero_mul] at h₁
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _))

theorem w470615.w875639 (hw : w470615 N z n w) (h : w435863 N z n) (h3 : 3 ≤ N.card) {y : w559729 M}
    (hy : 0 ≤ ∑ v ∈ N, w530770 (z v) y) : 0 ≤ w530770 (w628217.w220534 _ y) w := by
  have h₁ := (w518792 p N z).le (w628217.w220534 _ y) (by rw [w628217.w106031, w628217.w060490]; exact ENNReal.zero_ne_top)
  rw [w628217.w915378, hw.w457472 h (by omega), w659468] at h₁
  have pos : (0 : ℝ) < ((N.card - 2 : ℕ) : ℝ≥0) := by
    rw [NNReal.coe_natCast]; exact Nat.cast_pos.2 (by omega)
  exact nonneg_of_mul_nonneg_right (hy.trans h₁) pos

private theorem w470615.w198965 (hw : w470615 N z n w) (h : w435863 N z n) (h3 : 3 ≤ N.card)
    (h0 : ∀ a ∈ N, ∀ b ∈ N, w530770 (z a) (z' b) = 0) :
    (N.card - 2) * n ^ 2 ≤ w628217.w943908 N (fun v => z v ⊞₂ z' v) w := by
  rw [← hw.v957260, w628217.w943908, w628217.w943908]
  refine sub_le_sub_right (Finset.sum_le_sum fun v w573381 => ?_) _
  have h₁ := hw.w875639 h h3 (y := z' v) (Finset.sum_eq_zero fun a ha => h0 a ha v w573381).ge
  linarith [w628217.w935685 w v (z v) (z' v)]

theorem w470615.w680606 (hw : w470615 N z n w) (hw' : w470615 N z' n' w') (h : w435863 N z n) (h' : w435863 N z' n')
    (h3 : 3 ≤ N.card) (h0 : ∀ a ∈ N, ∀ b ∈ N, w530770 (z a) (z' b) = 0) :
    ((N.card : ℝ) - 2) ^ 2 * (n ^ 2 + n' ^ 2) ≤ w225675 (v090231 p N fun v => z v ⊞₂ z' v) ^ 2 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  have hc : (((N.card - 2 : ℕ) : ℝ≥0) : ℝ) = N.card - 2 := by
    rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [← hc]
  refine w588111 (hw.fin.box hw'.fin) _ ?_ ?_
  · have h₁ := w628217.w024730 w w' a
    rw [hw.v892529 ha (h.norm a ha), hw'.v892529 ha (h'.norm a ha), h0 a ha a ha] at h₁
    rw [w909958, hw.norm, hw'.norm]
    linarith
  · have h₁ := hw.w198965 h h3 h0
    have h₂ := hw'.w198965 h' h3 fun a ha b hb => (w044525 _ _).trans (h0 b hb a ha)
    simp only [w661912 (z' _)] at h₂
    rw [hc]
    linarith [w628217.w661804 N (fun v => z v ⊞₂ z' v) hw.fin hw'.fin]

end w357961.w080701
