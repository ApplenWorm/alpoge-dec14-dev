module

public import P.M90368
public import P.M81457

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N T : Finset (OnePoint K)} {z z' : OnePoint K → w559729 M} {n n' : ℝ} {w w' : w250134 p M}

structure w435863 (N : Finset (OnePoint K)) (z : OnePoint K → w559729 M) (n : ℝ) : Prop where
  w224517 : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → w560912.w880964 (z a) (z b)
  norm : ∀ a ∈ N, w225675 (z a) = n
omit [Infinite K] in
theorem w435863.mono (h : w435863 N z n) (hT : T ⊆ N) : w435863 T z n :=
  ⟨fun a ha b hb hab => h.w224517 a (hT ha) b (hT hb) hab, fun a ha => h.norm a (hT ha)⟩

omit [Infinite K] in
private theorem w473669 (h : w435863 N z n) (hN : N.Nonempty) : 0 ≤ n := by
  obtain ⟨a, ha⟩ := hN
  exact h.norm a ha ▸ w603083 _

private theorem w047160 (ξ : w250134 p M) : w628217.w943908 N z ξ = ∑ v ∈ N, w628217.v748064 v (z v) ξ - ξ.v201174 := rfl

theorem w906791 {a b : OnePoint K} (hab : a ≠ b) {x y : w559729 M} (h : w560912.w880964 x y)
    {ξ : w250134 p M} (hξ : ξ.w106031) : w628217.v748064 a x ξ + w628217.v748064 b y ξ ≤ ξ.v201174 := by
  have key := w145365 p hab x y hξ
  have h0 : w628217.w220534 (w143928.v254319 K p) (0 : w559729 M) = 0 := by
    rw [← w196176, ← w628217.w528274 _ OnePoint.infty, w628217.w714518, w986523]
  rw [show x ⊞₂ y = 0 from h, h0, w087532] at key
  linarith

theorem w169963 (s : OnePoint K) (x : w559729 M) (ξ : w250134 p M) : w628217.v748064 s x ξ ≤ w225675 x * w225675 ξ :=
  (w628217.w863831 ξ s x).trans <| (le_abs_self _).trans <|
    (w248048 x (ξ.v892529 s)).trans_eq (by rw [w628217.w528274])

theorem w503833 (a : ℝ≥0) (ξ : w250134 p M) : w628217.v201174 (a • ξ) = a * ξ.v201174 := by
  unfold w628217.v201174
  rw [w628217.w366098, ENNReal.toReal_mul, ENNReal.coe_toReal]

private theorem w435863.w083935 (h : w435863 N z n) {v} (w573381 : v ∈ N) (ξ : w250134 p M) :
    w628217.v748064 v (z v) ξ ≤ n * w225675 ξ := h.norm v w573381 ▸ w169963 v (z v) ξ

open Classical in
private theorem w435863.v812981 (h : w435863 N z n) {a b} (ha : a ∈ N) (hb : b ∈ N) (hab : a ≠ b) :
    w225675 (v090231 p N z) ^ 2 + ∑ v ∈ (N.erase a).erase b, (n * w225675 (v090231 p N z) -
      w628217.v748064 v (z v) (v090231 p N z)) ≤ (N.card - 2) * n * w225675 (v090231 p N z) ∧
    ∀ v ∈ (N.erase a).erase b, 0 ≤ n * w225675 (v090231 p N z) - w628217.v748064 v (z v) (v090231 p N z) := by
  have H := w518792 p N z
  have hb' : b ∈ N.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have h1 := Finset.add_sum_erase N (fun v => w628217.v748064 v (z v) (v090231 p N z)) ha
  have h2 := Finset.add_sum_erase (N.erase a) (fun v => w628217.v748064 v (z v) (v090231 p N z)) hb'
  have h3 := w906791 hab (h.w224517 a ha b hb hab) H.fin
  have heq := H.eq
  refine ⟨?_, fun v w573381 => sub_nonneg.2 (h.w083935 (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_erase w573381)) _)⟩
  rw [w047160] at heq
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hb',
    Finset.card_erase_of_mem ha]
  push_cast [Nat.sub_sub, Nat.cast_sub (Finset.one_lt_card.2 ⟨a, ha, b, hb, hab⟩)]
  linarith

theorem w435863.w791524 (h : w435863 N z n) (h2 : 2 ≤ N.card) :
    w225675 (v090231 p N z) ≤ (N.card - 2) * n := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
  have hn := w473669 h ⟨a, ha⟩
  have := h.v812981 ha hb hab
  have := Finset.sum_nonneg this.2
  have hk : (2 : ℝ) ≤ N.card := by exact_mod_cast h2
  by_contra! hc
  nlinarith [mul_lt_mul_of_pos_right hc (lt_of_le_of_lt (mul_nonneg (by linarith) hn) hc)]

structure w470615 (N : Finset (OnePoint K)) (z : OnePoint K → w559729 M) (n : ℝ) (w : w250134 p M) :
    Prop where
  fin : w.w106031
  norm : w225675 w = n
  con : ∀ v ∈ N, w628217.v748064 v (z v) w = n ^ 2
  dg : w.v201174 = 2 * n ^ 2
theorem w470615.mono (h : w470615 N z n w) (hT : T ⊆ N) : w470615 T z n w :=
  ⟨h.fin, h.norm, fun v w573381 => h.con v (hT w573381), h.dg⟩

theorem w470615.v957260 (h : w470615 N z n w) : w628217.w943908 N z w = (N.card - 2) * n ^ 2 := by
  rw [w047160, Finset.sum_congr rfl h.con, Finset.sum_const, nsmul_eq_mul, h.dg]
  ring

theorem w470615.v892529 (h : w470615 N z n w) {v} (w573381 : v ∈ N) (hn : w225675 (z v) = n) :
    w.v892529 v = z v := by
  have h1 : n ^ 2 ≤ w530770 (z v) (w.v892529 v) := h.con v w573381 ▸ w628217.w863831 w v (z v)
  have hd := v758105 (w.v892529 v) (z v)
  rw [w628217.w528274, h.norm, hn, w044525] at hd
  exact dist_le_zero.1 (by nlinarith)

private theorem w740212 {k : ℕ} (h2 : 2 ≤ k) : (((k - 2 : ℕ) : ℝ≥0) : ℝ) = k - 2 := by
  rw [NNReal.coe_natCast, Nat.cast_sub h2]
  norm_num

private theorem w435863.w821795 (h : w435863 N z n) (h3 : 3 ≤ N.card)
    (hS : w225675 (v090231 p N z) = (N.card - 2) * n) {v} (w573381 : v ∈ N) :
    w628217.v748064 v (z v) (v090231 p N z) = n * w225675 (v090231 p N z) := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Finset.one_lt_card.1 (by rw [Finset.card_erase_of_mem w573381]; omega : 1 < (N.erase v).card)
  have w674706 : v ∈ (N.erase a).erase b := Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hb).symm,
    Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase ha).symm, w573381⟩⟩
  obtain ⟨h1, h2⟩ := h.v812981 (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab
  have e : w225675 (v090231 p N z) ^ 2 = (N.card - 2) * n * w225675 (v090231 p N z) := by rw [hS]; ring
  have := (Finset.sum_eq_zero_iff_of_nonneg h2).1 (by linarith [Finset.sum_nonneg h2]) v w674706
  linarith

theorem w435863.w686374 (h : w435863 N z n) (h3 : 3 ≤ N.card)
    (hS : (N.card - 2) * n ≤ w225675 (v090231 p N z)) : ∃ w : w250134 p M, w470615 N z n w := by
  have H := w518792 p N z
  have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
  have hnorm := le_antisymm (h.w791524 (by omega)) hS
  have w375690 : (v090231 p N z).v201174 = 2 * (n * w225675 (v090231 p N z)) := by
    have heq := H.eq
    rw [w047160, Finset.sum_congr rfl fun v w573381 => h.w821795 h3 hnorm w573381, Finset.sum_const,
      nsmul_eq_mul, hnorm] at heq
    rw [hnorm]
    nlinarith
  have hc : (N.card : ℝ) - 2 ≠ 0 := by linarith
  refine ⟨((N.card - 2 : ℕ) : ℝ≥0)⁻¹ • v090231 p N z, H.fin.smul _, ?_, fun v w573381 => ?_, ?_⟩
  on_goal 1 => rw [w889675]
  on_goal 2 => rw [w628217.w148742, h.w821795 h3 hnorm w573381]
  on_goal 3 => rw [w503833, w375690]
  all_goals rw [hnorm, NNReal.coe_inv, w740212 (by omega)]; field_simp

theorem w588111 {ξ : w250134 p M} (hξ : ξ.w106031) (c : ℝ≥0) {r : ℝ} (h₁ : w225675 ξ ^ 2 ≤ r)
    (h₂ : c * r ≤ w628217.w943908 N z ξ) : c ^ 2 * r ≤ w225675 (v090231 p N z) ^ 2 := by
  have H := (w518792 p N z).w822533 (hξ.smul c)
  rw [w628217.w443476, w889675] at H
  nlinarith [sq_nonneg (dist (c • ξ) (v090231 p N z)), mul_le_mul_of_nonneg_left h₂ c.2,
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg (c : ℝ))]

theorem w470615.w457472 (hw : w470615 N z n w) (h : w435863 N z n) (h2 : 2 ≤ N.card) :
    v090231 p N z = ((N.card - 2 : ℕ) : ℝ≥0) • w := by
  refine ((w518792 p N z).v561332 (hw.fin.smul _) ?_).symm
  rw [w628217.w443476, w889675, hw.v957260, hw.norm, w740212 h2]
  nlinarith [pow_le_pow_left₀ (w603083 _) (h.w791524 h2) 2]

theorem w470615.w617739 (hw : w470615 N z n w) {v} (w573381 : v ∈ N) (hn : w225675 (z v) = n) (h0 : 0 < n)
    {θ : ℝ≥0} (hθ : θ ≤ 1) (η : w250134 p M) :
    (1 - θ) * w530770 w η ≤ w628217.v748064 v (z v) η - w628217.v748064 v (θ • z v) η := by
  have w425588 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hdist : dist (θ • z v) (z v) = (1 - θ) * n := by
    have hd := v758105 (θ • z v) (z v)
    rw [w889675, hn, w126598, w206583, hn] at hd
    exact (pow_left_inj₀ dist_nonneg (by nlinarith [θ.2]) two_ne_zero).1 (by rw [hd]; ring)
  have w740289 : w628217.v748064 v (θ • z v) w ≤ θ * n ^ 2 := (w628217.w863831 w v _).trans_eq <| by
    rw [hw.v892529 w573381 hn, w126598, w206583, hn]
  have w815496 := w628217.w743235 (ξ := w) (η := η) (s := v) (z := θ • z v) (z' := z v) (by
    rw [hdist, hw.norm, hw.con v w573381]
    nlinarith)
  rw [hdist, hw.norm] at w815496
  exact le_of_mul_le_mul_left (by linarith) h0

theorem w470615.w491569 (hw : w470615 N z n w) (h : w435863 N z n) (h2 : 2 ≤ N.card)
    (h0 : 0 < n) {θ : ℝ≥0} (hθ : θ ≤ 1) {η : w250134 p M} (hη : η.w106031) :
    w628217.w943908 N (fun v => θ • z v) η ≤ (N.card * θ - 2) * w530770 w η := by
  have hle := (w518792 p N z).le η hη
  rw [hw.w457472 h h2, w659468, w740212 h2, w044525] at hle
  have hsum := Finset.sum_le_sum fun v (w573381 : v ∈ N) => hw.w617739 w573381 (h.norm v w573381) h0 hθ η
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  rw [w047160] at hle ⊢
  nlinarith

theorem w435863.w478051 (h : w435863 N z n) (h3 : 3 ≤ N.card)
    (hS : (N.card - 2) * n ≤ w225675 (v090231 p N z)) {θ : ℝ≥0} (hθ : (N.card : ℝ) * θ = 2) :
    w225675 (v090231 p N fun v => θ • z v) = 0 := by
  have H := w518792 p N fun v => θ • z v
  have w795580 : w628217.w943908 N (fun v => θ • z v) (v090231 p N fun v => θ • z v) ≤ 0 := by
    rcases (w473669 h (Finset.card_pos.1 (by omega))).lt_or_eq with hpos | w579418
    · obtain ⟨w, hw⟩ := h.w686374 h3 hS
      have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
      have := hw.w491569 h (by omega) hpos (θ := θ)
        (by rw [← NNReal.coe_le_coe]; push_cast; nlinarith [θ.2]) H.fin
      rwa [hθ, sub_self, zero_mul] at this
    · rw [w047160, sub_nonpos]
      exact (Finset.sum_nonpos fun v w573381 => by
        simpa [w889675, h.norm v w573381, ← w579418] using
          w169963 v (θ • z v) (v090231 p N fun v => θ • z v)).trans
        ENNReal.toReal_nonneg
  rw [H.eq] at w795580
  nlinarith [w603083 (v090231 p N fun v => θ • z v)]

theorem w470615.w875639 (hw : w470615 N z n w) (h : w435863 N z n) (h3 : 3 ≤ N.card)
    {y : w559729 M} (hy : 0 ≤ ∑ v ∈ N, w530770 (z v) y) : 0 ≤ w530770 (w628217.w220534 _ y) w := by
  have hle := (w518792 p N z).le (w628217.w220534 (w143928.v254319 K p) y) (by simp [w628217.w106031, w628217.w060490])
  rw [w628217.w915378, hw.w457472 h (by omega), w659468, w740212 (by omega)] at hle
  have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
  nlinarith

private theorem w470615.w198965 (hw : w470615 N z n w) (h : w435863 N z n) (h3 : 3 ≤ N.card)
    (h0 : ∀ a ∈ N, ∀ b ∈ N, w530770 (z a) (z' b) = 0) :
    (N.card - 2) * n ^ 2 ≤ w628217.w943908 N (fun v => z v ⊞₂ z' v) w := by
  have hsum : ∑ v ∈ N, n ^ 2 ≤ ∑ v ∈ N, w628217.v748064 v (z v ⊞₂ z' v) w :=
    Finset.sum_le_sum fun v w573381 => by
      linarith [hw.con v w573381, w628217.w935685 (ξ := w) (s := v) (z := z v) (z' := z' v),
        hw.w875639 h h3 (Finset.sum_eq_zero fun a ha => h0 a ha v w573381).ge]
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  rw [w047160, hw.dg]
  linarith

theorem w470615.w680606 (hw : w470615 N z n w) (hw' : w470615 N z' n' w') (h : w435863 N z n)
    (h' : w435863 N z' n') (h3 : 3 ≤ N.card) (h0 : ∀ a ∈ N, ∀ b ∈ N, w530770 (z a) (z' b) = 0) :
    ((N.card : ℝ) - 2) ^ 2 * (n ^ 2 + n' ^ 2) ≤ w225675 (v090231 p N fun v => z v ⊞₂ z' v) ^ 2 := by
  obtain ⟨a, ha⟩ : N.Nonempty := Finset.card_pos.1 (by omega)
  have hd := hw.w198965 h h3 h0
  have hd' := hw'.w198965 (z' := z) h' h3 fun a ha b hb =>
    (w044525 _ _).trans (h0 b hb a ha)
  simp only [w661912 (z' _)] at hd'
  have hsup := w628217.w661804 N (fun v => z v ⊞₂ z' v) hw.fin hw'.fin
  have hip : w530770 w w' ≤ 0 := by
    have := w628217.w024730 w w' a
    rwa [hw.v892529 ha (h.norm a ha), hw'.v892529 ha (h'.norm a ha), h0 a ha a ha] at this
  have hnorm : w225675 (w ⊞₂ w') ^ 2 ≤ n ^ 2 + n' ^ 2 := by
    rw [w909958, hw.norm, hw'.norm]
    linarith
  have key := w588111 (hw.fin.box hw'.fin) ((N.card - 2 : ℕ) : ℝ≥0) hnorm
    (by rw [w740212 (by omega)]; linarith)
  rwa [w740212 (by omega)] at key

end w357961.w080701
