module

public import P.M31701
public import P.M75602

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w633356
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : M → (∀ v, X v) → ℚ} {S : Finset V} {m₀ : M}

omit [∀ v, Fintype (X v)] in
theorem w726478 {u₀ : V} (w407711 : u₀ ∈ S) (z : ∀ v, X v × M) : w322411 S m₀ T z =
    if (∀ u ∈ S, (z u).2 = (z u₀).2) ∧ (∀ u ∉ S, (z u).2 = m₀) then T (z u₀).2 fun v => (z v).1
    else 0 := by
  rw [w322411, Finset.sum_eq_single (z u₀).2 (fun m _ hm => if_neg fun h => hm (h.1 u₀ w407711).symm)
    (by simp)]

omit [∀ v, Fintype (X v)] in
theorem w138794 (hS : S.Nonempty) (hT : T m₀ ≠ 0) : w322411 S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by
    rw [w726478 hS.choose_spec]; simpa using hx⟩

omit [Fintype V] in
theorem w484026 (F : v412880 P) (y : V → P) (hg : 0 < F.g fun v : S => y v) :
    S.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  rw [v412880.g, F.w995867 _ _ fun u => by simpa using u.2] at hg
  simp at hg

def slice (T : M → (∀ v, X v) → ℚ) (w : M → ∀ v, X v → ℝ) (c : V → ℝ) {n : ℕ} (ω : Fin n → M)
    (x : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v, ∑ i, w (ω i) v (x v i) = c v then ∏ i, T (ω i) fun v => x v i else 0

omit [Fintype M] in
theorem w157225 {n : ℕ} (ω : Fin n → M) {τ : M → ℕ} (h : ∀ m, #{i | ω i = m} = τ m) :
    ∃ e : (Σ m, Fin (τ m)) ≃ Fin n, ∀ p, ω (e p) = p.1 := by
  let f : ∀ m, Fin (τ m) ≃ {i // ω i = m} := fun m =>
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, h])).symm
  exact ⟨(Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv ω), fun p => (f p.1 p.2).2⟩

theorem w589117 (w : M → ∀ v, X v → ℝ) {n : ℕ} (ω : Fin n → M) {τ : M → ℕ}
    (h : ∀ m, #{i | ω i = m} = τ m) (σ : M → ∀ v, X v → ℕ) :
    v949032 (w127807 fun m => v804236 (fun _ a => a) (T m) (τ m) (σ m))
      (slice T w (fun v => ∑ m, ∑ l, w m v l * σ m v l) ω) := by
  obtain ⟨e, he⟩ := w157225 ω h
  refine w261423 (fun v z => ∀ m, w161023 (z m) (σ m v))
    (fun v z i => z (e.symm i).1 (e.symm i).2)
    (fun x hx => ?_) fun x hx v m => (w509279 (prod_ne_zero_iff.1 hx m (mem_univ _))).1 v
  have hω : ∀ i, ω i = (e.symm i).1 := fun i => by rw [← he, e.apply_symm_apply]
  have key : ∀ v, ∑ i, w (ω i) v (x v (e.symm i).1 (e.symm i).2) = ∑ m, ∑ l, w m v l * σ m v l :=
    fun v => by
      simp only [hω]
      exact (e.symm.sum_comp fun p => w p.1 v (x v p.1 p.2)).trans
        ((Fintype.sum_sigma _).trans (sum_congr rfl fun m _ => (hx v m).v017624 (w m v)))
  simp only [slice]
  rw [if_pos key]
  simp only [hω, w127807]
  refine Eq.trans ?_ (e.symm.prod_comp fun p : Σ m, Fin (τ m) => T p.1 fun v => x v p.1 p.2).symm
  rw [Fintype.prod_sigma]
  exact prod_congr rfl fun m _ => by rw [w033886, if_pos fun v => hx v m]; rfl

theorem w642285 (φ : w315049 V) (hS : S.Nonempty) (hT : T m₀ ≠ 0) (wt : ∀ v, X v × M → ℝ)
    (c : V → ℝ) {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] (word : W → Fin n → M)
    (w601594 : Function.Injective word) (w644953 : W)
    (h0 : slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word w644953) ≠ 0) :
    φ.val (w322411 S w644953 fun ω =>
        slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω)) + ∑ v, c v ≤
      n * φ.w167355 (w322411 S m₀ T) wt := by
  obtain ⟨u₀, w407711⟩ := hS
  have supp : ∀ z : ∀ v, (Fin n → X v) × W,
      w322411 S w644953 (fun ω => slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω)) z
        ≠ 0 →
      ∀ v, (v ∉ S → (z v).2 = w644953) ∧
        ∑ i, wt v ((z v).1 i, if v ∈ S then word (z v).2 i else m₀) = c v := by
    intro z hz
    rw [w726478 w407711] at hz
    split_ifs at hz with hc
    · simp only [slice] at hz
      split_ifs at hz with hs
      · refine fun v => ⟨hc.2 v, ?_⟩
        rw [← hs v]
        by_cases w573381 : v ∈ S <;> simp [w573381, hc.1 v]
      · exact absurd rfl hz
    · exact absurd rfl hz
  refine φ.w416846 (w138794 ⟨u₀, w407711⟩ hT) wt (w138794 (m₀ := w644953)
    (T := fun ω => slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω))
    ⟨u₀, w407711⟩ h0)
    (fun v a => (v ∉ S → a.2 = w644953) ∧ ∑ i, wt v (a.1 i, if v ∈ S then word a.2 i else m₀) = c v)
    (fun v a i => (a.1 i, if v ∈ S then word a.2 i else m₀)) (fun z hp => ?_) supp
    fun z hz => le_of_eq (sum_congr rfl fun v _ => (supp z hz v).2.symm)
  simp only [w857491, w726478 w407711, slice]
  by_cases w535100 : ∀ u ∈ S, (z u).2 = (z u₀).2
  · rw [if_pos ⟨w535100, fun v w573381 => (hp v).1 w573381⟩, if_pos fun v => ?_]
    · refine prod_congr rfl fun i _ => ?_
      rw [if_pos ⟨fun u hu => by simp [hu, w407711, w535100 u hu], fun u hu => by simp [hu]⟩]
      simp [w407711]
    · rw [← (hp v).2]
      by_cases w573381 : v ∈ S <;> simp [w573381, w535100 v]
  · rw [if_neg fun h => w535100 h.1]
    push_neg at w535100
    obtain ⟨u, hu, w713276⟩ := w535100
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (w601594.ne w713276)
    exact (prod_eq_zero (mem_univ i) (if_neg fun h => hi (by simpa [hu, w407711] using h.1 u hu))).symm

theorem w995454 (E : M → ℝ) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w644953 : Fin n → M,
      #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | w644953 i = m}} * ∏ i, E (w644953 i) ≤ B) :
    (∑ m, E m) ^ n ≤ (n + 1) ^ Fintype.card M * B := by
  let t : (Fin n → M) → M → Fin (n + 1) := fun ω m =>
    ⟨#{i | ω i = m}, Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (card_fin n))⟩
  have hp : ∀ ω : Fin n → M, ∏ i, E (ω i) = ∏ m, E m ^ #{i | ω i = m} := fun ω => by
    rw [← prod_fiberwise univ ω]
    exact prod_congr rfl fun m _ => prod_eq_pow_card fun i hi => by rw [(mem_filter.1 hi).2]
  rw [Fintype.sum_pow, ← sum_fiberwise univ t]
  calc _ ≤ ∑ w354584 : M → Fin (n + 1), B := sum_le_sum fun τ _ => ?_
    _ = _ := by simp
  by_cases w713276 : (univ.filter fun ω => t ω = τ).Nonempty
  · obtain ⟨w644953, w829183⟩ := w713276
    have hf : (univ.filter fun ω => t ω = τ) =
        univ.filter fun ω : Fin n → M => ∀ m, #{i | ω i = m} = #{i | w644953 i = m} := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, ← (mem_filter.1 w829183).2, t, funext_iff, Fin.ext_iff]
    have hc : ∀ ω ∈ ({ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | w644953 i = m}} : Finset _),
        ∏ i, E (ω i) = ∏ i, E (w644953 i) := fun ω hω => by
      rw [hp, hp w644953]
      exact prod_congr rfl fun m _ => by rw [(mem_filter.1 hω).2 m]
    rw [hf, sum_congr rfl hc, sum_const, nsmul_eq_mul]
    exact h w644953
  · rw [not_nonempty_iff_eq_empty.1 w713276, sum_empty]
    exact hB

variable (F : v412880 P)

theorem w053800 (y : V → P) (hS : S.Nonempty) (hT : ∀ m, T m ≠ 0) (wt : ∀ v, X v × M → ℝ) {n : ℕ}
    (w644953 : Fin n → M) :
    ∑ i, (w819932 F y).w167355 (T (w644953 i)) (fun v a => wt v (a, if v ∈ S then w644953 i else m₀)) +
      (F.g fun v : S => y v) * Real.log #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | w644953 i = m}} ≤
      n * (w819932 F y).w167355 (w322411 S m₀ T) wt +
        F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Fintype.card M * Real.log (n + 1) := by
  choose σ w732630 hσ using fun m => (w819932 F y).v305056 (fun _ a => a)
    (fun v a => wt v (a, if v ∈ S then m else m₀)) (hT m) #{i | w644953 i = m}
  let W := {ω : Fin n → M // ∀ m, #{i | ω i = m} = #{i | w644953 i = m}}
  let c : V → ℝ := fun v => ∑ m, ∑ l, wt v (l, if v ∈ S then m else m₀) * σ m v l
  have hR := fun ω : W =>
    w589117 (T := T) (fun m v a => wt v (a, if v ∈ S then m else m₀)) ω.1 ω.2 σ
  have hU : ∀ ω : W, slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c ω.1 ≠ 0 :=
    fun ω hω => by
    simp only [c] at hω
    choose x hx using fun m => Function.ne_iff.1 (w732630 m)
    obtain ⟨A, hA⟩ := hR ω
    exact prod_ne_zero_iff.2 (fun m _ => hx m) ((hA fun v m => x m v).trans (by simp [hω, w488702]))
  have hchain := F.v113546 _ y S hS (fun ω => ⟨hU ω, F.v163401 (hR ω) y⟩) ⟨w644953, fun _ => rfl⟩
  have w107972 := w642285 (w819932 F y) hS (hT m₀) wt c Subtype.val Subtype.val_injective
    ⟨w644953, fun _ => rfl⟩ (hU _)
  have hc : ∑ v, c v = ∑ m, w287727 (fun v a => wt v (a, if v ∈ S then m else m₀)) (σ m) := sum_comm
  have hsum := sum_le_sum fun m (_ : m ∈ univ) => (hσ m).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.log_le_log (y := n + 1)
      (by positivity) (by gcongr; exact_mod_cast (card_filter_le _ _).trans_eq (card_fin n))) (by
        positivity))
      (F.v881741 y)))
  rw [F.w127807 _ w732630] at hchain
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum
  unfold w322411 at w107972 ⊢
  rw [w237398 (fun m => (w819932 F y).w167355 (T m) fun v a => wt v (a, if v ∈ S then m else m₀)) w644953,
    Fintype.card_subtype] at *
  simp only [w250731, w649887, mul_comm (Nat.cast _)] at *
  linarith

theorem w729870 (y : V → P) (hT : ∀ m, T m ≠ 0) (hg : 0 < F.g fun v : S => y v)
    (wt : ∀ v, X v × M → ℝ) :
    (F.g fun v : S => y v) * Real.log (∑ m, Real.exp
      ((w819932 F y).w167355 (T m) (fun v a => wt v (a, if v ∈ S then m else m₀)) /
        F.g fun v : S => y v)) ≤
      (w819932 F y).w167355 (w322411 S m₀ T) wt := by
  have hS := w484026 F y hg
  set g := F.g fun v : S => y v
  set C := F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Fintype.card M
  refine w228227 (C := C + g * Fintype.card M) fun n => ?_
  have : Nonempty M := ⟨m₀⟩
  have key := w995454 (fun m => Real.exp ((w819932 F y).w167355 (T m)
    (fun v a => wt v (a, if v ∈ S then m else m₀)) / g)) n (Real.exp_pos _).le
    (B := Real.exp ((n * (w819932 F y).w167355 (w322411 S m₀ T) wt + C * Real.log (n + 1)) / g))
    fun w644953 => by
      have hc := w053800 (m₀ := m₀) F y hS hT wt w644953
      have hpos : (0 : ℝ) < #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | w644953 i = m}} := by
        exact_mod_cast card_pos.2 ⟨w644953, mem_filter.2 ⟨mem_univ _, fun _ => rfl⟩⟩
      rw [← Real.exp_sum, ← Real.exp_log hpos, ← Real.exp_add, Real.exp_le_exp, ← sum_div,
        le_div_iff₀ hg,
        add_mul, div_mul_cancel₀ _ hg.ne']
      linarith
  have h1 := Real.log_le_log (by positivity) key
  rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow,
    Real.log_exp] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hg.le
  rw [mul_add, mul_div_cancel₀ _ hg.ne'] at h2
  nlinarith

end w357961.v174784.w633356
