import P.M60317

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)
open Function

section Extend

variable {A : v746865} {d : v622112 A} {n : ℕ} {σ σ' : Type} [Fintype σ] [Fintype σ']

private theorem w582406 {f : σ → σ'} (hf : Injective f) (g : σ → ℝ≥0)
    (F : σ' → ℝ) : ∑ x, ((extend f g 0 x : ℝ≥0) : ℝ) * F x = ∑ p, (g p : ℝ) * F (f p) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun p => ?_).symm
  · simp [extend_apply' _ _ _ hx]
  · rw [hf.extend_apply]

private theorem w395761 [DecidableEq σ'] (S : w361980 d n) {f : σ → σ'} (hf : Injective
    f)
    (w : σ × Fin n → ℝ≥0) (b : σ' × Fin n → ℝ) :
    w982958.w028521 S (fun x => ((extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b =
      ∑ p, (w p : ℝ) * ∑ y, v376252 σ' n S.κ (Prod.map f id p) y * b y := by
  simp_rw [w982958.w028521, mul_assoc, ← Finset.mul_sum]
  exact w582406 (hf.prodMap injective_id) w _

private theorem w573407 [DecidableEq σ] [DecidableEq σ'] (S : w361980 d n) {f : σ → σ'}
    (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    w982958.w530450 S (extend (Prod.map f id) w 0) 0 = w982958.w530450 S w 0 := by
  simp only [w982958.w530450, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [w395761 S hf, w982958.w028521]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  simp_rw [mul_comm (v376252 σ' n S.κ _ _), w582406 (hf.prodMap injective_id),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [v376252, Prod.map_fst, Prod.map_snd, id_eq, hf.eq_iff]
  ring

end Extend

variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [Fintype ι] [DecidableEq ι] in
private theorem w144874 {σ : Type} [Fintype σ] (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) :
    K.w557612 z a = ∑ p, (a p : ℝ) * (((p.2 : ℕ) + 1) * K.level.κ * z p.1) := by
  simp only [w444176.w557612, w075803.v296260, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [Fintype ι] [DecidableEq ι] in
private theorem w567528 (h : K.w919035) {m z : ℝ} (hm : m ≤ K.Q)
    (w333658 : 0 ≤ z) (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.level.κ * z ≤ K.w014017 ^ 2 * (K.J / (K.Q : ℝ) ^ 11) := by
  have w336326 := K.level.w963999
  have hκ : K.level.κ ≤ 2 / 5 * K.w014017 ^ 2 := h.w001460.2.1.trans h.w001460.2.2
  have hQ := h.w955518
  calc m * K.level.κ * z
      ≤ K.Q * (2 / 5 * K.w014017 ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by gcongr
    _ = K.w014017 ^ 2 * ((K.Q : ℝ) ^ 1 * (K.J / (K.Q : ℝ) ^ 12)) := by ring
    _ = _ := by rw [h.w889977 K.J (a := 1) (i := 11) (j := 12) rfl]

private theorem w006654 (h : K.w919035) (hs : w554842 K dep τ) {ℓ : ℝ}
    (hℓ : K.w861225 - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : w036615 dep → ℝ≥0) (p : w536022 dep × Fin n) :
    (G.wt dep s t p : ℝ) * (((p.2 : ℕ) + 1) * K.level.κ * w719274 K dep (w766202 K dep τ p.1)) ≤
      ℓ * ((G.wt dep s t p : ℝ) * ∑ y, v376252 (w028244 K dep) n K.level.κ
          (Prod.map (w766202 K dep τ) id p) y * (w507064 K dep τ y : ℝ)) +
        (G.wt dep s t p : ℝ) * (K.w014017 ^ 2 * (K.J / (K.Q : ℝ) ^ 11)) := by
  obtain ⟨⟨β, b⟩, j⟩ := p
  set S := ∑ y, v376252 (w028244 K dep) n K.level.κ
    (Prod.map (w766202 K dep τ) id ((β, b), j)) y * (w507064 K dep τ y : ℝ)
  have hκ := K.level.w963999
  have w513829 := h.w705503.le
  have w156420 : ∀ x y, 0 ≤ v376252 (w028244 K dep) n K.level.κ x y := fun x y => by
    unfold v376252; split_ifs <;> positivity
  have hS : 0 ≤ S := Finset.sum_nonneg fun y _ => mul_nonneg (w156420 _ _) (w507064 K dep τ y).2
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.w861225 :=
    div_le_div_of_nonneg_left w513829 (h.w108856 13) (h.w360916 (by norm_num))
  have w122429 : 0 ≤ ℓ := by linarith
  by_cases hj : (j : ℕ) = G.w036615.v879376 β
  swap
  · simp [G.wt, hj]
  suffices key : (((j : ℕ) : ℝ) + 1) * K.level.κ * w719274 K dep (w766202 K dep τ (β, b)) ≤
      ℓ * S + K.w014017 ^ 2 * (K.J / (K.Q : ℝ) ^ 11) by
    exact (mul_le_mul_of_nonneg_left key (G.wt dep s t ((β, b), j)).coe_nonneg).trans_eq (by ring)
  have hm : ((j : ℕ) : ℝ) + 1 ≤ K.Q := le_trans (by exact_mod_cast j.isLt) h.w553468
  obtain ⟨w966046, hP0, w940141, w547309, hW⟩ := h.w169921
  cases b with
  | true =>
    have hc := w567528 h hm w966046 (by linarith)
    exact le_add_of_nonneg_of_le (mul_nonneg w122429 hS) hc
  | false =>
    obtain ⟨-, hr, -⟩ := w614258 hs (G.w036615.v153197 β)
    have hr' : (w183528 K τ (G.w036615.v153197 β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hr
    set r : ℝ := (w183528 K τ (G.w036615.v153197 β) : ℝ)
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have w220495 : (((j : ℕ) : ℝ) + 1) * K.level.κ * r ≤ S := by
      refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun y _ => mul_nonneg (w156420 _ y)
        (w507064 K dep τ y).2) (Finset.mem_univ (w766202 K dep τ (β, false), j)))
      simp [w368437 hs, v376252, w646265, hj, r]
    have hz : K.w070873 + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have w367731 : r ≤ 2 * (K.Q : ℝ) ^ 13 := by
        linarith [h.w429866 13]
      have w212397 : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 47) := by
        rw [← h.w889977 K.J (a := 13) (i := 47) (j := 60) rfl, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right w367731 (div_nonneg w513829 (h.w108856 60).le)
      linarith [h.w402796 w513829 (i := 12) (j := 47) (by norm_num)]
    have w046760 : 0 ≤ K.w070873 := by linarith [div_nonneg w513829 (h.w108856 12).le]
    have hc := w567528 h hm (by positivity) hz
    have w430772 := mul_le_mul hℓ w220495 (by positivity) w122429
    rw [show w719274 K dep (w766202 K dep τ (β, false)) = K.w070873 + r * K.w861225 from
      w197139 β hr]
    nlinarith

theorem w564934 (h : K.w919035) (hs : w554842 K dep τ) (N : ℕ)
    (s t : w036615 dep → ℝ≥0) (ℓ : ℝ) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hℓ : K.w861225 - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) :
    ∃ a : w028244 K dep × Fin n → ℝ≥0,
      (∀ α j, a (w766202 K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧
      (∀ x, x.1 ∉ Set.range (w766202 K dep τ) → a x = 0) ∧
      w982958.w530450 K.level a 0 ≤ N * (K.Q * K.w014017) ∧
      N * (K.w557612 (w719274 K dep ∘ w766202 K dep τ) (G.wt dep s t) -
          2 * K.w717789 10 * K.w014017 * K.J) ≤
        ℓ * w982958.w028521 K.level
            (fun x => (a x : ℝ)) fun x => (w507064 K dep τ x : ℝ) := by
  have hf := w779453 hs
  obtain ⟨hgd, hsum⟩ := w255425 h hs N s t hst
  refine ⟨extend (Prod.map (w766202 K dep τ) id) ((N : ℝ≥0) • G.wt dep s t)
    (0 : w028244 K dep × Fin n → ℝ≥0),
    fun α j => (hf.prodMap injective_id).extend_apply _ _ (α, j),
    fun x hx => extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p.1, congrArg Prod.fst hp⟩, ?_, ?_⟩
  · rw [w573407 K.level hf]
    refine hgd.trans (mul_le_mul_of_nonneg_left ?_ N.cast_nonneg)
    nlinarith [mul_pos h.w955518 h.w355061]
  · rw [w395761 K.level hf, w144874]
    have hc : K.w014017 ^ 2 * (K.J / (K.Q : ℝ) ^ 11) * (2 * K.Q) =
        2 * K.w717789 10 * K.w014017 * K.J := by
      have := h.w955518.ne'
      rw [K.w057680]
      field_simp
    have hle := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => w006654 h hs hℓ s t p
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hle
    have w749115 := mul_le_mul_of_nonneg_left hsum (by have := h.w705503; positivity :
      0 ≤ K.w014017 ^ 2 * (K.J / (K.Q : ℝ) ^ 11))
    rw [← hc]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, comp_apply,
      mul_assoc, ← Finset.mul_sum] at hle ⊢
    nlinarith [mul_le_mul_of_nonneg_left hle N.cast_nonneg,
      mul_le_mul_of_nonneg_left w749115 N.cast_nonneg]

end w403962.w816080
