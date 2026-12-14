import P.M89658
import P.M40766

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w439130.E.w816080 (w544844 v987712)
open w439130.E (v936915 w932892 w060389)
open w357961 w357961.w075803 w903466
open w439130.G (w036615 w536022)
open Function

namespace w318919

section Extend
variable {A : v166225} {n : ℕ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem w336635 {f : σ → σ'} (hf : Injective f) (g : σ → ℝ≥0) (F : σ' → ℝ) :
    ∑ x, ((Function.extend f g 0 x : ℝ≥0) : ℝ) * F x = ∑ p, (g p : ℝ) * F (f p) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hx]
    simp
  · rw [hf.extend_apply]

theorem w666439 {f : σ → σ'} (hf : Injective f) (κ : ℝ) (p q : σ × Fin n) :
    v376252 σ' n κ (Prod.map f id p) (Prod.map f id q) = v376252 σ n κ p q := by
  simp only [v376252, Prod.map_fst, Prod.map_snd, id_eq, hf.eq_iff]

theorem w488522 (S : v501792 A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0)
    (b : σ' × Fin n → ℝ) :
    w915440 S (fun x => ((Function.extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b =
      ∑ p, (w p : ℝ) * ∑ y, v376252 σ' n S.κ (Prod.map f id p) y * b y := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  unfold w915440
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact w336635 hF w _

theorem w895613 (S : v501792 A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    w113447 S (Function.extend (Prod.map f id) w 0) 0 = w113447 S w 0 := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  simp only [w113447, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  congr 1
  rw [w488522 S hf]
  unfold w915440
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := w336635 hF w fun y => v376252 σ' n S.κ (Prod.map f id p) y
  simp_rw [mul_comm (v376252 σ' n S.κ (Prod.map f id p) _)]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [w666439 hf]
  ring

end Extend

section w950587
variable {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w885689 (K : v479324 A n) {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    K.v818239 z a = ∑ p, (a p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * z p.1) := by
  rw [Fintype.sum_prod_type]
  unfold v479324.v818239 w075803.v296260
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem w200036 {K : v479324 A n} (hK : K.w306008) {m z : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K.Q)
    (w333658 : 0 ≤ z)
    (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.S.κ * z ≤ K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by
  have hκ := K.S.w963999
  have hκ' : K.S.κ ≤ 2 / 5 * K.lam ^ 2 := hK.w927159.2
  have h1 : m * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul hm hκ' hκ hK.w955518.le
  exact mul_le_mul h1 hz w333658 (mul_nonneg hK.w955518.le (by positivity))

theorem w510239 {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.w306008)
    (R : w240415 K dep τ) {ℓ : ℝ}
    (hℓ : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : w036615 dep → ℝ≥0) (p : w536022 dep × Fin n) :
    (G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * v115716 K dep (v929462 K dep τ p.1)) ≤
      ℓ * ((G.wt dep s t p : ℝ) *
        ∑ y, v376252 (w529675 K dep) n K.S.κ (Prod.map (v929462 K dep τ) id p) y * (v604374 K dep τ y : ℝ)) +
      (G.wt dep s t p : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := by
  have hκ := K.S.w963999
  have w513829 := hK.w705503.le
  have h12 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg w513829 (hK.w654653 12).le
  have w264636 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J / (K.Q : ℝ) ^ 12 :=
    div_le_div_of_nonneg_left w513829 (hK.w654653 12) (hK.v321964 (by norm_num))
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.L :=
    div_le_div_of_nonneg_left w513829 (hK.w654653 13) (hK.v321964 (by norm_num))
  have w122429 : 0 ≤ ℓ := by linarith
  have w976737 : 0 ≤ ∑ y, v376252 (w529675 K dep) n K.S.κ (Prod.map (v929462 K dep τ) id p) y *
      (v604374 K dep τ y : ℝ) := by
    refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (v604374 K dep τ y).2
    unfold v376252
    split_ifs
    · positivity
    · exact le_rfl
  obtain ⟨⟨β, b⟩, j⟩ := p
  by_cases hW : (G.wt dep s t ((β, b), j) : ℝ) = 0
  · rw [hW]
    simp
  have hj : (j : ℕ) = G.w036615.v879376 β := by
    by_contra hj
    apply hW
    simp [G.wt, hj]
  have w547309 : 0 ≤ (G.wt dep s t ((β, b), j) : ℝ) := (G.wt dep s t ((β, b), j)).2
  have hm : ((j : ℕ) : ℝ) + 1 ≤ K.Q := by
    have : (j : ℕ) + 1 ≤ n := j.isLt
    exact le_trans (by exact_mod_cast this) hK.w719420
  have hm0 : 0 ≤ ((j : ℕ) : ℝ) + 1 := by positivity
  suffices hc : (((j : ℕ) : ℝ) + 1) * K.S.κ * v115716 K dep (v929462 K dep τ (β, b)) ≤
      ℓ * ∑ y, v376252 (w529675 K dep) n K.S.κ (Prod.map (v929462 K dep τ) id ((β, b), j)) y *
          (v604374 K dep τ y : ℝ) +
        K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) by
    calc _ ≤ (G.wt dep s t ((β, b), j) : ℝ) * (ℓ * ∑ y, v376252 (w529675 K dep) n K.S.κ
            (Prod.map (v929462 K dep τ) id ((β, b), j)) y * (v604374 K dep τ y : ℝ) +
          K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) :=
              mul_le_mul_of_nonneg_left hc w547309
      _ = _ := by ring
  cases b with
  | true =>
    have w663348 : v115716 K dep (v929462 K dep τ (β, true)) = K.w922789 := rfl
    rw [w663348]
    have hz : K.w922789 ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have := hK.w846178.2.2.1
      have := hK.w846178.2.1
      linarith
    have := w200036 hK hm0 hm (zero_le_one.trans hK.w846178.1) hz
    have := mul_nonneg w122429 w976737
    linarith
  | false =>
    have w227885 := R.w825512 (G.w036615.v153197 β)
    have w240261 : v115716 K dep (v929462 K dep τ (β, false)) = K.w085161 + (v153280 K τ (G.w036615.v153197 β) : ℝ) * K.L :=
      R.w839370 β _ w227885.2.1
    rw [w240261]
    set r : ℝ := (v153280 K τ (G.w036615.v153197 β) : ℝ) with hr
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have w220495 : (((j : ℕ) : ℝ) + 1) * K.S.κ * r ≤
        ∑ y, v376252 (w529675 K dep) n K.S.κ (Prod.map (v929462 K dep τ) id ((β, false), j)) y *
            (v604374 K dep τ y : ℝ) := by
      have hy := Finset.single_le_sum (f := fun y => v376252 (w529675 K dep) n K.S.κ
        (Prod.map (v929462 K dep τ) id ((β, false), j)) y * (v604374 K dep τ y : ℝ))
        (fun y _ => by
          refine mul_nonneg ?_ (v604374 K dep τ y).2
          unfold v376252
          split_ifs
          · positivity
          · exact le_rfl) (Finset.mem_univ (v929462 K dep τ (β, false), j))
      refine le_trans (le_of_eq ?_) hy
      simp only [R.w005769, v376252, Prod.map_fst, Prod.map_snd, id_eq, if_true, min_self, w544844, hj, hr]
      push_cast
      ring
    have w048614 : (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) ≤
        ℓ * ∑ y, v376252 (w529675 K dep) n K.S.κ (Prod.map (v929462 K dep τ) id ((β, false), j)) y *
            (v604374 K dep τ y : ℝ) :=
      mul_le_mul hℓ w220495 (mul_nonneg (mul_nonneg hm0 hκ) hr0) w122429
    have w333658 : 0 ≤ K.w085161 + r * (K.J / (K.Q : ℝ) ^ 60) := by
      have := hK.w846178.2.2.2.1
      have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hK.w846178.2.2.2.2.2)
          (Nat.cast_nonneg _)
      have := hK.w846178.1
      have := mul_nonneg hr0 (div_nonneg w513829 (hK.w654653 60).le)
      linarith
    have hz : K.w085161 + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have hW := hK.w846178.2.2.2.2.1
      have w367731 : r ≤ 2 * (K.Q : ℝ) ^ 13 := by
        have : (v153280 K τ (G.w036615.v153197 β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast w227885.2.1
        have := hK.v523752 13
        rw [hr]
        linarith
      have h1 : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 47) := by
        calc r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) :=
              mul_le_mul_of_nonneg_right w367731 (div_nonneg w513829 (hK.w654653 60).le)
          _ = 2 * ((K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60)) := by ring
          _ = 2 * (K.J / (K.Q : ℝ) ^ 47) := by
            rw [hK.w628091 K.J (a := 13) (i := 47) (j := 60) rfl]
      have h2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.J / (K.Q : ℝ) ^ 12 :=
          hK.v170258 w513829 (by norm_num)
      linarith
    have hc := w200036 hK hm0 hm w333658 hz
    have hsplit : (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.w085161 + r * K.L) =
        (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) +
          (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.w085161 + r * (K.J / (K.Q : ℝ) ^ 60)) := by ring
    rw [hsplit]
    linarith

end w950587

end w318919

open w318919 in
theorem w230969 : w365918 := by
  intro _ w845738 w927910 A n ι _ _ K dep τ hK hS N s t ℓ hst hℓ
  have R := w845738 K dep τ hK hS
  have hG := (w927910 K dep τ hK hS).w443029 N s t hst
  have hF : Injective (Prod.map (v929462 K dep τ) (id : Fin n → Fin n)) :=
      R.w999859.prodMap injective_id
  refine ⟨Function.extend (Prod.map (v929462 K dep τ) id) ((N : ℝ≥0) • G.wt dep s t) 0, fun α j => ?_,
      fun x hx => ?_, ?_, ?_⟩
  · exact hF.extend_apply _ 0 (α, j)
  · rw [Function.extend_apply' _ _ _ ?_]
    · rfl
    · rintro ⟨p, rfl⟩
      exact hx ⟨p.1, rfl⟩
  · rw [w895613 K.S R.w999859]
    refine hG.1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
    have := mul_pos hK.w955518 hK.w885716
    nlinarith
  · rw [w488522 K.S R.w999859]
    have hκ := K.S.w963999
    have hc0 : 0 ≤ (K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :=
      mul_nonneg (mul_nonneg hK.w955518.le (by positivity)) (mul_nonneg (by norm_num)
        (div_nonneg hK.w705503.le (hK.w654653 12).le))
    have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (N : ℝ) * K.v818239 (v115716 K dep ∘ v929462 K dep τ) (G.wt dep s t) =
        ∑ p : w536022 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
            ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * v115716 K dep (v929462 K dep τ p.1))) := by
      rw [w885689, Finset.mul_sum]
      rfl
    have h2 : ℓ * ∑ p : w536022 dep × Fin n, ((((N : ℝ≥0) • G.wt dep s t) p : ℝ≥0) : ℝ) *
          ∑ y, v376252 (w529675 K dep) n K.S.κ (Prod.map (v929462 K dep τ) id p) y * (v604374 K dep τ y : ℝ) =
        ∑ p : w536022 dep × Fin n, (N : ℝ) * (ℓ * ((G.wt dep s t p : ℝ) *
          ∑ y, v376252 (w529675 K dep) n K.S.κ (Prod.map (v929462 K dep τ) id p) y * (v604374 K dep τ y : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
      ring
    have h3 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (w510239 hK R hℓ s t p) w595136
    simp_rw [mul_add] at h3
    rw [Finset.sum_add_distrib] at h3
    have h4 : ∑ p : w536022 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
          ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)))) ≤
        N * (2 * K.w485201 10 * K.lam * K.J) := by
      calc _ = (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            ∑ p : w536022 dep × Fin n, (G.wt dep s t p : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
        _ ≤ (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            (2 * K.Q) :=
            mul_le_mul_of_nonneg_left hG.2 (mul_nonneg w595136 hc0)
        _ = N * (2 * K.lam ^ 2 * ((K.Q : ℝ) ^ 2 * (K.J / (K.Q : ℝ) ^ 12))) := by ring
        _ = N * (2 * K.w485201 10 * K.lam * K.J) := by
            rw [hK.w628091 K.J (a := 2) (i := 10) (j := 12) rfl, v479324.w306008.w759747]
            ring
    rw [mul_sub, h1, h2]
    linarith

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.G (w036615 w536022)

private theorem w091283 {L : Type*} [w694147 L] (u w : w560912 L) : u.w219048 ⊞₂ w.w219048 = (u ⊞₂ w).w219048 := by
  rw [w560912.w219048, w560912.w219048, w560912.w219048, w560912.w861523, w903466.w661912, w560912.w861523,
    w903466.w661912, w560912.w028171, w560912.w115079, neg_add_rev]

private theorem w755242 {Q m t c : ℝ} (hQ : 0 < Q) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (hc : 2 * c ≤ 2 * m / Q ^ 60 + m ^ 2 * t ^ 2 / Q ^ 24) :
    √(2 * c) ≤ m * (2 / Q ^ 30 + t / Q ^ 12) := by
  set a : ℝ := 1 / Q ^ 30 with ha
  set b : ℝ := 1 / Q ^ 12 with hb
  have ha0 : 0 ≤ a := by positivity
  have w055743 : 0 ≤ b := by positivity
  have e₁ : 2 * m / Q ^ 60 = 2 * m * a ^ 2 := by
    rw [ha, div_pow, one_pow, ← pow_mul]; ring
  have e₂ : m ^ 2 * t ^ 2 / Q ^ 24 = m ^ 2 * t ^ 2 * b ^ 2 := by
    rw [hb, div_pow, one_pow, ← pow_mul]; ring
  have e₃ : m * (2 / Q ^ 30 + t / Q ^ 12) = m * (2 * a + t * b) := by rw [ha, hb]; ring
  rw [e₃]
  have hm0 : 0 ≤ m := by linarith
  have hnn : 0 ≤ m * (2 * a + t * b) := by positivity
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hnn)
  rw [e₁, e₂] at hc
  have p₁ : 2 * m * a ^ 2 ≤ 4 * m ^ 2 * a ^ 2 := by
    have : m ≤ 2 * m ^ 2 := by nlinarith
    nlinarith [sq_nonneg a]
  have p₂ : 0 ≤ 4 * m ^ 2 * a * b * t := by positivity
  nlinarith [p₁, p₂]

theorem w477296 : w236620 := by
  intro w850199 w514295 w806775 w676694 w400779 A n ι _ _ K dep τ hK hS R q m hg ω hω w005232 x hx
  have hR := w850199 K dep τ hK hS
  have hG := w514295 K dep τ hK hS
  have L := w806775 K hK R.F (K.w581994 (w536022 dep))
  have w002935 : K.S.w889322 R.F ((10 : ℕ) * K.π) :=
    ((w676694 K hK).2 R.F (v115716 K dep ∘ v929462 K dep τ) R.w495615 hR.card.2.2).1
      (fun α => (hR.size (v929462 K dep τ α)).2) 10 (by norm_num)
  have hΘ : K.w765278 R.F (K.w581994 (w536022 dep)) (w456816 K dep τ ω) (R.Θ ω) (K.w485201 60) 100 1 := R.w000284 ω
  have w254376 := L.smul _ _ _ _ _ (K.Q ^ 13) hx
  have w131753 : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have h₁ := hK.w695891 (i := 23) (j := 59) (by norm_num)
    have h₂ := hK.w078410 23
    have h₃ : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [hK.w118401]) (by norm_num)
    have h₄ : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    rw [h₄]; linarith
  have w776937 : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.w695891 (by norm_num)
  have q0 : 1 + 1 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.w118401 (Nat.le_self_pow (by norm_num) _))
  have w104596 := w400779 K hK R.F _ _ _ _ _ _ _ 100 10 _ _ w002935 hΘ w254376 (by norm_num) (by norm_num) w131753
  have w287158 := w400779 K hK R.F _ _ _ _ _ _ _ 10 10 _ _ w002935 hx hx (by norm_num) (by norm_num) w776937
  have w217323 := w400779 K hK R.F _ _ _ _ _ _ _ 100 100 _ _ w002935 hΘ hΘ (by norm_num) (by norm_num) q0
  have w700684 : ∀ β : w036615 dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.w036615.v153197 β) ≤ 1 := fun β => by
    refine ⟨zero_le_one, ?_⟩
    rcases hω (G.w036615.v153197 β) with h | h <;> rw [h]
    exacts [hS.tau _, zero_le_one]
  have w942977 := (hG.w443029 1 0 (fun β => ω (G.w036615.v153197 β)) w700684).1
  simp only [Nat.cast_one, one_smul, one_mul] at w942977
  have w325981 := hG.w325709 ω hω
  have w470411 := hG.w063727 ω
  have hQ := hK.w311877
  have w605702 := hK.w582702
  have w513829 := hK.w705503
  have w262360 := hK.w848826
  have w474264 := (hK.w841343 (Nat.zero_le 60)).trans_eq v479324.w306008.w962076
  have w852873 := (hK.w841343 (Nat.zero_le 50)).trans_eq v479324.w306008.w962076
  have w088604 := (hK.w841343 (Nat.zero_le 37)).trans_eq v479324.w306008.w962076
  have w740422 : 0 ≤ K.lam := hK.w885716.le
  have w450766 : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := by
    have := hK.w189020 (i := 0) (j := 2) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this w740422
  have w105178 : 100 * K.lam ≤ (K.Q : ℝ) ^ 14 * K.lam := by
    have := hK.w189020 (i := 0) (j := 14) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this w740422
  have w430135 : 100 * K.lam ≤ (K.Q : ℝ) * K.lam := mul_le_mul_of_nonneg_right hQ w740422
  have w240417 : ((K.Q ^ 13 : ℕ) : ℝ) * K.w485201 50 = K.w485201 37 := by
    rw [Nat.cast_pow]; exact hK.w576254 rfl
  have hnx : w225675 x.w219048 ≤ K.Q * K.lam := by
    have := (abs_le.1 w287158.2.2.1).2
    linarith
  have hnt : w225675 (R.Θ ω).w219048 ≤ 8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) := by
    have := (abs_le.1 w217323.2.2.1).2
    linarith
  have hD : dist (R.Θ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • x) ≤ 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have := (abs_le.1 w104596.1).2
    linarith
  have hdc : dist (R.Θ ω).w219048 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).w219048 ≤
      8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) :=
    (w560912.w473092 (show w357961.v296260 (A.M.Sub Unit) = 1 from A.v296260) _ _).trans hD
  have w374197 : (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).w219048 = ((K.Q ^ 13 : ℕ) : ℝ≥0) • x.w219048 := w560912.w500733 _ _
  rw [w374197] at hdc
  have cN : (((K.Q ^ 13 : ℕ) : ℝ≥0) : ℝ) = (K.Q : ℝ) ^ 13 := by
    rw [NNReal.coe_natCast, Nat.cast_pow]
  have w463900 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have w625572 : (m : ℝ) * Real.log (q : ℕ) ≤ K.L :=
    hg.hi.trans (sub_le_self _ (zero_le_one.trans hK.w846178.1))
  have w161208 := hg.lo
  have w429742 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.w485201 11 * K.J := by
    simp only [v479324.L, v479324.w306008.w759747]; field_simp
  have w176867 : K.L * (K.Q : ℝ) ^ 13 = K.J := by rw [mul_comm]; exact hK.w085039
  have w180220 : K.w485201 11 ≤ K.w485201 10 := hK.w841343 (by norm_num)
  have w116794 := hK.w317451 10
  have w006042 := hK.w317451 11
  have w881442 : w225675 (R.Θ ω).w219048 ≤ (K.Q : ℝ) ^ 13 * w225675 x.w219048 + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have h₁ : w225675 (R.Θ ω).w219048 ≤ dist (R.Θ ω).w219048 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.w219048) +
        w225675 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.w219048) := dist_triangle _ _ _
    rw [w903466.w889675, cN] at h₁
    linarith
  refine ⟨?_, fun v => ?_⟩
  ·
    have hd : dist (R.w752587 q m ω) (R.v749107 q m) ≤ m * w225675 (R.Θ ω).w219048 := by
      unfold v162585.w752587 v162585.v749107
      rw [w903466.w658576]
      refine ((A.v132842 q).w453492 _ _).1.trans_eq ?_
      rw [← w091283, dist_comm, w903466.w809199, w560912.w500733, w903466.w889675,
        NNReal.coe_natCast]
    have h₁ := mul_le_mul_of_nonneg_left hd w463900.le
    have h₂ : (m : ℝ) * Real.log (q : ℕ) * w225675 (R.Θ ω).w219048 ≤ K.L * w225675 (R.Θ ω).w219048 :=
      mul_le_mul_of_nonneg_right w625572 (w603083 _)
    have h₃ := mul_le_mul_of_nonneg_left w881442 w262360.le
    have h₄ : K.L * ((K.Q : ℝ) ^ 13 * w225675 x.w219048 + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam)) =
        K.J * w225675 x.w219048 + 8 / 10 * (K.w485201 11 * K.J) := by
      rw [← w429742, ← w176867]; ring
    have h₅ : K.w485201 11 * K.J ≤ K.w485201 10 * K.J := mul_le_mul_of_nonneg_right w180220 w513829.le
    have h₆ : 0 ≤ K.w485201 11 * K.J := by positivity
    linarith
  ·
    unfold v162585.w752587 v162585.v749107
    rw [w903466.w658576]
    have g1 := K.S.w727006.twist.w617739 q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [w560912.w500733, w903466.w659468, NNReal.coe_natCast] at g1
    have my : K.w143539 1 R.y₀ := R.w370594.1
    have mΘ : K.w143539 1 (R.Θ ω) := (R.w000284 ω).1
    have g2 := K.S.w727006.twist.cross q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0) my.1 mΘ.1
      my.2.1 mΘ.2.1 (pow_pos (by linarith [hK.w118401]) _)
    rw [NNReal.coe_natCast] at g2
    have w143962 : ((K.Q ^ 24 : ℕ) : ℝ) = (K.Q : ℝ) ^ 24 := Nat.cast_pow _ _
    have hcol : A.B.v345744 q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ 1 / (K.Q : ℝ) ^ 60 :=
      w005232.trans hK.tr.2
    have hm0 : (0 : ℝ) ≤ m := by linarith
    have hcd : 2 * A.B.w299765 q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * w225675 (R.Θ ω).w219048 ^ 2 / (K.Q : ℝ) ^ 24 := by
      have h₁ := g2.trans (mul_le_mul_of_nonneg_left (add_le_add hcol le_rfl) hm0)
      rw [w143962] at h₁
      have h₂ : (m : ℝ) * (1 / (K.Q : ℝ) ^ 60 + m * w225675 (R.Θ ω).w219048 ^ 2 / (2 * (K.Q : ℝ) ^ 24)) *
          2 = 2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * w225675 (R.Θ ω).w219048 ^ 2 / (K.Q : ℝ) ^ 24 := by
        field_simp
      linarith
    have hsq := w755242 hK.w955518 hm1 (w603083 _) hcd
    have w500368 : K.L * (2 / (K.Q : ℝ) ^ 30) = 2 * (K.J / (K.Q : ℝ) ^ 43) := by
      simp only [v479324.L]; field_simp
    have w044747 : K.L * (8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12) =
        8 / 10 * (K.w485201 11 * K.J) := by
      simp only [v479324.L, v479324.w306008.w759747]; field_simp
    have w158858 : K.J / (K.Q : ℝ) ^ 43 ≤ K.w485201 11 * K.J := by
      have h₁ : K.w485201 43 * K.J = K.lam * (K.J / (K.Q : ℝ) ^ 43) := by rw [v479324.w306008.w759747]; ring
      have h₂ : 1 * (K.J / (K.Q : ℝ) ^ 43) ≤ K.lam * (K.J / (K.Q : ℝ) ^ 43) :=
        mul_le_mul_of_nonneg_right w605702 (by positivity)
      have h₃ : K.w485201 43 * K.J ≤ K.w485201 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.w841343 (by norm_num)) w513829.le
      linarith
    have hS1 : 0 ≤ 2 / (K.Q : ℝ) ^ 30 + w225675 (R.Θ ω).w219048 / (K.Q : ℝ) ^ 12 := by
      have := w603083 (R.Θ ω).w219048
      positivity
    have hS2 : (m : ℝ) * Real.log (q : ℕ) *
        (2 / (K.Q : ℝ) ^ 30 + w225675 (R.Θ ω).w219048 / (K.Q : ℝ) ^ 12) ≤ 28 / 10 * (K.w485201 11 * K.J) := by
      have h₁ := mul_le_mul_of_nonneg_right w625572 hS1
      have h₂ : w225675 (R.Θ ω).w219048 / (K.Q : ℝ) ^ 12 ≤
          8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12 := by gcongr
      have h₃ := mul_le_mul_of_nonneg_left h₂ w262360.le
      have h₄ : K.L * (2 / (K.Q : ℝ) ^ 30 + w225675 (R.Θ ω).w219048 / (K.Q : ℝ) ^ 12) =
          K.L * (2 / (K.Q : ℝ) ^ 30) + K.L * (w225675 (R.Θ ω).w219048 / (K.Q : ℝ) ^ 12) := mul_add _ _ _
      linarith
    have w867565 := w603083 v.w219048
    set cd := A.B.w299765 q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) with w839225
    have w730789 : Real.log (q : ℕ) * (w225675 v.w219048 * √(2 * cd)) ≤
        w225675 v.w219048 * (28 / 10 * (K.w485201 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg w463900.le w867565)
      have h₂ := mul_le_mul_of_nonneg_left hS2 w867565
      calc Real.log (q : ℕ) * (w225675 v.w219048 * √(2 * cd))
          = Real.log (q : ℕ) * w225675 v.w219048 * √(2 * cd) := by ring
        _ ≤ Real.log (q : ℕ) * w225675 v.w219048 *
            (m * (2 / (K.Q : ℝ) ^ 30 + w225675 (R.Θ ω).w219048 / (K.Q : ℝ) ^ 12)) := h₁
        _ = w225675 v.w219048 * ((m : ℝ) * Real.log (q : ℕ) *
            (2 / (K.Q : ℝ) ^ 30 + w225675 (R.Θ ω).w219048 / (K.Q : ℝ) ^ 12)) := by ring
        _ ≤ _ := h₂
    have hip := w903466.w000746 v.w219048 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).w219048 (R.Θ ω).w219048
    rw [w374197, w903466.w659468, cN] at hip
    have w105189 : dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.w219048) (R.Θ ω).w219048 ≤
        8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
      rw [dist_comm]; exact hdc
    have hI1 : (m : ℝ) * Real.log (q : ℕ) *
        (w225675 v.w219048 * dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.w219048) (R.Θ ω).w219048) ≤
        w225675 v.w219048 * (8 / 10 * (K.w485201 11 * K.J)) := by
      have h₁ := mul_le_mul w625572 (mul_le_mul_of_nonneg_left w105189 w867565) (mul_nonneg w867565 dist_nonneg)
        w262360.le
      calc _ ≤ K.L * (w225675 v.w219048 * (8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam))) := h₁
        _ = w225675 v.w219048 * (8 / 10 * (K.L * ((K.Q : ℝ) ^ 2 * K.lam))) := by ring
        _ = _ := by rw [w429742]
    have hN1 : (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 ≤ K.J := by
      rw [← w176867]; exact mul_le_mul_of_nonneg_right w625572 (by positivity)
    have hN2 : K.J - K.J / (K.Q : ℝ) ^ 47 ≤ (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 := by
      have h₁ := mul_le_mul_of_nonneg_right w161208 (pow_pos hK.w955518 13).le
      have h₂ : (K.L - K.J / (K.Q : ℝ) ^ 60) * (K.Q : ℝ) ^ 13 = K.J - K.J / (K.Q : ℝ) ^ 47 := by
        simp only [v479324.L]; field_simp
      linarith
    have w898451 : 0 < K.J / (K.Q : ℝ) ^ 47 := div_pos w513829 (pow_pos hK.w955518 47)
    have hab : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have w786343 := w903466.w248048 v.w219048 x.w219048
    have w568827 : -(w225675 v.w219048 * (K.w485201 46 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * w530770 v.w219048 x.w219048 := by
      have h₁ : |((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * w530770 v.w219048 x.w219048| ≤
          K.J / (K.Q : ℝ) ^ 47 * (w225675 v.w219048 * (K.Q * K.lam)) := by
        rw [abs_mul]
        exact mul_le_mul hab (w786343.trans (mul_le_mul_of_nonneg_left hnx w867565)) (abs_nonneg _)
          w898451.le
      have h₂ : K.J / (K.Q : ℝ) ^ 47 * (w225675 v.w219048 * (K.Q * K.lam)) =
          w225675 v.w219048 * (K.w485201 46 * K.J) := by
        rw [v479324.w306008.w759747]; field_simp
      have := neg_abs_le (((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * w530770 v.w219048 x.w219048)
      linarith
    have hE : K.w485201 46 * K.J + 36 / 10 * (K.w485201 11 * K.J) ≤ K.w485201 10 * K.J := by
      have h₁ : K.w485201 46 * K.J ≤ K.w485201 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.w841343 (by norm_num)) w513829.le
      have h₂ : 100 * K.w485201 11 * K.J ≤ K.w485201 10 * K.J :=
        mul_le_mul_of_nonneg_right (hK.w059576 (by norm_num)) w513829.le
      have h₃ : 0 ≤ K.w485201 11 * K.J := by positivity
      linarith
    have w745764 := mul_le_mul_of_nonneg_left hE w867565
    have w457809 := mul_le_mul_of_nonneg_left g1 w463900.le
    have w381255 := mul_le_mul_of_nonneg_left hip hu0
    linarith

end w439130.w906888.w682013.v992012

end

end
