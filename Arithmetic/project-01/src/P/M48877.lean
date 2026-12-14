import P.M89658
import P.M40766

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

theorem w488522 (S : v501792 A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) (b : σ' × Fin n → ℝ) :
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

theorem w200036 {K : v479324 A n} (hK : K.w306008) {m z : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K.Q) (w333658 : 0 ≤ z)
    (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.S.κ * z ≤ K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by
  have hκ := K.S.w963999
  have hκ' : K.S.κ ≤ 2 / 5 * K.lam ^ 2 := hK.w927159.2
  have h1 : m * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul hm hκ' hκ hK.w955518.le
  exact mul_le_mul h1 hz w333658 (mul_nonneg hK.w955518.le (by positivity))

theorem w510239 {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.w306008) (R : w240415 K dep τ) {ℓ : ℝ}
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
  have w976737 : 0 ≤ ∑ y, v376252 (w529675 K dep) n K.S.κ (Prod.map (v929462 K dep τ) id p) y * (v604374 K dep τ y : ℝ) := by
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
      ℓ * ∑ y, v376252 (w529675 K dep) n K.S.κ (Prod.map (v929462 K dep τ) id ((β, b), j)) y * (v604374 K dep τ y : ℝ) +
        K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) by
    calc _ ≤ (G.wt dep s t ((β, b), j) : ℝ) * (ℓ * ∑ y, v376252 (w529675 K dep) n K.S.κ
            (Prod.map (v929462 K dep τ) id ((β, b), j)) y * (v604374 K dep τ y : ℝ) +
          K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := mul_le_mul_of_nonneg_left hc w547309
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
        ∑ y, v376252 (w529675 K dep) n K.S.κ (Prod.map (v929462 K dep τ) id ((β, false), j)) y * (v604374 K dep τ y : ℝ) := by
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
        ℓ * ∑ y, v376252 (w529675 K dep) n K.S.κ (Prod.map (v929462 K dep τ) id ((β, false), j)) y * (v604374 K dep τ y : ℝ) :=
      mul_le_mul hℓ w220495 (mul_nonneg (mul_nonneg hm0 hκ) hr0) w122429
    have w333658 : 0 ≤ K.w085161 + r * (K.J / (K.Q : ℝ) ^ 60) := by
      have := hK.w846178.2.2.2.1
      have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hK.w846178.2.2.2.2.2) (Nat.cast_nonneg _)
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
          _ = 2 * (K.J / (K.Q : ℝ) ^ 47) := by rw [hK.w628091 K.J (a := 13) (i := 47) (j := 60) rfl]
      have h2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.J / (K.Q : ℝ) ^ 12 := hK.v170258 w513829 (by norm_num)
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
  have hF : Injective (Prod.map (v929462 K dep τ) (id : Fin n → Fin n)) := R.w999859.prodMap injective_id
  refine ⟨Function.extend (Prod.map (v929462 K dep τ) id) ((N : ℝ≥0) • G.wt dep s t) 0, fun α j => ?_, fun x hx => ?_, ?_, ?_⟩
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
        ∑ p : w536022 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * v115716 K dep (v929462 K dep τ p.1))) := by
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
        _ ≤ (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) * (2 * K.Q) :=
            mul_le_mul_of_nonneg_left hG.2 (mul_nonneg w595136 hc0)
        _ = N * (2 * K.lam ^ 2 * ((K.Q : ℝ) ^ 2 * (K.J / (K.Q : ℝ) ^ 12))) := by ring
        _ = N * (2 * K.w485201 10 * K.lam * K.J) := by
            rw [hK.w628091 K.J (a := 2) (i := 10) (j := 12) rfl, v479324.w306008.w759747]
            ring
    rw [mul_sub, h1, h2]
    linarith

end w439130.w906888.w682013.v992012
