import P.M72587
import P.M69339
import P.M31113

open scoped BigOperators
noncomputable section
namespace w439130.Flat
open w357961 w357961.w560388.w846893 MvPolynomial NumberField v896959 w439130.w906888 Module

namespace w534106

theorem w266498 (k Q : ℕ) (θ L : ℝ) (hk : 3 ≤ k) (hL : 1 ≤ L)
    (hθ : (((100 * w485973 k * (Q + 1)) ^ 2 : ℕ) : ℝ) * L ≤ θ)
    (q : ℕ) (hq : 2 ≤ q) (w768266 : (q : ℝ) ≤ 2 * ((w485973 k : ℝ) * θ) ^ 10) :
    (Q : ℝ) * (20 * k ^ 4 * Real.log q + 2 * L) ≤ w485973 k * θ := by
  set K : ℝ := ((w485973 k : ℕ) : ℝ) with hK
  have hK1 : (1000 : ℝ) * (k : ℝ) ^ 4 = K := by simp [hK, w485973]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have w541066 : (81000 : ℝ) ≤ K := by rw [← hK1]; nlinarith [pow_le_pow_left₀ (by norm_num) hk' 4]
  set s : ℝ := 100 * K * (Q + 1) with hs
  have hθs : s ^ 2 * L ≤ θ := by rw [hs, hK]; exact_mod_cast hθ
  have w344415 : 0 ≤ s ^ 2 := sq_nonneg _
  have w425588 : s ^ 2 ≤ θ := le_trans (le_mul_of_one_le_right w344415 hL) hθs
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hs1 : 100 * K ≤ s := by rw [hs]; nlinarith
  set r : ℝ := Real.sqrt θ with hr
  have w965683 : 0 ≤ θ := le_trans (sq_nonneg _) w425588
  have w367731 : r ^ 2 = θ := Real.sq_sqrt w965683
  have hsr : s ≤ r := Real.le_sqrt_of_sq_le w425588
  have hr0 : 0 < r := by linarith
  have w153682 : K * θ ≤ r ^ 3 := by rw [← w367731]; nlinarith
  have w190203 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have w463900 : Real.log q ≤ 31 * r := by
    have e1 : Real.log q ≤ Real.log (2 * (K * θ) ^ 10) := Real.log_le_log w190203 w768266
    have w380245 : 0 < K * θ := lt_of_lt_of_le (by positivity) (show K * θ ≥ K * s ^ 2 by
      exact mul_le_mul_of_nonneg_left w425588 (by linarith)) |>.trans_le' (by positivity)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at e1
    have e2 : Real.log (K * θ) ≤ Real.log (r ^ 3) := Real.log_le_log w380245 w153682
    rw [Real.log_pow] at e2
    have w694113 := Real.log_le_sub_one_of_pos hr0
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
    push_cast at e1 e2
    nlinarith
  have w669174 : (Q : ℝ) * (100 * K) ≤ r := by nlinarith
  have w961195 : (620 : ℝ) * (k : ℝ) ^ 4 ≤ K := by rw [← hK1]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ k by linarith) 4]
  have A : (Q : ℝ) * (20 * k ^ 4 * Real.log q) ≤ θ / 100 := by
    calc (Q : ℝ) * (20 * k ^ 4 * Real.log q) ≤ Q * (20 * k ^ 4 * (31 * r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w463900 (by positivity)) hQ
      _ = (620 * (k : ℝ) ^ 4) * (Q * r) := by ring
      _ ≤ K * (Q * r) := mul_le_mul_of_nonneg_right w961195 (by positivity)
      _ = (Q * (100 * K)) * r / 100 := by ring
      _ ≤ r * r / 100 := by gcongr
      _ = θ / 100 := by rw [← w367731]; ring
  have hQs : (Q : ℝ) ≤ s ^ 2 := by nlinarith
  have B : (Q : ℝ) * L ≤ θ := le_trans (mul_le_mul_of_nonneg_right hQs (by linarith)) hθs
  have : (Q : ℝ) * (20 * k ^ 4 * Real.log q + 2 * L) = Q * (20 * k ^ 4 * Real.log q) + 2 * (Q * L) := by ring
  rw [this]
  nlinarith

theorem w044781 {σ' R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {w : σ' → ℕ}
    {P : MvPolynomial σ' ℤ} {D : ℕ} (hP : P.IsWeightedHomogeneous w D) (u : S) (s : σ' → R) :
    aeval (fun l => u ^ w l * φ (s l)) P = u ^ D * φ (aeval s P) := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = D := hP (mem_support_iff.1 hm)
  rw [Finsupp.weight_apply, Finsupp.sum] at hw
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, map_mul, map_prod, map_pow, eq_intCast, map_intCast, ← hw, smul_eq_mul]
  simp only [mul_comm (m _) (w _)]
  ring

theorem w737679 {σ' : Type} (j : ℕ) (s : σ') :
    w723718.w366165 ((j : MvPolynomial σ' ℤ) * X s) j := fun m => by
  classical
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ' ℤ), coeff_C_mul, coeff_X']
  split_ifs <;> simp

theorem w121643 {ι κ Φ Ψ : Type} [Fintype Φ] (k j : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι)
    (hρ : ∀ i, w723718.w366165 (ρ i) (2 ^ k)) (hΛ : ∀ f, w723718.w366165 (Λ f) (2 ^ k))
    (hμ : ∀ f, ∀ ψ ∈ use f, w723718.w366165 (μ f ψ) (2 ^ k)) (r : (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) :
    w723718.w366165 (w174354 ρ Λ μ use x j r) ((2 * Fintype.card Φ + 3) * 2 ^ k * (j + 3)) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hb : 1 ≤ (2 * Fintype.card Φ + 3) * 2 ^ k := Nat.one_le_iff_ne_zero.2 (by positivity)
  rcases r with i | b | ⟨f, ψ⟩
  · exact ((w723718.w435151 k ρ Λ μ use hρ hΛ hμ i).rename Sum.inl_injective).mono
      (Nat.le_mul_of_pos_right _ (by omega))
  · cases b
    · exact (((w723718.w778675 _).v121055 (w723718.w778675 _)).v121055
        (w737679 j _)).mono (by nlinarith)
    · exact (((w723718.w778675 _).v121055 ((w723718.w778675 _).v626329 _)).v121055
        ((w723718.w778675 _).v626329 _)).mono (by nlinarith)
  · simp only [w174354]
    split_ifs with hψ
    · exact (((w723718.w778675 _).v626329 _).v121055
        (((hμ f ψ hψ).rename (Sum.inl_injective.comp Sum.inl_injective)).v626329 _)).mono (by nlinarith)
    · exact fun m => by simp; positivity

theorem w505726 {ι κ Φ Ψ : Type} [Fintype Φ] (k j : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hΛ : ∀ f, (Λ f).totalDegree ≤ k) (hμ : ∀ f, ∀ ψ ∈ use f, (μ f ψ).totalDegree ≤ k)
    (r : (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) : (w174354 ρ Λ μ use x j r).totalDegree ≤ k + 3 := by
  have w477127 : ∀ s t : w205062 ι Φ Ψ, (X s * X t : MvPolynomial (w205062 ι Φ Ψ) ℤ).totalDegree ≤ 2 := fun s t =>
    w723718.w639818 s (by rw [totalDegree_X])
  have hX : ∀ s : w205062 ι Φ Ψ, (X s : MvPolynomial (w205062 ι Φ Ψ) ℤ).totalDegree ≤ 1 := fun s => by rw [totalDegree_X]
  have w606438 : ∀ s : w205062 ι Φ Ψ, ((j : MvPolynomial (w205062 ι Φ Ψ) ℤ) * X s).totalDegree ≤ 1 := fun s => by
    rw [← map_natCast (C : ℤ →+* MvPolynomial (w205062 ι Φ Ψ) ℤ)]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  rcases r with i | b | ⟨f, ψ⟩
  · exact (totalDegree_rename_le _ _).trans (w723718.w156087 k ρ Λ μ use hρ hΛ hμ i)
  · cases b
    · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((hX _).trans (by omega)))) ((w606438 _).trans (by omega)))
    · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((w477127 _ _).trans (by omega)))) ((w477127 _ _).trans (by omega)))
  · simp only [w174354]
    split_ifs with hψ
    · exact (totalDegree_sub _ _).trans (max_le ((w477127 _ _).trans (by omega))
        ((w723718.w639818 _ ((totalDegree_rename_le _ _).trans (hμ f ψ hψ))).trans (by omega)))
    · simp

theorem w200505 (k Q : ℕ) (θ L : ℝ) (hk : 3 ≤ k) (hL : 1 ≤ L)
    (hθ : (((100 * w485973 k * (Q + 1)) ^ 2 : ℕ) : ℝ) * L ≤ θ) (y : ℝ) (hy : y ≤ 4 * k + 3 * L) :
    (Q : ℝ) * y ≤ w485973 k * θ := by
  have w034466 : Q * (4 * k + 3) ≤ 100 * w485973 k * (Q + 1) := by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : w485973 k = 1000 * k ^ 4 := rfl
    rw [this]; nlinarith
  have hs1 : 1 ≤ 100 * w485973 k * (Q + 1) := Nat.one_le_iff_ne_zero.2 (by
    have : 0 < w485973 k := by show 0 < 1000 * k ^ 4; exact Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)
    positivity)
  set s : ℕ := 100 * w485973 k * (Q + 1) with hs
  have hss : s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) s
  have hQs : ((Q * (4 * k + 3) : ℕ) : ℝ) ≤ ((s ^ 2 : ℕ) : ℝ) := by exact_mod_cast w034466.trans hss
  push_cast at hQs
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w965683 : 0 ≤ θ := le_trans (by positivity) hθ
  have hK : (1 : ℝ) ≤ w485973 k := by exact_mod_cast (show 1 ≤ w485973 k from Nat.one_le_iff_ne_zero.2 (by
    show 1000 * k ^ 4 ≠ 0; positivity))
  calc (Q : ℝ) * y ≤ Q * (4 * k + 3 * L) := mul_le_mul_of_nonneg_left hy hQ
    _ ≤ Q * ((4 * k + 3) * L) := mul_le_mul_of_nonneg_left (by nlinarith) hQ
    _ = (Q * (4 * k + 3)) * L := by ring
    _ ≤ ((s ^ 2 : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right (by push_cast; exact hQs) (by linarith)
    _ ≤ θ := hθ
    _ ≤ w485973 k * θ := le_mul_of_one_le_left w965683 hK

end w534106

set_option maxHeartbeats 1000000 in
theorem w669142 : w534106 := by
  intro w605596 w735327 w123472 w736724 w018787 E n a B hE hn ha w170365
  intro F _ _ ι κ Φ Ψ _ _ _ _ k c x hι hκ w054826 hak hx w365541
  by_contra hlt
  push_neg at hlt
  have w809222 : 3 ≤ k := ha.trans hak
  have w009612 : Fintype.card Φ ≤ k := by
    have : Fintype.card Φ ≤ Fintype.card Φ * (Fintype.card Ψ + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨H⟩ := w605596 F ι κ Φ Ψ n k c hn w009612
  obtain ⟨j, a₁, M₁, β, hj, ha₁, hM₁, hβ, w494541, w476250, w142667, w478804, w107972⟩ := w123472 F ι κ Φ Ψ n k c H x hn w809222 w009612 hx
  set k' : ℕ := w485973 k with hk'
  set J : ℝ := (k' : ℝ) * c.θ with w513829
  set t : ℝ := c.θ / J with ht
  have w110546 : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := by
    have : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg this]
  have hLE : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ E := one_le_pow₀ w110546
  have w887421 : ((w965443 B k : ℕ) : ℝ) * (1 + Real.log (finrank ℚ F)) ≤ c.θ :=
    le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ w110546 (by omega)) (by positivity)) hlt
  have w561331 : (((100 * w485973 k * (B (w485973 k) + 1)) ^ 2 : ℕ) : ℝ) ≤ c.θ :=
    le_trans (le_mul_of_one_le_right (by positivity) hLE) hlt
  have w176928 : (1 : ℝ) ≤ k' := by
    have : 1 ≤ k' := by
      have h4 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ (by omega)
      show 1 ≤ 1000 * k ^ 4; omega
    exact_mod_cast this
  have w663229 : (1 : ℝ) ≤ c.θ := le_trans (by
    have : 1 ≤ (100 * w485973 k * (B (w485973 k) + 1)) ^ 2 := Nat.one_le_pow _ _
      (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)))
        (Nat.succ_pos _))
    exact_mod_cast this) w561331
  have w965683 : 0 < c.θ := by linarith
  have w632629 : 0 < J := by positivity
  have w038255 : t = 1 / k' := by rw [ht, w513829]; field_simp
  have w846707 : 0 ≤ t := by rw [w038255]; positivity
  let τ : w205062 ι Φ Ψ → ℝ := Sum.elim
    (Sum.elim (fun l => c.w l * t) (Sum.elim (fun i : Fin 4 => if i = 1 then t else 1 / 4)
      (Sum.elim (fun _ => 1 / 4) (fun y : Φ × Ψ × Bool => bif y.2.2 then 1 / 4 else
        ((10 * k ^ 3 - c.E - c.lam y.1 + min (c.mu y.1 y.2.1) (k ^ 2) : ℕ) : ℝ) * t))))
    (Sum.elim (fun i : Fin 5 => if i = 0 then t else if i = 3 then t / 2 else 1 / 4)
      (fun f => ((13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * t))
  let pl : ℕ → w205062 ι Φ Ψ := fun i => if i = 0 then .inl (.inr (.inl 0)) else .inr (.inl 0)
  let w454046 : ℕ → 𝓞 F := fun i => if i = 0 then H.U else a₁
  let g : ℕ → ℕ := fun i => if i = 0 then 1 else 60 * k ^ 4
  let γ : ℕ → ℝ := fun i => if i = 0 then (((10 * k ^ 3 : ℕ) : ℝ) + 1) * t else
    (((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * t
  set Θ : 𝓞 F := ∑ f, H.y f * aeval c.z (c.Λ f) with hΘ
  set w801339 : 𝓞 F := H.M * Θ * H.U * a₁ * M₁ * β with hMb
  have w854536 := w439130.w906888.w042895.v999155.w091134 F
  have w076789 : ∀ f, c.E + c.lam f + 1 ≤ 10 * k ^ 3 := fun f => by
    have h1 := c.size.2.1
    have h2 := (c.lead f).1.2.2.2
    have h3 : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
    have h23 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have w963490 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
  have w258740 : k' = 1000 * k ^ 4 := rfl
  have hk12 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have w804199 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w661216 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w051480 : (3 : ℝ) ≤ k := by exact_mod_cast w809222
  have w079382 : (k' : ℝ) = 1000 * (k : ℝ) ^ 4 := by rw [w258740]; push_cast; ring
  have w877317 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have htJ : t * J = c.θ := by rw [ht]; field_simp
  have w051736 : c.θ ≤ J := by rw [w513829]; exact le_mul_of_one_le_left w965683.le w176928
  have w612685 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have w462571 : ∀ m : ℕ, 3 * (k : ℝ) ^ m * c.θ ≤ (k : ℝ) ^ (m + 1) * c.θ := fun m => by
    apply mul_le_mul_of_nonneg_right _ w965683.le
    rw [pow_succ, mul_comm 3]; exact mul_le_mul_of_nonneg_left w051480 (by positivity)
  have hp0 := w462571 0
  have hp1 := w462571 1
  have hp2 := w462571 2
  have hp3 := w462571 3
  norm_num at hp0 hp1 hp2 hp3
  have w596599 : w399445 n F ≤ c.θ / 8 := by linarith [hx.2.1]
  have w568529 : Fintype.card (w205062 ι Φ Ψ) ≤ 7 * a := by
    simp only [w205062, Ext, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith [w054826]
  have w132578 : Fintype.card ((κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) ≤ 7 * a := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_unit]
    nlinarith [w054826]
  have w421561 : B k' ≤ w965443 B k := by
    unfold w965443
    calc B k' ≤ B k' + 1 := Nat.le_succ _
      _ ≤ 100 * k' * (B k' + 1) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := Nat.le_self_pow (by norm_num) _
  have w517688 : (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E ≤ J := by
    have := (Nat.cast_le (α := ℝ)).2 w421561
    calc (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E
        ≤ (w965443 B k : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ c.θ := hlt
      _ ≤ J := w051736
  have key : ∀ r : ℝ, 1 / 8 ≤ r → r ≤ k' / 4 → w399445 n F ≤ r * t * J ∧ r * t ≤ 1 / 4 := by
    intro r h1 h2
    constructor
    · rw [mul_assoc, htJ]; have := mul_le_mul_of_nonneg_right h1 w965683.le; linarith
    · rw [w038255, mul_one_div, div_le_iff₀ (by linarith)]; linarith
  have w628053 : ∀ r : ℕ, 1 ≤ r → r ≤ 250 * k ^ 4 → w399445 n F ≤ r * t * J ∧ r * t ≤ 1 / 4 := by
    intro r h1 h2
    refine key r (by have : (1 : ℝ) ≤ r := by exact_mod_cast h1
                     linarith) ?_
    have : (r : ℝ) ≤ 250 * (k : ℝ) ^ 4 := by exact_mod_cast h2
    rw [w079382]; linarith
  have w737972 : (k' : ℝ) / 4 * t = 1 / 4 := by rw [w038255]; field_simp
  have hτ : ∀ l, w399445 n F ≤ τ l * J ∧ τ l ≤ 1 / 4 := by
    have w428469 : w399445 n F ≤ 1 / 4 * J ∧ (1 / 4 : ℝ) ≤ 1 / 4 := by
      have := key (k' / 4) (by rw [w079382]; linarith) le_rfl
      rwa [w737972] at this
    rintro ((l | i | y | ⟨f, ψ, b⟩) | i | f)
    · have h1 := (c.size.2.2 l).1
      have h2 := (c.size.2.2 l).2.1
      exact w628053 (c.w l) h1 (by omega)
    · show w399445 n F ≤ (if i = 1 then t else 1 / 4) * J ∧ (if i = 1 then t else 1 / 4) ≤ 1 / 4
      split_ifs
      · simpa using w628053 1 le_rfl (by omega)
      · exact w428469
    · exact w428469
    · cases b
      · have w754727 := w076789 f
        exact w628053 (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) (by omega)
          (by have := Nat.min_le_right (c.mu f ψ) (k ^ 2); omega)
      · exact w428469
    · show w399445 n F ≤ (if i = 0 then t else if i = 3 then t / 2 else 1 / 4) * J ∧
        (if i = 0 then t else if i = 3 then t / 2 else 1 / 4) ≤ 1 / 4
      split_ifs
      · simpa using w628053 1 le_rfl (by omega)
      · have := key (1 / 2) (by norm_num) (by rw [w079382]; linarith)
        rwa [one_div_mul_eq_div] at this
      · exact w428469
    · have w754727 := w076789 f
      exact w628053 (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) (by omega) (by omega)
  have w713276 := H.ne
  have w605032 : w801339 ≠ 0 := by
    simp only [hMb]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero w713276.2.2.1 w713276.2.2.2) w713276.2.1) ha₁) hM₁) hβ
  have w841603 : ∀ y : 𝓞 F, y ≠ 0 → w370835 y ≤ w168457 y := fun y hy => (w854536 y y hy hy).2.1
  have w902674 : w370835 H.U ≤ 14 * k ^ 3 * c.θ := (w841603 _ w713276.2.1).trans H.small.2.2.2.1
  have w949657 : w370835 a₁ ≤ 2 * c.θ := (w841603 _ ha₁).trans w476250
  have w443195 : ∀ w403562 < 2, g w403562 ≤ k' ∧ w454046 w403562 ∣ w801339 ∧ w370835 (w454046 w403562) ≤ J / 4 ∧ 0 ≤ γ w403562 ∧
      γ w403562 + 1 / k' ≤ g w403562 * (w370835 (w454046 w403562) / J) := by
    intro w403562 w610183
    have w506181 : J = k' * c.θ := w513829
    have w510383 : (1 : ℝ) / k' = c.θ / J := by rw [w506181]; field_simp
    interval_cases w403562
    · simp only [g, w454046, γ, if_pos rfl]
      refine ⟨by omega, ⟨H.M * Θ * a₁ * M₁ * β, by rw [hMb]; ring⟩, ?_, by positivity, ?_⟩
      · rw [w506181, w079382]; linarith
      · have hp := H.place.2
        rw [← w038255, ht, Nat.cast_one, one_mul]
        rw [show (((10 * k ^ 3 : ℕ) : ℝ) + 1) * (c.θ / J) + c.θ / J = (((10 * k ^ 3 : ℕ) : ℝ) + 2) * c.θ / J by ring]
        apply div_le_div_of_nonneg_right _ w632629.le
        push_cast at hp ⊢; linarith
    · simp only [g, w454046, γ, if_neg one_ne_zero]
      refine ⟨by omega, ⟨H.M * Θ * H.U * M₁ * β, by rw [hMb]; ring⟩, ?_, by positivity, ?_⟩
      · rw [w506181, w079382]; linarith
      · rw [w510383, ht]
        rw [show ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * (c.θ / J) + c.θ / J)
          = ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 2 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * c.θ) / J by ring]
        rw [show ((60 * k ^ 4 : ℕ) : ℝ) * (w370835 a₁ / J) = (((60 * k ^ 4 : ℕ) : ℝ) * w370835 a₁) / J by ring]
        apply div_le_div_of_nonneg_right _ w632629.le
        push_cast
        have := mul_le_mul_of_nonneg_left w494541 (show (0 : ℝ) ≤ 60 * (k : ℝ) ^ 4 by positivity)
        linarith
  have w921560 : w370835 w801339 ≤ k' * J := by
    have e1 := (w854536 _ _ w713276.2.2.1 w713276.2.2.2).2.2.1
    have n1 := mul_ne_zero w713276.2.2.1 w713276.2.2.2
    have e2 := (w854536 _ _ n1 w713276.2.1).2.2.1
    have w570428 := mul_ne_zero n1 w713276.2.1
    have w694113 := (w854536 _ _ w570428 ha₁).2.2.1
    have w074350 := mul_ne_zero w570428 ha₁
    have w033666 := (w854536 _ _ w074350 hM₁).2.2.1
    have w809400 := mul_ne_zero w074350 hM₁
    have w574061 := (w854536 _ _ w809400 hβ).2.2.1
    have w747348 := (w841603 _ w713276.2.2.1).trans H.small.2.2.1
    have w583709 := H.small.2.2.2.2
    have w810668 := (w841603 _ hM₁).trans w142667
    have w623347 := (w841603 _ hβ).trans w478804
    rw [hMb, w574061, w033666, w694113, e2, e1]
    have : (k' : ℝ) * J = 1000 * (k : ℝ) ^ 4 * (1000 * (k : ℝ) ^ 4 * c.θ) := by rw [w513829, w079382]
    rw [this]
    have hsum : w370835 H.M + w370835 Θ + w370835 H.U + w370835 a₁ + w370835 M₁ + w370835 β ≤
        1000 * (k : ℝ) ^ 4 * c.θ := by linarith
    refine hsum.trans ?_
    have w918091 : 0 ≤ 1000 * (k : ℝ) ^ 4 * c.θ := by positivity
    exact le_mul_of_one_le_left w918091 (by linarith)
  have w560534 := w170365 F (w205062 ι Φ Ψ) ((κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) 2 k' J w568529 w132578 (by omega)
    (by omega) w517688
  obtain ⟨q, hq, w768266, hq'⟩ := w560534 pl w454046 g τ γ w801339 (by linarith) hτ w443195 w605032 w921560
  obtain ⟨hlq, w571494⟩ := w723718.w631422 k (B (w485973 k)) c.θ w809222 w561331 q hq.two_le w768266
  have w881253 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  set i : ℕ := ⌊c.θ / Real.log q⌋₊ with hi
  have w009213 : (i : ℝ) * Real.log q ≤ c.θ := by
    have := Nat.floor_le (div_nonneg w965683.le w881253.le)
    rw [← hi] at this
    exact (le_div_iff₀ w881253).1 this
  have w430169 : c.θ ≤ (i + 1) * Real.log q := by
    have := Nat.lt_floor_add_one (c.θ / Real.log q)
    rw [← hi] at this
    exact ((div_le_iff₀ w881253).1 this.le)
  have w802658 : 0 < i := Nat.floor_pos.2 ((one_le_div w881253).2 hlq)
  obtain ⟨Y, e, w979622, w012778, ⟨w167856, w526117⟩, w294601, ⟨w817816, w284325⟩, ⟨w969797, w561391⟩, w332219, w774199, w657156⟩ :=
    w107972 q i hq.two_le w009213 w430169 w802658
  have w167635 : ∀ l, w780992 n (Y l) ∧ e l * Real.log q ≤ τ l * J ∧
      ((B k' : ℕ) : ℝ) * (w168457 (Y l) - e l * Real.log q) ≤ J := by
    have w032394 := w534106.w266498 k (B k') c.θ (1 + Real.log (finrank ℚ F)) w809222 w110546 w887421 q hq.two_le w768266
    have w767582 : ∀ l, e l * Real.log q ≤ 1 / 4 * J := fun l => by
      have := (w774199 l).2.1
      have w743233 : 0 ≤ (k : ℝ) ^ 4 * c.θ := by positivity
      rw [w513829, w079382]; linarith
    have w670458 : ∀ (r : ℕ) l, e l = r * i → e l * Real.log q ≤ r * t * J := fun r l hr => by
      rw [hr, mul_assoc, htJ]; push_cast
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left w009213 (by positivity)
    intro l
    obtain ⟨hf, w298783, hlh⟩ := w774199 l
    refine ⟨hf, ?_, ?_⟩
    · rcases l with ((l | i' | y | ⟨f, ψ, b⟩) | i' | f)
      · exact w670458 (c.w l) _ (w979622 l).2
      · show _ ≤ (if i' = 1 then t else 1 / 4) * J
        split_ifs with h1
        · subst h1; simpa using w670458 1 _ (by rw [w526117, one_mul])
        · exact w767582 _
      · exact w767582 _
      · cases b
        · exact w670458 _ _ (w294601 f ψ)
        · exact w767582 _
      · show _ ≤ (if i' = 0 then t else if i' = 3 then t / 2 else 1 / 4) * J
        split_ifs with h0 h3
        · subst h0; simpa using w670458 1 _ (by rw [w284325, one_mul])
        · subst h3
          rw [w561391]
          have h2 : ((i / 2 : ℕ) : ℝ) ≤ (i : ℝ) / 2 := Nat.cast_div_le
          have : t / 2 * J = c.θ / 2 := by rw [div_mul_eq_mul_div, htJ]
          rw [this]
          nlinarith
        · exact w767582 _
      · exact w670458 _ _ (w332219 f).2
    · calc ((B k' : ℕ) : ℝ) * (w168457 (Y l) - e l * Real.log q)
          ≤ (B k' : ℝ) * (20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F))) :=
            mul_le_mul_of_nonneg_left hlh (by positivity)
        _ ≤ k' * c.θ := w032394
  have w472424 : ∀ r, v665907 k' (B k') J (w174354 c.ρ c.Λ c.μ c.use x j r) := by
    intro r
    have w770969 : ∀ i, w723718.w366165 (c.ρ i) (2 ^ k) := fun i m => by
      obtain ⟨D, hD⟩ := (c.rel i).1
      have := hD.2.1 m; push_cast; exact this
    have w646187 : ∀ f, w723718.w366165 (c.Λ f) (2 ^ k) := fun f m => by
      have := (c.lead f).1.2.1 m; push_cast; exact this
    have w104093 : ∀ f, ∀ ψ ∈ c.use f, w723718.w366165 (c.μ f ψ) (2 ^ k) := fun f ψ hψ m => by
      have := (c.term f ψ hψ).1.2.1 m; push_cast; exact this
    refine ⟨(w534106.w505726 k j _ _ _ _ x (fun i => ?_) (fun f => (c.lead f).1.1)
      (fun f ψ hψ => (c.term f ψ hψ).1.1) r).trans (by omega), fun m => ?_⟩
    · obtain ⟨D, hD⟩ := (c.rel i).1; exact hD.1
    have hc := w534106.w121643 k j _ _ _ _ x w770969 w646187 w104093 r m
    have hA : 1 ≤ (2 * Fintype.card Φ + 3) * 2 ^ k := Nat.one_le_iff_ne_zero.2 (by positivity)
    have w159769 := w723718.w850587 (by nlinarith) hc
    refine le_trans (mul_le_mul_of_nonneg_left w159769 (Nat.cast_nonneg _)) ?_
    apply w534106.w200505 k (B k') c.θ (1 + Real.log (finrank ℚ F)) w809222 w110546 w887421
    have w579870 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hA' : (1 : ℝ) ≤ ((2 * Fintype.card Φ + 3) * 2 ^ k : ℕ) := by exact_mod_cast hA
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    have e1 : Real.log ((2 * Fintype.card Φ + 3) * 2 ^ k) ≤ 4 * k := by
      refine le_trans (Real.log_le_log (by positivity) ?_) (w723718.w262137 k w809222)
      push_cast
      have : (Fintype.card Φ : ℝ) ≤ k := by exact_mod_cast w009612
      have h2 : (0 : ℝ) < 2 ^ k := by positivity
      nlinarith
    have e2 : Real.log ((j : ℝ) + 3) ≤ 3 * (1 + Real.log (finrank ℚ F)) := by
      have hj' : (j : ℝ) ≤ 4 * finrank ℚ F := by exact_mod_cast hj
      have w376869 : Real.log ((j : ℝ) + 3) ≤ Real.log (8 * finrank ℚ F) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at w376869
      have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
      have w308160 := Real.log_nonneg w579870
      push_cast at w376869
      linarith
    linarith
  obtain ⟨p, hp, σ, hpq, w573236, hkp, w225853⟩ := hq' Y e (w174354 c.ρ c.Λ c.μ c.use x j) w167635
    (fun r => ⟨w472424 r, w657156 r⟩) (fun w403562 w610183 => by interval_cases w403562 <;> simp [pl, w454046, w012778, w817816])
  obtain ⟨w168633, w751579⟩ : ∃ w168633 : v608917 p, (q : v608917 p) * w168633 = 1 := by
    have w713276 : ((q : ℕ) : w080701.w702044 p) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (w080701.w702044 p) p q]
      intro hd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq).1 hd)
    have hu : IsUnit (q : v608917 p) := WittVector.isUnit_of_coeff_zero_ne_zero _ (by
      have := map_natCast (WittVector.constantCoeff (p := p) (R := w080701.w702044 p)) q
      rw [show (q : v608917 p).coeff 0 = WittVector.constantCoeff (q : v608917 p) from rfl, this]
      exact w713276)
    exact hu.exists_right_inv
  let z' : w205062 ι Φ Ψ → v608917 p := fun l => w168633 ^ e l * σ (Y l)
  have hz' : ∀ l, (q : v608917 p) ^ e l * z' l = σ (Y l) := fun l => by
    simp only [z', ← mul_assoc, ← mul_pow, w751579, one_pow, one_mul]
  have hK := w225853 z' hz'
  obtain ⟨h, δ, w767044, hhom, hδ, hmem⟩ := w365541 p (by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : w485973 k = 1000 * k ^ 4 := rfl
    omega)
  have hkk' : k + 3 ≤ k' := by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : w485973 k = 1000 * k ^ 4 := rfl
    omega
  obtain ⟨w225238, w504473⟩ := w736724 F ι κ Φ Ψ p n k k' (10 * k ^ 3) (13 * k ^ 4 + 10 * k ^ 3) j c x pl g τ γ t h hn hkk' w846707
    (by simp [pl]) (by simp [g]) (by simp [γ]) (fun l => rfl) (by simp [τ])
    (fun f ψ => by
      have hle : (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) + c.E + c.lam f ≤ 10 * k ^ 3 + c.mu f ψ := by
        have := w076789 f; omega
      have hle' := (Nat.cast_le (α := ℝ)).2 hle
      push_cast at hle'
      show ((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * t ≤ _
      exact mul_le_mul_of_nonneg_right (by push_cast at hle' ⊢; linarith) w846707)
    (fun f => by
      have hle : (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) + c.lam f ≤ 13 * k ^ 4 + 10 * k ^ 3 := by
        have := w076789 f; omega
      have hle' := (Nat.cast_le (α := ℝ)).2 hle
      push_cast at hle'
      show ((13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * t ≤ _
      exact mul_le_mul_of_nonneg_right (by push_cast at hle' ⊢; linarith) w846707)
    hmem
  let w291764 : Fin 6 → w205062 ι Φ Ψ :=
    ![.inl (.inl (x 0)), .inl (.inl (x 1)), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]
  have h2 := w018787 p n k (2 * k + 2) k' (60 * k ^ 4) j δ (w205062 ι Φ Ψ) _ w291764 (.inr (.inl false)) (.inr (.inl true))
    (w174354 c.ρ c.Λ c.μ c.use x j) pl g τ γ (omega c.Λ) ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1) * t) h hn w767044 hhom
    hδ (by
      have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
      have : w485973 k = 1000 * k ^ 4 := rfl
      omega) rfl rfl (by simp [pl, w291764]) (by simp [g]) w225238 (by
      apply le_of_eq
      simp [τ, γ, w291764]
      ring) w504473
  have h0 := hK _ h2
  rw [(w735327 p n k' (w205062 ι Φ Ψ) _ (w174354 c.ρ c.Λ c.μ c.use x j) z' hn).1] at h0
  have hu : IsUnit (aeval z' (omega c.Λ * X (w291764 2) ^ k * X (w291764 5) ^ (60 * k ^ 4 + k))) := by
    have w429202 : IsUnit w168633 := ⟨⟨w168633, q, by rw [mul_comm]; exact w751579, w751579⟩, rfl⟩
    have w999621 := w573236
    simp only [hMb, map_mul] at w999621
    have uβ := isUnit_of_mul_isUnit_right w999621
    have r1 := isUnit_of_mul_isUnit_left w999621
    have w017078 := isUnit_of_mul_isUnit_right r1
    have r2 := isUnit_of_mul_isUnit_left r1
    have w026888 := isUnit_of_mul_isUnit_right r2
    have w080042 := isUnit_of_mul_isUnit_left r2
    have w773159 := isUnit_of_mul_isUnit_left w080042
    have w338154 := isUnit_of_mul_isUnit_left w773159
    have w522178 := isUnit_of_mul_isUnit_right w773159
    have w220495 : ∀ f, z' (.inr (.inr f)) * aeval (z' ∘ Sum.inl ∘ Sum.inl) (c.Λ f) =
        w168633 ^ ((13 * k ^ 4 + 10 * k ^ 3 - c.E) * i) * σ (β * (H.y f * aeval c.z (c.Λ f))) := by
      intro f
      have hcomp : (z' ∘ Sum.inl ∘ Sum.inl) = fun l => (w168633 ^ i) ^ c.w l * σ (c.z l) := by
        funext l
        simp only [Function.comp, z', (w979622 l).1, (w979622 l).2, ← pow_mul, mul_comm i]
      rw [hcomp, w534106.w044781 σ (c.lead f).1.2.2.1]
      simp only [z', (w332219 f).1, (w332219 f).2, map_mul]
      have w754727 := w076789 f
      have hsplit : (13 * k ^ 4 + 10 * k ^ 3 - c.E) * i = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i + i * c.lam f := by
        rw [mul_comm i, ← add_mul]; congr 1; omega
      rw [hsplit, pow_add, pow_mul w168633 i]
      ring
    have w976298 : aeval z' (omega c.Λ) =
        z' (.inl (.inr (.inl 1))) * (w168633 ^ ((13 * k ^ 4 + 10 * k ^ 3 - c.E) * i) * σ (β * Θ)) := by
      simp only [omega, map_mul, map_sum, aeval_X, aeval_rename, w220495]
      congr 1
      rw [← Finset.mul_sum]
      congr 1
      rw [map_sum, Finset.mul_sum]
      simp only [map_mul]
    rw [map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, w976298]
    refine ((IsUnit.mul ?_ (w429202.pow _ |>.mul ?_)).mul ?_).mul ?_
    · exact (w429202.pow _).mul (by rw [w167856]; exact w338154)
    · rw [map_mul]; exact uβ.mul w522178
    · exact ((w429202.pow _).mul (by show IsUnit (σ (Y (.inr (.inl 0)))); rw [w817816]; exact w026888)).pow _
    · exact ((w429202.pow _).mul (by show IsUnit (σ (Y (.inr (.inl 3)))); rw [w969797]; exact w017078)).pow _
  have hc := (hu.map (WittVector.constantCoeff (p := p) (R := w080701.w702044 p))).ne_zero
  exact pow_ne_zero _ hc h0

end w439130.Flat
