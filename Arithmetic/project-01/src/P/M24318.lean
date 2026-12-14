module
public import P.M26096
public import P.M66904

@[expose] public section

noncomputable section

namespace w439130.w611278.Dual.w965863

open Module Polynomial
open scoped NNReal

theorem w296099 {k : Type} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p] {α : k}
    (hα : ∀ b : k, b ^ p ≠ α) (b : Fin p → k) {j₀ : Fin p} (w095346 : b j₀ ≠ 0) :
    ∑ j, b j ^ p * α ^ (j : ℕ) ≠ 0 := by
  intro hsum
  let K : Subfield k := (frobenius k p).fieldRange
  let w857491 : k → K := fun x => ⟨x ^ p, x, by rw [frobenius_def]⟩
  have w683248 : ∀ x, algebraMap K k (w857491 x) = x ^ p := fun x => rfl
  have hirr : Irreducible (X ^ p - C (w857491 α)) := by
    apply X_pow_sub_C_irreducible_of_prime hp.out
    rintro ⟨_, c, rfl⟩ h
    apply hα c
    have h' := congrArg Subtype.val h
    simp only [SubmonoidClass.coe_pow, w857491] at h'
    apply frobenius_inj k p
    simpa [frobenius_def] using h'
  have w295639 : (X ^ p - C (w857491 α)).Monic := monic_X_pow_sub_C _ hp.out.ne_zero
  have w432456 : aeval α (X ^ p - C (w857491 α)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, w683248, sub_self]
  have hint : IsIntegral K α := ⟨_, w295639, w432456⟩
  have w159613 := minpoly.eq_of_irreducible_of_monic hirr w432456 w295639
  let Q : K[X] := ∑ j : Fin p, C (w857491 (b j)) * X ^ (j : ℕ)
  have hQ : aeval α Q = 0 := by
    simpa only [Q, map_sum, map_mul, aeval_C, map_pow, aeval_X, w683248] using hsum
  have w894379 : Q.coeff j₀ = w857491 (b j₀) := by
    simp only [Q, finset_sum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      rw [if_neg]
      exact fun h => hj (Fin.ext h.symm)
    · simp
  have w307765 : Q ≠ 0 := by
    intro h
    rw [h, coeff_zero] at w894379
    apply w095346
    have h2 := congrArg Subtype.val w894379
    simp only [ZeroMemClass.coe_zero, w857491] at h2
    exact pow_eq_zero_iff hp.out.ne_zero |>.1 h2.symm
  have hdvd : minpoly K α ∣ Q := minpoly.dvd K α hQ
  have hle := natDegree_le_of_dvd hdvd w307765
  rw [← w159613, natDegree_X_pow_sub_C] at hle
  have hlt : Q.degree < p := degree_sum_fin_lt _
  have := natDegree_lt_iff_degree_lt w307765 |>.2 hlt
  omega

theorem w017828 {E : Type} [Field E] (w : Valuation E ℝ≥0) {p : ℕ} (hp : p.Prime)
    (hwp : w p < 1) {u : E} (hu : w u ≤ 1) (hnp : ∀ t, 1 ≤ w (u - t ^ p)) (a : Fin p → E)
    (ha : ∀ j, w (a j) ≤ 1) {j₀ : Fin p} (w095346 : w (a j₀) = 1) : 1 ≤ w (∑ j, a j ^ p * u ^ (j : ℕ)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_contra hlt
  push_neg at hlt
  let O := w.valuationSubring
  let res : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  have hres : ∀ x : O, res x = 0 ↔ w x < 1 := fun x => by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  haveI : CharP (IsLocalRing.ResidueField O) p := by
    rw [CharP.charP_iff_prime_eq_zero hp]
    have := (hres (p : O)).2 (by simpa using hwp)
    simpa using this
  let w736026 : O := ⟨u, hu⟩
  let w654381 : Fin p → O := fun j => ⟨a j, ha j⟩
  have hα : ∀ b, b ^ p ≠ res w736026 := by
    intro b hb
    obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective b
    have h0 : res (w736026 - t ^ p) = 0 := by rw [map_sub, map_pow, hb, sub_self]
    have := (hres _).1 h0
    have h1 := hnp t
    push_cast [w736026] at this
    exact absurd h1 (not_le.2 this)
  have w055743 : res (w654381 j₀) ≠ 0 := by
    rw [Ne, hres]
    simp [w654381, w095346]
  apply w296099 hα (fun j => res (w654381 j)) w055743
  have h0 : res (∑ j, w654381 j ^ p * w736026 ^ (j : ℕ)) = 0 := by
    rw [hres]
    convert hlt using 2
    simp [w654381, w736026]
  simpa [map_sum] using h0

section w177257

variable {E F : Type} [Field E] [Field F] [Algebra E F] (v : Valuation F ℝ≥0) {p : ℕ}

theorem w805026 {R : Type} [Ring R] (w : Valuation R ℝ≥0) (n : ℕ) : w n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact le_trans (Valuation.map_add w _ _) (max_le ih (by simp))

theorem w743542 {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (n : ℕ) : v (x ^ n - y ^ n) ≤ v (x - y) := by
  rw [← geom_sum₂_mul, map_mul]
  calc _ ≤ 1 * v (x - y) := by
        gcongr
        exact Valuation.map_sum_le v fun i _ => by
          rw [map_mul, map_pow, map_pow]
          exact mul_le_one' (pow_le_one₀ zero_le hx) (pow_le_one₀ zero_le hy)
    _ = _ := one_mul _

theorem w411125 {y u : F} (β : ℕ → F) (hp : 0 < p) (hβ : ∀ j < p, v (β j) < 1) (hu : v u ≤ 1)
    (hy : y ^ p + ∑ j ∈ Finset.range p, β j * y ^ j = u) : v y ≤ 1 := by
  by_contra h
  push_neg at h
  have hy0 : v y ^ p ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one h))
  have hs : v (∑ j ∈ Finset.range p, β j * y ^ j) < v y ^ p :=
    Valuation.map_sum_lt v hy0 fun j hj => by
      rw [map_mul, map_pow]
      calc v (β j) * v y ^ j < 1 * v y ^ j :=
            mul_lt_mul_of_pos_right (hβ j (Finset.mem_range.1 hj)) (pow_pos (lt_trans zero_lt_one h) _)
        _ = v y ^ j := one_mul _
        _ ≤ v y ^ p := pow_le_pow_right₀ h.le (Finset.mem_range.1 hj).le
  have hyp : y ^ p = u - ∑ j ∈ Finset.range p, β j * y ^ j := by rw [← hy]; ring
  have : v (y ^ p) < v y ^ p := by
    rw [hyp]
    exact lt_of_le_of_lt (Valuation.map_sub v _ _) (max_lt (lt_of_le_of_lt hu (one_lt_pow₀ h hp.ne')) hs)
  rw [map_pow] at this
  exact lt_irrefl _ this

theorem w574911 {y u : F} (β : ℕ → F) (hβ : ∀ j < p, v (β j) < 1)
    (hy : y ^ p + ∑ j ∈ Finset.range p, β j * y ^ j = u) (hy1 : v y ≤ 1) : v (y ^ p - u) < 1 := by
  have : y ^ p - u = -∑ j ∈ Finset.range p, β j * y ^ j := by rw [← hy]; ring
  rw [this, Valuation.map_neg]
  exact Valuation.map_sum_lt v one_ne_zero fun j hj => by
    rw [map_mul, map_pow]
    calc v (β j) * v y ^ j ≤ v (β j) * 1 := by gcongr; exact pow_le_one₀ zero_le hy1
      _ < 1 := by rw [mul_one]; exact hβ j (Finset.mem_range.1 hj)

theorem w599906 (hp : p.Prime) (hvp : v p < 1) {ι : Type} (s : Finset ι) (x : ι → F)
    (hx : ∀ i ∈ s, v (x i) ≤ 1) : v ((∑ i ∈ s, x i) ^ p - ∑ i ∈ s, x i ^ p) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_pow_prime_eq hp]
    have hs : v (∑ j ∈ s, x j) ≤ 1 := Valuation.map_sum_le v fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have hxi : v (x i) ≤ 1 := hx i (Finset.mem_insert_self i s)
    have w220781 := ih fun j hj => hx j (Finset.mem_insert_of_mem hj)
    set S := ∑ j ∈ s, x j
    set R := ∑ k ∈ Finset.Ioo 0 p, x i ^ (k - 1) * S ^ (p - k - 1) * ((p.choose k / p : ℕ) : F)
    have hR : v R ≤ 1 := Valuation.map_sum_le v fun k _ => by
      rw [map_mul, map_mul, map_pow, map_pow]
      exact mul_le_one' (mul_le_one' (pow_le_one₀ zero_le hxi) (pow_le_one₀ zero_le hs))
        (w805026 v _)
    have w220495 : v ((p : F) * x i * S * R) < 1 := by
      rw [map_mul, map_mul, map_mul]
      calc v (p : F) * v (x i) * v S * v R ≤ v (p : F) * 1 * 1 * 1 := by gcongr
        _ < 1 := by simpa using hvp
    have : x i ^ p + S ^ p + (p : F) * x i * S * R - (x i ^ p + ∑ j ∈ s, x j ^ p) =
        (S ^ p - ∑ j ∈ s, x j ^ p) + (p : F) * x i * S * R := by ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_add v _ _) (max_lt w220781 w220495)

theorem w366872 (hp : p.Prime) (hvp : v p < 1) {y : F} {u : E} (β : ℕ → F)
    (hβ : ∀ j < p, v (β j) < 1) (hy : y ^ p + ∑ j ∈ Finset.range p, β j * y ^ j = algebraMap E F u)
    (hu : v (algebraMap E F u) ≤ 1) (hnp : ∀ t : E, 1 ≤ v (algebraMap E F (u - t ^ p))) (a : Fin p → E)
    (j : Fin p) : v (algebraMap E F (a j)) ≤ v (∑ k, algebraMap E F (a k) * y ^ (k : ℕ)) := by
  have hy1 := w411125 v β hp.pos hβ hu hy
  have w003997 := w574911 v β hβ hy hy1
  obtain ⟨j₀, -, w095346⟩ := Finset.exists_max_image Finset.univ (fun k => v (algebraMap E F (a k)))
    ⟨j, Finset.mem_univ _⟩
  by_cases h0 : a j₀ = 0
  · have := w095346 j (Finset.mem_univ _)
    rw [h0, map_zero, map_zero] at this
    rw [le_antisymm this zero_le]
    exact zero_le
  set b : Fin p → E := fun k => a k / a j₀ with w860044
  have w961853 : v (algebraMap E F (a j₀)) ≠ 0 := by simpa using h0
  have hF0 : algebraMap E F (a j₀) ≠ 0 := by simpa using h0
  have hsum : ∑ k, algebraMap E F (a k) * y ^ (k : ℕ) =
      algebraMap E F (a j₀) * ∑ k, algebraMap E F (b k) * y ^ (k : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [w860044, map_div₀]
    field_simp
  have hb : ∀ k, v (algebraMap E F (b k)) ≤ 1 := fun k => by
    simp only [w860044, map_div₀]
    exact div_le_one_of_le₀ (w095346 k (Finset.mem_univ _)) zero_le
  have hbj : v (algebraMap E F (b j₀)) = 1 := by simp [w860044, h0]
  have key : 1 ≤ v (∑ k, algebraMap E F (b k) * y ^ (k : ℕ)) := by
    by_contra hlt
    push_neg at hlt
    set x := ∑ k, algebraMap E F (b k) * y ^ (k : ℕ) with hx
    have h1 := w017828 (v.comap (algebraMap E F)) hp (by simpa using hvp) (by simpa using hu)
      (by simpa using hnp) b (by simpa using hb) (j₀ := j₀) (by simpa using hbj)
    have w220495 : ∀ k ∈ Finset.univ, v (algebraMap E F (b k) * y ^ (k : ℕ)) ≤ 1 := fun k _ => by
      rw [map_mul, map_pow]
      exact mul_le_one' (hb k) (pow_le_one₀ zero_le hy1)
    have h2 := w599906 v hp hvp Finset.univ (fun k => algebraMap E F (b k) * y ^ (k : ℕ)) w220495
    have h3 : v (∑ k, (algebraMap E F (b k) * y ^ (k : ℕ)) ^ p -
        ∑ k, algebraMap E F (b k) ^ p * algebraMap E F u ^ (k : ℕ)) < 1 := by
      rw [← Finset.sum_sub_distrib]
      refine Valuation.map_sum_lt v one_ne_zero fun k _ => ?_
      rw [mul_pow, ← pow_mul, mul_comm (k : ℕ) p, pow_mul, ← mul_sub, map_mul, map_pow]
      calc v (algebraMap E F (b k)) ^ p * v ((y ^ p) ^ (k : ℕ) - algebraMap E F u ^ (k : ℕ))
          ≤ 1 * v (y ^ p - algebraMap E F u) := by
            gcongr
            · exact pow_le_one₀ zero_le (hb k)
            · exact w743542 v (by rw [map_pow]; exact pow_le_one₀ zero_le hy1) hu k
        _ < 1 := by rw [one_mul]; exact w003997
    have h4 : v (x ^ p) < 1 := by
      rw [map_pow]
      exact pow_lt_one₀ zero_le hlt hp.ne_zero
    have h5 : ∑ k, algebraMap E F (b k) ^ p * algebraMap E F u ^ (k : ℕ) =
        x ^ p - (x ^ p - ∑ k, (algebraMap E F (b k) * y ^ (k : ℕ)) ^ p) -
          (∑ k, (algebraMap E F (b k) * y ^ (k : ℕ)) ^ p -
            ∑ k, algebraMap E F (b k) ^ p * algebraMap E F u ^ (k : ℕ)) := by ring
    have w911673 : v (∑ k, algebraMap E F (b k) ^ p * algebraMap E F u ^ (k : ℕ)) < 1 := by
      rw [h5]
      refine lt_of_le_of_lt (Valuation.map_sub v _ _) (max_lt ?_ h3)
      exact lt_of_le_of_lt (Valuation.map_sub v _ _) (max_lt h4 h2)
    have h7 : ∑ k, algebraMap E F (b k) ^ p * algebraMap E F u ^ (k : ℕ) =
        algebraMap E F (∑ k, b k ^ p * u ^ (k : ℕ)) := by simp [map_sum]
    rw [h7] at w911673
    exact absurd h1 (not_le.2 (by simpa using w911673))
  calc v (algebraMap E F (a j)) ≤ v (algebraMap E F (a j₀)) := w095346 j (Finset.mem_univ _)
    _ = v (algebraMap E F (a j₀)) * 1 := (mul_one _).symm
    _ ≤ v (algebraMap E F (a j₀)) * v (∑ k, algebraMap E F (b k) * y ^ (k : ℕ)) := by gcongr
    _ = _ := by rw [hsum, map_mul]

theorem w145535 (hfin : finrank E F = p) (hp : 0 < p) {y : F}
    (hind : ∀ a : Fin p → E, ∑ k, algebraMap E F (a k) * y ^ (k : ℕ) = 0 → ∀ k, a k = 0) (x : F) :
    ∃ a : Fin p → E, x = ∑ k, algebraMap E F (a k) * y ^ (k : ℕ) := by
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos (hfin ▸ hp)
  have hli : LinearIndependent E (fun k : Fin p => y ^ (k : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    exact hind g (by simpa [Algebra.smul_def] using hg)
  have w477261 := hli.span_eq_top_of_card_eq_finrank' (by simp [hfin])
  have hx : x ∈ Submodule.span E (Set.range fun k : Fin p => y ^ (k : ℕ)) := w477261 ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hx
  exact ⟨a, by rw [← ha]; simp [Algebra.smul_def]⟩

theorem w624597 (σ : F ≃ₐ[E] F) {y : F} (hy1 : v y ≤ 1) (hσ1 : v (σ y) ≤ 1) {d e : ℝ≥0}
    (hd : v (σ y - y) * e ≤ d) (x : F) (a : Fin p → E) (hx : x = ∑ k, algebraMap E F (a k) * y ^ (k : ℕ))
    (ha : ∀ k, v (algebraMap E F (a k)) ≤ v x) : v (σ x - x) * e ≤ d * v x := by
  have w507174 : σ x - x = ∑ k, algebraMap E F (a k) * (σ y ^ (k : ℕ) - y ^ (k : ℕ)) := by
    conv_lhs => rw [hx]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, AlgEquiv.commutes]
    ring
  have hle : v (σ x - x) ≤ v x * v (σ y - y) := by
    rw [w507174]
    exact Valuation.map_sum_le v fun k _ => by
      rw [map_mul]
      exact mul_le_mul' (ha k) (w743542 v hσ1 hy1 k)
  calc v (σ x - x) * e ≤ v x * v (σ y - y) * e := by gcongr
    _ = v x * (v (σ y - y) * e) := mul_assoc _ _ _
    _ ≤ v x * d := by gcongr
    _ = d * v x := mul_comm _ _

end w177257

theorem w708520 (hP : w112822) (hF : w880081) : w009165 := by
  intro w768197 w095606 E F _ _ _ _ _ _ s v g T i z ζ c σ hfin w225198 hframe hnp hζ w745958 hc1 hz w042980 w401600
  set p := s.p with w218842
  have hp : p.Prime := s.prime
  have w982772 : s.v (ζ - 1) ^ (p - 1) = s.v p := ((w095606 s).2.2.2 p ζ hp hζ).1
  have hconst : ∀ c' : w687479, v (algebraMap w687479 F c') = s.v c' := fun c' => by
    rw [IsScalarTower.algebraMap_apply w687479 E F c']
    exact w225198.const c'
  have hcpos : 0 < s.v c := lt_of_le_of_lt zero_le w745958
  set cF := algebraMap w687479 F c with w573294
  have hcF : cF ≠ 0 := by
    intro h
    have := hconst c
    rw [← w573294, h, map_zero] at this
    exact (ne_of_gt hcpos) this.symm
  set y := (z - 1) / cF with w198322
  let β : ℕ → w687479 := fun j => if j = 0 then 0 else (p.choose j : w687479) * c ^ j / c ^ p
  have hzy : z = cF * y + 1 := by rw [w198322]; field_simp; ring
  have hrel : y ^ p + ∑ j ∈ Finset.range p, algebraMap w687479 F (β j) * y ^ j = algebraMap E F (T i) := by
    have w427748 : z ^ p = ∑ j ∈ Finset.range (p + 1), (cF * y) ^ j * (p.choose j : F) := by
      rw [hzy, add_pow]
      simp only [one_pow, mul_one]
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one] at w427748
    have hsplit : ∑ j ∈ Finset.range p, (cF * y) ^ j * (p.choose j : F) =
        1 + cF ^ p * ∑ j ∈ Finset.range p, algebraMap w687479 F (β j) * y ^ j := by
      have w360128 : 0 ∈ Finset.range p := Finset.mem_range.2 hp.pos
      have w220495 : ∀ j ∈ (Finset.range p).erase 0,
          (cF * y) ^ j * (p.choose j : F) = cF ^ p * (algebraMap w687479 F (β j) * y ^ j) := by
        intro j hj
        have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
        have hcp : cF ^ p ≠ 0 := pow_ne_zero _ hcF
        simp only [β, hj0, ↓reduceIte, map_div₀, map_mul, map_pow, map_natCast, ← w573294]
        field_simp
        ring
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ w360128,
        ← Finset.add_sum_erase (Finset.range p) (fun j => cF ^ p * (algebraMap w687479 F (β j) * y ^ j)) w360128,
        Finset.sum_congr rfl w220495]
      simp [β]
    rw [hsplit, mul_pow] at w427748
    refine mul_left_cancel₀ (pow_ne_zero p hcF) ?_
    linear_combination w042980 - w427748
  have hβ : ∀ j < p, v (algebraMap w687479 F (β j)) < 1 := by
    intro j hj
    rw [hconst]
    by_cases h0 : j = 0
    · simp [β, h0]
    simp only [β, h0, if_false, map_div₀, map_mul, map_pow]
    rw [div_lt_one (pow_pos hcpos _)]
    have hch : s.v (p.choose j : w687479) ≤ s.v p := by
      obtain ⟨m, hm⟩ := hp.dvd_choose_self h0 hj
      rw [hm, Nat.cast_mul, map_mul]
      calc _ ≤ s.v p * 1 := by gcongr; exact w805026 s.v m
        _ = _ := mul_one _
    have w710571 : s.v p < s.v c ^ (p - 1) := by
      rw [← w982772]
      exact pow_lt_pow_left₀ w745958 zero_le (by have := hp.two_le; omega)
    have hcj : s.v c ^ j ≤ s.v c := pow_le_of_le_one zero_le hc1 h0
    calc s.v (p.choose j : w687479) * s.v c ^ j ≤ s.v p * s.v c := by gcongr
      _ < s.v c ^ (p - 1) * s.v c := mul_lt_mul_of_pos_right w710571 hcpos
      _ = s.v c ^ p := by rw [← pow_succ]; congr 1; have := hp.two_le; omega
  have hvp : v (p : F) < 1 := by
    rw [← map_natCast (algebraMap w687479 F), hconst]
    exact s.lt
  have hu : v (algebraMap E F (T i)) ≤ 1 := hframe.mem i
  have w685657 := w366872 v hp hvp (fun j => algebraMap w687479 F (β j)) hβ hrel hu hnp
  have hy1 : v y ≤ 1 := w411125 v (fun j => algebraMap w687479 F (β j)) hp.pos hβ hu hrel
  have hind : ∀ a : Fin p → E, ∑ k, algebraMap E F (a k) * y ^ (k : ℕ) = 0 → ∀ k, a k = 0 := by
    intro a ha k
    have := w685657 a k
    rw [ha, map_zero] at this
    exact (algebraMap E F).injective (by simpa using this)
  have w477261 := w145535 hfin hp.pos hind
  have hsup : ∀ a : Fin p → E, v (∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) =
      Finset.univ.sup fun j => v (algebraMap E F (a j)) := by
    intro a
    refine le_antisymm (Valuation.map_sum_le v fun k _ => ?_) (Finset.sup_le fun k _ => w685657 a k)
    rw [map_mul, map_pow]
    calc v (algebraMap E F (a k)) * v y ^ (k : ℕ) ≤ v (algebraMap E F (a k)) * 1 := by
          gcongr; exact pow_le_one₀ zero_le hy1
      _ ≤ _ := by rw [mul_one]; exact Finset.le_sup (f := fun j => v (algebraMap E F (a j))) (Finset.mem_univ k)
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos (hfin ▸ hp.pos)
  have w617200 : σ cF = cF := by
    rw [w573294, IsScalarTower.algebraMap_apply w687479 E F c]
    exact σ.commutes _
  have w180603 : σ y - y = algebraMap w687479 F (ζ - 1) * z / cF := by
    rw [w198322, map_div₀, map_sub, map_one, w617200, w401600, map_sub, map_one]
    field_simp
    ring
  have w724097 : v (σ y - y) = s.v (ζ - 1) / s.v c := by
    rw [w180603, map_div₀, map_mul, hconst, hz, w573294, hconst, mul_one]
  have hσ1 : v (σ y) ≤ 1 := by
    have : σ y = y + (σ y - y) := by ring
    rw [this]
    refine le_trans (Valuation.map_add v _ _) (max_le hy1 ?_)
    rw [w724097]
    exact div_le_one_of_le₀ w745958.le zero_le
  refine ⟨hP E F s v p y β (T i) hp.pos w225198 hrel w477261 hsup,
    hF E F v g p T i y β w768197 inferInstance hframe hy1 (fun j hj => (hβ j hj).le) hrel ?_, ?_⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := w477261 x
    exact ⟨a, rfl, fun j => le_trans (w685657 a j) hx⟩
  · intro x
    obtain ⟨a, ha⟩ := w477261 x
    refine w624597 v σ hy1 hσ1 (le_of_eq ?_) x a ha fun k => ha ▸ w685657 a k
    rw [w724097, div_mul_cancel₀ _ (ne_of_gt hcpos)]

public theorem _root_.w439130.w611278.Dual.w909970 : w009165 := w708520 w516909 w619868

end w439130.w611278.Dual.w965863
