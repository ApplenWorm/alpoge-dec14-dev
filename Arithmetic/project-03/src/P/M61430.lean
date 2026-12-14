module
public import P.M54001
public import P.M65490
public import P.M68946
import all P.M68946

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain w351061
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

private theorem w718310 {G : ℕ → ℕ} (hG : w767388 G) {i b m n D B : ℕ} (hm : m ≤ G^[i] b) (hn : n ≤ G^[i] b)
    (hB : B ≤ G^[i] b) (w446003 : n * D ≤ B) : w270080 m n D B ≤ G^[i + 25] b := by
  unfold w270080
  have hn1 : n + 1 ≤ G^[i + 1] b := hG.v749740 hn
  have h2 : n.factorial ^ (n + 1) ≤ G^[i + 2] b := hG.v049081 (hG.v435866 hn) hn1
  have hc : ⌈w283597 B⌉₊ + 1 ≤ G^[i + 11] b := hG.v749740 (hG.v227764 (w040764 hG hB))
  have h3 : (m + 1) * (⌈w283597 B⌉₊ + 1) * (n + 1) ≤ G^[i + 13] b :=
    hG.v904578 (hG.v904578 (hG.up (hG.v749740 hm) (by omega)) hc) (hG.up hn1 (by omega))
  have hsq : n ^ 2 ≤ G^[i + 1] b := by rw [sq]; exact hG.v904578 hn hn
  have h4 : n ^ 2 * 2 ^ n * (n * D + 1) + 1 ≤ G^[i + 4] b :=
    hG.v749740 (hG.v904578 (hG.v904578 hsq (hG.w089393 hn)) (hG.up (hG.v749740 (w446003.trans hB)) (by omega)))
  have h5 : (n ^ 2 * 2 ^ n * (n * D + 1) + 1) ^ (n + 1) ≤ G^[i + 5] b := hG.v049081 h4 (hG.up hn1 (by omega))
  exact hG.up (hG.v904578 (hG.up h2 (by omega)) (hG.v904578 h3 (hG.up h5 (by omega)))) (by omega)

theorem w979426.w146919 {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ} {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {Φ : Type} [Finite Φ] {J : ℝ} {S : w979426 F K Φ} {E : Submodule F K}
    {k m n D B : ℕ} {u : Fin m → K} (hΦ : Nat.card Φ ≤ G^[i] b) (hm : m ≤ G^[i] b) (hn : n ≤ G^[i] b)
    (hB : B ≤ G^[i] b) (hd : finrank ℚ F ≤ G^[i] b) (w446003 : n * D ≤ B) (hE : S.w026892 E k n D)
    (hu : LinearIndependent F u) (w477261 : Submodule.span F (Set.range u) = E)
    (w592256 : ∀ c (γ : Fin m → ℕ), ∑ a, γ a ≤ n → ∀ j, (w438057 F J).size
      (((S.frame c).w021049 (∏ a, (S.frame c).triv k (u a) ^ γ a)).coeff j) ≤ G^[i] b) :
    ∃ M : ℕ, Real.log M ≤ (G^[i + 40] b : ℕ) * max 1 J ∧ w984183 E (S.v922057 E k) (S.norm B k) M u := by
  classical
  have := Fintype.ofFinite Φ
  have w639603 : ∀ a, u a ∈ E := fun a => w477261 ▸ Submodule.subset_span (Set.mem_range_self a)
  have hex : ∀ c, ∃ (γ : Fin m → Fin m → ℕ) (I : Fin m → ℕ) (P : Matrix (Fin m) (Fin m) F),
      (∀ r, ∑ a, γ r a < n) ∧ (∀ a r, (w438057 F J).size (P a r) ≤ G^[i + 5] b) ∧
        ∀ (x : Fin m → F) a, x a = ∑ r, P a r * (S.frame c).w475886 k u (γ r) (I r) (∑ e, x e • u e) :=
    fun c => Frame.w451114 hG hm (hE.degree_le c) hu (fun a => hE.isBounded c _ (w639603 a)) (w592256 c)
  choose γ I P hγ hP hx using hex
  have w462571 : ∀ c a (j : ℕ), (∏ a', (S.frame c).triv k (u a') ^ (Pi.single a j : Fin m → ℕ) a') =
      (S.frame c).triv k (u a) ^ j := fun c a j => by
    rw [Fintype.prod_eq_single a fun a' h => by simp [h]]; simp
  have w579418 : ∀ c a j i, j < n → n * D < i →
      ((S.frame c).w021049 ((S.frame c).triv k (u a) ^ (j + 1))).coeff i = 0 := fun c a j i hj hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt ((((hE.isBounded c _ (w639603 a)).pow (j + 1)).w336522).trans_lt
      ((Nat.mul_le_mul_right D hj).trans_lt hi))
  have w595072 : Nat.card (Φ × Fin m × Fin n × Fin (n * D + 1)) ≤ G^[i + 4] b :=
    hG.w375862 (hG.up hΦ (by omega)) (hG.w375862 (hG.up (hG.w623132 hm) (by omega))
      (hG.w375862 (hG.up (hG.w623132 hn) (by omega)) (hG.w623132 (hG.v749740 (w446003.trans hB)))))
  have w480896 : Nat.card (Φ × Fin m × Fin m) ≤ G^[i + 5] b :=
    hG.up (hG.w375862 (hG.up hΦ (by omega)) (hG.w375862 (hG.w623132 hm) (hG.w623132 hm))) (by omega)
  obtain ⟨N₁, hN₁, w868462, hval₁, w843362⟩ := w250483 (i := i + 4) hG
    (fun q : Φ × Fin m × Fin n × Fin (n * D + 1) =>
      ((S.frame q.1).w021049 ((S.frame q.1).triv k (u q.2.1) ^ ((q.2.2.1 : ℕ) + 1))).coeff q.2.2.2)
    (hG.up hd (by omega)) w595072 fun q => by
    have := w592256 q.1 (Pi.single q.2.1 ((q.2.2.1 : ℕ) + 1))
      (by rw [Fintype.sum_eq_single q.2.1 fun a h => by simp [h]]; simp) q.2.2.2
    rw [w462571] at this
    exact hG.up this (by omega)
  obtain ⟨N₂, hN₂, w617001, hval₂, w715178⟩ := w250483 (i := i + 5) hG
    (fun q : Φ × Fin m × Fin m => P q.1 q.2.1 q.2.2) (hG.up hd (by omega)) w480896 fun q => hP q.1 q.2.1 q.2.2
  refine ⟨w270080 m n D B * N₁ ^ (n + 1) * N₂, ?_, w359338 w446003 hE hu w477261 hγ hx hN₁ hN₂
    (fun l c a j i hj => ?_) (fun v c a j i hj => ?_) (fun l c a r => hval₂ l (c, a, r)) fun v c a r => w715178 v (c, a, r)⟩
  · have hT : G^[i + 25] b + (n + 1) * G^[i + 4 + 5] b + G^[i + 5 + 5] b ≤ G^[i + 40] b :=
      hG.up (hG.v707039 (hG.v707039 le_rfl (hG.up (hG.v904578 (hG.up (hG.v749740 hn) (by omega)) le_rfl) (by omega)))
        (hG.up le_rfl (by omega))) (by omega)
    have hT' : ((G^[i + 25] b : ℕ) : ℝ) + (n + 1) * (G^[i + 4 + 5] b : ℕ) + (G^[i + 5 + 5] b : ℕ) ≤
        (G^[i + 40] b : ℕ) := by exact_mod_cast hT
    have hL : (1 : ℝ) ≤ max 1 J := le_max_left _ _
    have hn₁ : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
    have hn₂ : (0 : ℝ) < N₂ := by exact_mod_cast hN₂
    have hs : (0 : ℝ) < w270080 m n D B := by
      exact_mod_cast (show 0 < w270080 m n D B by unfold w270080; positivity)
    have w827350 : Real.log (w270080 m n D B) ≤ (G^[i + 25] b : ℕ) * max 1 J :=
      ((Real.log_le_self hs.le).trans (by exact_mod_cast w718310 hG hm hn hB w446003)).trans
        (le_mul_of_one_le_right (by positivity) hL)
    have h1 := mul_le_mul_of_nonneg_left w868462 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    push_cast
    rw [Real.log_mul (by positivity) hn₂.ne', Real.log_mul hs.ne' (by positivity), Real.log_pow]
    push_cast
    calc _ ≤ (G^[i + 25] b : ℕ) * max 1 J + (n + 1) * ((G^[i + 4 + 5] b : ℕ) * max 1 J) +
          (G^[i + 5 + 5] b : ℕ) * max 1 J := add_le_add (add_le_add w827350 h1) w617001
      _ = (((G^[i + 25] b : ℕ) : ℝ) + (n + 1) * (G^[i + 4 + 5] b : ℕ) + (G^[i + 5 + 5] b : ℕ)) * max 1 J := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hT' (by linarith)
  · by_cases hi : i ≤ n * D
    · exact hval₁ l (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [w579418 c a j i hj (by omega), mul_zero, map_zero]; exact zero_le
  · by_cases hi : i ≤ n * D
    · exact w843362 v (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [w579418 c a j i hj (by omega), map_zero]; positivity

end w439130.w250134
