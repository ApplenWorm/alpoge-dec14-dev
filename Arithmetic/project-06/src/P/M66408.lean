import P.M33156

noncomputable section
namespace w439130.v819083
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.v817492 w439130.V.w618655 w439130.V.w618655.w798481
open w439130.w906888
open w439130.w906888.w487073
private theorem w881517 {ι : Type} (P : MvPolynomial ι ℤ) (i : ι) :
    ∑ a ∈ (pderiv i P).support, ((pderiv i P).coeff a).natAbs ≤
      P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  have hinj : Function.Injective fun a : ι →₀ ℕ => a + Finsupp.single i 1 :=
    add_left_injective _
  have hmem : ∀ a ∈ (pderiv i P).support, a + Finsupp.single i 1 ∈ P.support := by
    intro a ha
    rw [MvPolynomial.mem_support_iff] at ha ⊢
    intro h
    rw [coeff_pderiv, h, zero_mul] at ha
    exact ha rfl
  calc ∑ a ∈ (pderiv i P).support, ((pderiv i P).coeff a).natAbs
      ≤ ∑ a ∈ (pderiv i P).support,
          P.totalDegree * (P.coeff (a + Finsupp.single i 1)).natAbs := by
        refine Finset.sum_le_sum fun a ha => ?_
        have w795580 := le_totalDegree (hmem a ha)
        set b : ι →₀ ℕ := a + Finsupp.single i 1 with hb
        have hi : b i ≤ b.sum fun _ e => e := by
          by_cases h : i ∈ b.support
          · exact Finset.single_le_sum (f := fun j => b j) (fun _ _ => Nat.zero_le _) h
          · simp [Finsupp.notMem_support_iff.mp h]
        rw [coeff_pderiv, Int.natAbs_mul, mul_comm]
        gcongr
        have : ((a i : ℤ) + 1).natAbs = b i := by simp [hb]; omega
        rw [this]
        exact hi.trans w795580
    _ = P.totalDegree * ∑ b ∈ (pderiv i P).support.image fun a => a + Finsupp.single i 1,
          (P.coeff b).natAbs := by
        rw [← Finset.mul_sum, Finset.sum_image fun a _ b _ h => hinj h]
    _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs := by
        gcongr
        intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        exact hmem a ha

private theorem w954167 {ι : Type} {g N : ℕ} {P : MvPolynomial ι ℤ}
    (hP : P.IsHomogeneous N) (hb : v992012 g P) (i : ι) : v992012 (3 * g) (pderiv i P) := by
  have hg : g < 2 ^ g := Nat.lt_two_pow_self
  refine ⟨?_, ?_⟩
  · by_cases h0 : P = 0
    · simp [h0]
    · have := hP.totalDegree h0
      have := hP.pderiv (i := i) |>.totalDegree_le
      have := hb.1
      omega
  · calc _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs :=
          w881517 P i
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hb.1.trans hg.le) hb.2
      _ ≤ 2 ^ (3 * g) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem w586498 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : e ≤ e')
    (hH : v992012 e H) : v992012 e' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w769464 {k : ℕ} (hk : 1 ≤ k) :
    16 * w719260 3 k ≤ w719260 3 (k + 1) := by
  have ht : w719260 3 k = 2 ^ 2 ^ 2 ^ k := rfl
  have ht' : w719260 3 (k + 1) = 2 ^ (2 ^ 2 ^ k) ^ 2 := by
    change 2 ^ 2 ^ 2 ^ (k + 1) = _
    rw [pow_succ, pow_mul]
  set t := 2 ^ 2 ^ k with w709570
  have h4 : 4 ≤ t := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ t := Nat.pow_le_pow_right (by norm_num) this
  rw [ht, ht']
  calc 16 * 2 ^ t = 2 ^ (t + 4) := by rw [pow_add]; ring
    _ ≤ 2 ^ t ^ 2 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private theorem w444573 {k l : ℕ} (h : k ≤ l) : w719260 3 k ≤ w719260 3 l := by
  change 2 ^ 2 ^ 2 ^ k ≤ 2 ^ 2 ^ 2 ^ l
  exact Nat.pow_le_pow_right (by norm_num)
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h))

private theorem w135589 {k y : ℕ} (h : y ≤ 2 ^ k) : 2 ^ y ≤ w719260 3 k := by
  change 2 ^ y ≤ 2 ^ 2 ^ 2 ^ k
  exact Nat.pow_le_pow_right (by norm_num) (h.trans
    (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le))

private theorem w255264 (u : ℕ) (hu : 1 ≤ u) :
    10 ^ 15 * ((4 * u ^ 2 + 1) ^ 3 + 1) ^ 5 + 1 ≤ 10 ^ 26 * u ^ 30 := by
  have h1 : 4 * u ^ 2 + 1 ≤ 5 * u ^ 2 := by nlinarith [Nat.one_le_pow 2 u hu]
  have w911673 : 1 ≤ u ^ 6 := Nat.one_le_pow 6 u hu
  have h2 : (4 * u ^ 2 + 1) ^ 3 + 1 ≤ 126 * u ^ 6 := by
    have := Nat.pow_le_pow_left h1 3
    have e : (5 * u ^ 2) ^ 3 = 125 * u ^ 6 := by ring
    omega
  have h3 : ((4 * u ^ 2 + 1) ^ 3 + 1) ^ 5 ≤ 126 ^ 5 * u ^ 30 := by
    have := Nat.pow_le_pow_left h2 5
    have e : (126 * u ^ 6) ^ 5 = 126 ^ 5 * u ^ 30 := by ring
    omega
  have w687945 : 1 ≤ u ^ 30 := Nat.one_le_pow 30 u hu
  nlinarith

private theorem w815668 (u : ℕ) (hu : 1 ≤ u) :
    270 * u ^ 3 + u + 63 ≤ 10 ^ 15 * ((4 * u ^ 2 + 1) ^ 3 + 1) ^ 5 := by
  have hk : u ≤ (4 * u ^ 2 + 1) ^ 3 + 1 := by
    have : u ≤ 4 * u ^ 2 + 1 := by nlinarith
    have : 4 * u ^ 2 + 1 ≤ (4 * u ^ 2 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    omega
  have h5 : u ^ 3 ≤ ((4 * u ^ 2 + 1) ^ 3 + 1) ^ 5 :=
    (Nat.pow_le_pow_left hk 3).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h3 : u ≤ u ^ 3 := Nat.le_self_pow (by norm_num) _
  have h1 : 1 ≤ u ^ 3 := Nat.one_le_pow 3 u hu
  nlinarith

private theorem w461879 (w947525 : w575420) {u k : ℕ} (hk : u + 63 ≤ k) :
    (w522146 0)^[9] u ≤ w719260 3 k := by
  have h : (w522146 0)^[9] u ≤ (u + 2) ^ 11 ^ 18 := by
    simpa using (w947525 0).2.1 9 u
  refine h.trans ?_
  have hu2 : u + 2 ≤ 2 ^ (u + 1) := Nat.lt_two_pow_self
  have w895711 : 11 ^ 18 ≤ 2 ^ 63 := by norm_num
  calc (u + 2) ^ 11 ^ 18 ≤ (2 ^ (u + 1)) ^ 11 ^ 18 := Nat.pow_le_pow_left hu2 _
    _ = 2 ^ ((u + 1) * 11 ^ 18) := by rw [← pow_mul]
    _ ≤ w719260 3 k := by
        refine w135589 ?_
        calc (u + 1) * 11 ^ 18 ≤ 2 ^ u * 2 ^ 63 := Nat.mul_le_mul Nat.lt_two_pow_self w895711
          _ = 2 ^ (u + 63) := by rw [pow_add]
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

private theorem w726331 (w947525 : w575420) (g : ℕ) :
    2 * (w719260 3 (10 ^ 15 * ((4 * (g + 1) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1 + (w522146 0)^[9] (g + 1) + 1 +
      2 ^ (10 * (3 * g + 2) ^ 3)) ≤ w719260 3 (10 ^ 26 * (g + 1) ^ 30) := by
  have hA1 := w255264 (g + 1) (by omega)
  have hAs := w815668 (g + 1) (by omega)
  have hC : 10 * (3 * g + 2) ^ 3 ≤ 270 * (g + 1) ^ 3 := by
    have := Nat.pow_le_pow_left (by omega : 3 * g + 2 ≤ 3 * (g + 1)) 3
    have e : (3 * (g + 1)) ^ 3 = 27 * (g + 1) ^ 3 := by ring
    omega
  generalize 10 ^ 15 * ((4 * (g + 1) ^ 2 + 1) ^ 3 + 1) ^ 5 = A at hA1 hAs ⊢
  generalize 10 ^ 26 * (g + 1) ^ 30 = B at hA1 ⊢
  generalize 10 * (3 * g + 2) ^ 3 = c at hC ⊢
  have w690464 : (w522146 0)^[9] (g + 1) ≤ w719260 3 A := w461879 w947525 (by omega)
  have hCE : 2 ^ c ≤ w719260 3 A :=
    w135589 ((show c ≤ A by omega).trans Nat.lt_two_pow_self.le)
  have w374189 : 16 * w719260 3 A ≤ w719260 3 B :=
    (w769464 (by omega)).trans (w444573 (by omega))
  have w400209 : 1 ≤ w719260 3 A := Nat.one_le_two_pow
  omega

private theorem w816573 (hS : w155274) (F : Type) [Field F] [NumberField F]
    {A C T : ℕ} (h : 2 * (A + C) ≤ T) : 2 * (v088870 A F + (C : ℝ)) ≤ v088870 T F := by
  obtain ⟨-, hs⟩ := hS F
  obtain ⟨-, hA, hmono⟩ := hs A
  obtain ⟨h1, hT, -⟩ := hs T
  have w074880 : w067547 A F ≤ w067547 T F := hmono T (by omega)
  rw [hA, hT]
  have hcast : 2 * ((A : ℝ) + C) ≤ T := by exact_mod_cast h
  have w671926 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have w819175 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left w074880 w671926, mul_le_mul_of_nonneg_left h1 w819175,
    mul_le_mul_of_nonneg_right hcast (zero_le_one.trans h1)]

theorem w267328 : w038804 := by
  intro hS w947525 w309070 hquot w564680 w694793 hframes g n N Φ hN hΦ hb w387345 F _ _ x hx h0
  classical
  have w120671 : Φ ≠ 0 := by
    rintro rfl
    have := congrFun (w387345 1 fun i => by simp) none
    simp at this
  have w762611 : N ≤ g := (hΦ.totalDegree w120671).symm.le.trans hb.1
  have w424931 : v155653 0 (w522146 0) (w522146 0)^[9] := ⟨(w947525 0).1, fun _ => le_rfl⟩
  have hG : Monotone (w522146 0)^[9] := (w947525 0).1.1.iterate 9
  have hgb := w564680 hS _ _ hG (w309070 0 _ _ w424931) (hquot hS _ hframes) g n N Φ (by omega)
    hΦ hb F x hx h0
  have hc := w726331 w947525 g
  beta_reduce at hgb ⊢
  generalize w719260 3 (10 ^ 15 * ((4 * (g + 1) ^ 2 + 1) ^ 3 + 1) ^ 5) = E at hgb hc
  generalize (w522146 0)^[9] (g + 1) = K at hgb hc
  generalize w719260 3 (10 ^ 26 * (g + 1) ^ 30) = T at hc ⊢
  rcases hgb with ⟨H, k, w152520, w119781, w954584, w708344⟩ | hgb
  · refine Or.inl ⟨H, k, w152520, w119781, w586498 ?_ w954584, w708344⟩
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ two_pos) |>.trans hc
  right
  have hfh := w694793 (3 * g) (N - 1) (Option (Fin n)) (Option (Fin n)) (fun i => pderiv i Φ)
    (by simp; omega) (fun i => ⟨hΦ.pderiv, w954167 hΦ hb i⟩) w387345 F x
  beta_reduce at hfh
  have hx0 := logHeight_nonneg x
  have hN1 : (n : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N - 1)
  have w807147 := mul_le_mul_of_nonneg_right hN1 hx0
  generalize 2 ^ (10 * (3 * g + 2) ^ 3) = C at hfh hc
  have w285666 := w816573 hS F hc
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hdt := mul_le_mul_of_nonneg_left w285666 hd
  nlinarith

end w439130.v819083
