import P.M23230
import P.M55824
import P.M05870

set_option autoImplicit false
noncomputable section
namespace w837530.Q
open Matrix w581521 w175273 w175273.w675311 AddSubgroup
def w252193 (F : ℕ → ℕ) : Prop := w625077 fun _ D μ₀ g r B 𝔲 e => ∀ R N, w350125 e R → 0 < N → N ≤ R → ∃ e' : v200799 D μ₀ r B 𝔲, w350125 e' (F R) ∧
  ∀ M Λ, w056784.v080436 9 g M → (F R).factorial ∣ M → e'.v854328 M Λ → ∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j
namespace w549941
open w810138 (w613553 v460876 w467740 v886128)
open w228282 (w694113 low w419489)
open w299695 (w524132 E Le)
variable {g r : ℕ}

section
variable {β : w467740 (g + r)} (p : w419489 β)
include p
theorem w742827 (j : Fin r) (a) : β.1 a (w694113 g r (.inr (.inl j))) = (1 : v460876 (g + r) ℤ) a (w694113 g r (.inr (.inl j))) := by
  have q := p j
  rw [low, mulVec_single_one] at q
  exact (congrFun q a).trans ((Pi.single_apply _ _ _).trans Matrix.one_apply.symm)
theorem w649868 (j : Fin r) (b) : β.1 (w694113 g r (.inr (.inr j))) b = (1 : v460876 (g + r) ℤ) (w694113 g r (.inr (.inr j))) b := by
  have q := congrArg (low ℤ g j ᵥ* ·) (SymplecticGroup.mem_iff'.1 β.2)
  have u : low ℤ g j ᵥ* J (Fin (g + r)) ℤ = -Pi.single (.inr (Fin.natAdd g j)) 1 := by
    rw [low, single_one_vecMul]
    ext (i | i) <;> simp [J, Matrix.one_apply, Pi.single_apply, eq_comm]
  simp only [← vecMul_vecMul, vecMul_transpose] at q
  rw [p j, u, neg_vecMul, neg_inj, single_one_vecMul] at q
  exact (congrFun q b).trans ((Pi.single_apply _ _ _).trans ((if_congr eq_comm rfl rfl).trans Matrix.one_apply.symm))
theorem v694194 {c : ℕ} (h : (c : ℚ) ≠ 0) {ε : ℤ} (o : Fin r → ε = 1) (u : ∀ i j, (c : ℤ) ∣ (w228282.w769232 β.1 - ε • (1 : v460876 g ℤ)) i j) :
    w231743 c (w391106 (c : ℚ) (v886128 β.1) - (ε : ℚ) • (1 : v460876 (g + r) ℚ)) := fun a b => by
  rw [Matrix.sub_apply, w934488 h, Matrix.smul_apply, smul_eq_mul, v886128, map_apply]
  have : (ε = 1 ∧ β.1 a b = (1 : v460876 (g + r) ℤ) a b) ∨ (∃ k : ℕ, ω g r a - ω g r b = (k + 1 : ℕ)) ∨
      ∃ i j, a = w694113 g r (.inl i) ∧ b = w694113 g r (.inl j) := by
    obtain ⟨a | a | a, rfl⟩ := (w694113 g r).surjective a <;> obtain ⟨b | b | b, rfl⟩ := (w694113 g r).surjective b
    exacts [.inr (.inr ⟨a, b, rfl, rfl⟩), .inl ⟨o b, w742827 p b _⟩, .inr (.inl ⟨0, by rw [w641236, w397828]; rfl⟩),
      .inr (.inl ⟨0, by rw [w442321, w641236]; rfl⟩), .inl ⟨o b, w742827 p b _⟩, .inr (.inl ⟨1, by rw [w442321, w397828]; rfl⟩),
      .inl ⟨o a, w649868 p a _⟩, .inl ⟨o a, w649868 p a _⟩, .inl ⟨o a, w649868 p a _⟩]
  obtain ⟨e, q⟩ | ⟨k, q⟩ | ⟨i, j, rfl, rfl⟩ := this
  · rw [e, q]
    by_cases i : a = b
    · subst i
      rw [sub_self, zpow_zero, one_apply_eq, one_apply_eq, Int.cast_one, sub_self]
      exact zero_mem _
    · rw [one_apply_ne i, one_apply_ne i, Int.cast_zero, mul_zero, mul_zero, sub_self]
      exact zero_mem _
  · rw [q, zpow_natCast, one_apply_ne fun i => by rw [i, sub_self] at q; omega]
    exact ⟨c ^ k * β.1 a b, by simp only [zsmul_eq_mul]; push_cast; ring⟩
  · obtain ⟨k, q⟩ := u i j
    have f : ∀ i, Sum.map (Fin.castAdd r) (Fin.castAdd r) i = w694113 g r (.inl i) := by rintro (i | i) <;> rfl
    rw [Matrix.sub_apply, w228282.w769232, submatrix_apply, f, f, Matrix.smul_apply, smul_eq_mul] at q
    refine ⟨k, ?_⟩
    rw [w641236, w641236, sub_eq_iff_eq_add.1 q]
    by_cases e : i = j <;> simp [Matrix.one_apply, e, mul_comm]
end
theorem den {b : ℕ} {q : ℚ} (h : w399838.w384056 b q) : q ∈ zmultiples (b.factorial : ℚ)⁻¹ := by
  obtain ⟨k, e⟩ := Nat.dvd_factorial q.den_pos h.2
  have : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (e ▸ b.factorial_ne_zero))
  refine ⟨q.num * k, ?_⟩
  simp only [zsmul_eq_mul, e]
  push_cast
  rw [← Rat.mul_den_eq_num]
  field_simp
theorem v246913 {b : ℕ} {q : ℚ} (h : w399838.w384056 b q) (a) : w399838.w384056 b (q ^ ω g r a) := by
  obtain ⟨a | a | a, rfl⟩ := (w694113 g r).surjective a
  · rw [w641236, zpow_zero]
    exact w399838.B.w942054 (B := 1) ⟨by simp, by simp⟩ (q.den_pos.trans_le h.2)
  · rwa [w442321, zpow_one]
  · rw [w397828, _root_.zpow_neg_one]
    exact w399838.B.w398112.w212495 h

variable {n : ℕ} {D : w194980 n} {μ₀ : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲)
def Φ : Matrix (w613553 (g + r) × w613553 (g + r) ⊕ Fin B.D.n) (Fin n) ℚ := fromRows (of fun p k => e.ρ (Pi.single k 1) p.1 p.2) e.α
theorem w353116 (X : w427199 n ℚ) (k a b) : (Φ e * X) (.inl (a, b)) k = e.ρ (X *ᵥ Pi.single k 1) a b := by
  rw [mulVec_single_one, pi_eq_sum_univ' (X.col k), map_sum, Matrix.sum_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact mul_comm _ _
theorem v430934 {C : Matrix (Fin n) (w613553 (g + r) × w613553 (g + r) ⊕ Fin B.D.n) ℚ} (h : Φ e * C * Φ e = Φ e) : C * Φ e = 1 := by
  rw [Matrix.mul_assoc] at h
  replace h := h.trans (Matrix.mul_one _).symm
  ext i k
  have := w675311.inj e (x := (C * Φ e) *ᵥ Pi.single k 1) (y := (1 : w427199 n ℚ) *ᵥ Pi.single k 1) (Matrix.ext fun a b => by rw [← w353116, ← w353116, h]) (by
    rw [mulVec_mulVec, mulVec_mulVec, show e.α * (C * Φ e) = e.α * (1 : w427199 n ℚ) from Matrix.ext fun a => congrFun (congrFun h (.inr a))])
  rw [mulVec_single_one, mulVec_single_one] at this
  exact congrFun this i
theorem v537254 {c d : ℚ} {G : w427199 n ℚ} {β : v460876 (g + r) ℚ} {δ : w427199 B.D.n ℚ} {ε : ℤ} (s : w231743 d (Φ e)) (i : w231743 1 G) (u : (ε : ℚ) * ε = 1)
    (y : w231743 c (β - (ε : ℚ) • (1 : v460876 (g + r) ℚ)))
    (z : w231743 c (δ - 1)) (h : w675311.v667774 e β δ G) : w231743 (c * d) (Φ e * (G - 1)) := by
  rintro (⟨a, b⟩ | a) k
  · have v : ∀ X : w427199 n ℚ, w231743 1 X → w231743 d (e.ρ (X *ᵥ Pi.single k 1)) := fun X x a b => by rw [← w353116]; exact s.w093127 x _ _
    have := zsmul_mem ((y.mul (v 1 w008213)).v121055 (((v G i).mul y).mono 1 (by rw [Int.cast_one,       one_mul, mul_comm])) a b) ε
    rw [one_mulVec, sub_mul, mul_sub, h.2, sub_sub_sub_cancel_left, mul_smul_comm, smul_mul_assoc,       mul_one, one_mul, ← smul_sub,
      Matrix.smul_apply, zsmul_eq_mul, smul_eq_mul, ← mul_assoc, u, one_mul] at this
    rwa [w353116, sub_mulVec, one_mulVec, map_sub]
  · have := z.mul (show w231743 d e.α from fun a => s (.inr a)) a k
    rwa [show (δ - 1) * e.α = e.α * (G - 1) by rw [Matrix.sub_mul, Matrix.mul_sub, h.1, Matrix.one_mul, Matrix.mul_one]] at this

theorem w079425 (a : w481439) (x : w037870) (w085240 : w399838.K.w061500) (go : w228282.w928204 9) (F : ℕ → ℕ) (f : w399838.w265480 F) : w252193 F := by
  intro n D μ₀ _ g r B 𝔲 e R N s w314287 w105562
  obtain ⟨⟨nR, -⟩, w011638, ⟨⟨b, ⟨w972062, -⟩, -⟩, -⟩, sα, w439196, -⟩ := id s
  have l : E 4 (E 1 R) ≤ F R := (w299695.w579519 4 1 R).trans_le (w029068 (m := 0) f b le_rfl)
  replace b : w524132 R := b
  have w774495 := Fact.mk (b.E 1)
  have : w675311.N.w688233 (E 1 R) (Fin n) := ⟨(Fintype.card_fin n).trans_le (nR.trans (w299695.w633640 1 R))⟩
  have : w675311.N.w688233 (E 1 R) (w613553 (g + r) × w613553 (g + r) ⊕ Fin B.D.n) := ⟨by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact w299695.w938564 b (.add (.mul (.add (.v570375 w011638) (.v570375 w011638)) (.add (.v570375 w011638) (.v570375 w011638))) (.v570375 w972062))⟩
  have w373885 : ∀ ν, w675311.N.w117227 ν (E 1 R) (Φ e) := fun ν => .w581994 (fun p k => w677880.w854427 w085240 (w439196 k) ν p.1 p.2) (w677880.w854427 w085240 sα ν)
  obtain ⟨C, hC, w782478⟩ := (w373885 0).v562041
  have hd : (E 1 (E 1 R)).factorial ≤ E 2 (E 1 R) := w299695.v791119 w774495.1 (Le.v576702 (.v570375 le_rfl))
  have d0 := (E 1 (E 1 R)).factorial_pos
  have w766889 : w231743 ((E 1 (E 1 R)).factorial : ℚ)⁻¹ (Φ e) := fun p k => den (w373885 1 p k)
  have iC : w231743 ((E 1 (E 1 R)).factorial : ℚ)⁻¹ C := fun p k => den (w782478 p k)
  generalize (E 1 (E 1 R)).factorial = d at hd d0 w766889 iC
  have hc : N * d * d ≤ E 3 (E 1 R) := w299695.v791119 w774495.1 (.mul (.mul (.v570375 (w299695.w718892 2 (w105562.trans (w299695.w633640 1 R)))) (.v570375 hd)) (.v570375 hd))
  have c0 : 0 < N * d * d := by positivity
  have ce : (d : ℚ)⁻¹ * ((N * d * d : ℕ) * (d : ℚ)⁻¹) = N := by
    have : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
    push_cast
    field_simp
  generalize N * d * d = c at hc c0 ce
  have h : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
  have h' := inv_ne_zero h
  have t : w399838.w384056 c (c : ℚ)⁻¹ := w399838.B.w398112.w212495 ⟨by simp, (Rat.den_natCast c).trans_le c0⟩
  obtain ⟨s1, s2, w624511, w886459, -, w215507⟩ := w837530.E.w923927 s (w576097 f R).le
  refine ⟨w479638 e h' (by rw [inv_inv]; exact Rat.den_natCast c), ⟨s1, s2, w624511, w886459, fun k p q => ?_, w215507⟩, fun M Λ lv w269440 G γ m i j => ?_⟩
  · have := w399838.B.w942054 (w399838.B.w564385 (w399838.B.w564385 (v246913 t p) (w677880.w854427 w085240 (w439196 k) 3 p q)) (v246913 (w399838.B.w398112.w212495 t) q))
      ((w299695.v791119 w774495.1 (.mul (.mul (.v570375 hc) (.v570375 le_rfl)) (.v570375 hc))).trans l)
    change w399838.w123946 _ (w391106 (c : ℚ)⁻¹ (e.ρ (Pi.single k 1)) p q)
    rw [w343873, v674267, v674267, mul_diagonal, diagonal_mul]
    exact w837530.E.w718058 this.1 this.2
  · obtain ⟨β, w142726, δ, mδ, r1, r2⟩ := G.2.1 γ m
    obtain ⟨κ, 𝒯, w197049⟩ := go g M lv
    have w841755 := a.b.w860498 g r M κ 𝒯 w197049
    have w335936 : (c : ℤ) ∣ M := Int.natCast_dvd_natCast.2 ((Nat.dvd_factorial c0 ((hc.trans (w299695.w848451 (by omega) _)).trans l)).trans w269440)
    have c2 : (c : ℤ) ∣ (2 * M : ℕ) := w335936.trans (Int.natCast_dvd_natCast.2 (dvd_mul_left M 2))
    obtain ⟨ε, u, o, w⟩ : ∃ ε : ℤ, (ε : ℚ) * ε = 1 ∧ (Fin r → ε = 1) ∧ ∀ i j, (c : ℤ) ∣ (w228282.w769232 β.1 - ε • (1 : v460876 g ℤ)) i j := by
      obtain w | ⟨w575353, w⟩ := (w841755.w602365 β w142726).1
      · exact ⟨1, by simp, fun _ => rfl, fun i j => by rw [one_smul]; exact c2.trans (w i j)⟩
      · exact ⟨-1, by simp, fun j => absurd j.2 (by omega), fun i j => by rw [neg_one_smul]; exact c2.trans (w i j)⟩
    obtain ⟨k, q⟩ := iC.mul (v537254 e w766889 (w881329 γ.1) u (v694194 ((w841755.mem β).1 w142726).1 h o w)
      (w981454 fun i j => w335936.trans ((((x.lv B.D M).1 δ).1 mδ).2 i j)) ⟨r1, fun y => by
        have : w391106 (c : ℚ)⁻¹⁻¹ (w391106 (c : ℚ)⁻¹ (e.ρ (γ.1.map Int.cast *ᵥ y)) * v886128 β.1) =
            w391106 (c : ℚ)⁻¹⁻¹ (v886128 β.1 * w391106 (c : ℚ)⁻¹ (e.ρ y)) := congrArg _ (r2 y)
        rwa [w283938 (inv_ne_zero h'), w283938 (inv_ne_zero h'), w554814 h', w554814 h', inv_inv] at this⟩) i j
    rw [← Matrix.mul_assoc, v430934 e hC, Matrix.one_mul, ce] at q
    refine ⟨k, Int.cast_injective (α := ℚ) ?_⟩
    simp only [zsmul_eq_mul, Matrix.sub_apply, map_apply, Matrix.one_apply] at q ⊢
    push_cast
    rw [← q, mul_comm]
end w549941
end w837530.Q
