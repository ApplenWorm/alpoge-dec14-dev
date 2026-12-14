module
public import P.M28601
public import P.M89556
public import P.M06258

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.w049159
open Polynomial w439130.V w439130.V.w618655 w439130.V.v817492 w439130.v262029.w988133.v645707.w764083
open Fintype (card)

namespace w959330

section w991617
variable {ν : Type}

theorem w250435 {ι : Type} (s : Finset ι) {d b : ℕ} (f : ι → (MvPolynomial ν ℤ)[X])
    (hf : ∀ i ∈ s, v686540 d b (f i)) : v686540 (s.card * d) (s.card * (b + d + 1)) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : v992012 0 (1 : MvPolynomial ν ℤ) := by
      simpa using w450958.w191211 (σ := ν) (g := 0) (m := 1) (by simp)
    simpa using w467643 h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h := w779533 (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact w587752 h (by ring_nf; omega) (by ring_nf; omega)

theorem w992573 {d b : ℕ} {F : (MvPolynomial ν ℤ)[X]} (hF : v686540 d b F) (k : ℕ) :
    v686540 (k * d) (k * (b + d + 1)) (F ^ k) := by
  have h := w250435 (Finset.range k) (fun _ => F) fun _ _ => hF
  simpa using h

theorem w210127 {ι : Type} (s : Finset ι) (w : ι → ℤ) (M : ι → (MvPolynomial ν ℤ)[X]) {g d b : ℕ}
    (hw : ∑ i ∈ s, (w i).natAbs ≤ 2 ^ g) (hM : ∀ i ∈ s, v686540 d b (M i)) :
    v686540 d (g + b) (∑ i ∈ s, C (MvPolynomial.C (w i)) * M i) := by
  refine ⟨natDegree_sum_le_of_forall_le s _ fun i hi => (natDegree_C_mul_le _ _).trans (hM i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_C_mul]
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_), ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact ((hM i hi).2 k).1.trans (Nat.le_add_left _ _)
  · show w450958.w526300 _ ≤ _
    refine (w450958.w856059 _ _).trans ?_
    calc ∑ i ∈ s, w450958.w526300 (MvPolynomial.C (w i) * (M i).coeff k)
        ≤ ∑ i ∈ s, (w i).natAbs * 2 ^ b := Finset.sum_le_sum fun i hi => by
          refine (w450958.w748342 _ _).trans (Nat.mul_le_mul ?_ ((hM i hi).2 k).2)
          rw [← MvPolynomial.monomial_zero', w450958.w289370]
      _ = (∑ i ∈ s, (w i).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ b := Nat.mul_le_mul_right _ hw
      _ = 2 ^ (g + b) := by rw [pow_add]

theorem w356025 {ν' : Type} {d b : ℕ} {F : (MvPolynomial ν ℤ)[X]} (hF : v686540 d b F) (f : ν → ν') :
    v686540 d b (F.map (MvPolynomial.rename f).toRingHom) :=
  ⟨(natDegree_map_le).trans hF.1, fun k => by
    rw [coeff_map]; exact w450958.w903527 (hF.2 k) f⟩

end w991617

section w156643
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : w156643 γ s (σ ⊕ Fin r))

def guard : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] := derivative 𝒮.W * ∏ l, (𝒮.A l * 𝒮.B)

omit [Fintype γ] [DecidableEq σ] in
theorem w376664 {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) :
    𝒮.v703907 c t ϑ ↔ w930919 c t ϑ 𝒮.W = 0 ∧ w930919 c t ϑ (guard 𝒮) ≠ 0 := by
  simp only [w156643.v703907, w156643.v724479, guard, w930919, eval₂_mul, eval₂_finsetProd, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies, div_ne_zero_iff]

omit [Fintype γ] [DecidableEq σ] in
theorem w259878 {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (l : σ ⊕ Fin r)
    (h : w930919 c t ϑ (guard 𝒮) ≠ 0) : w930919 c t ϑ 𝒮.B ≠ 0 := by
  simp only [guard, w930919, eval₂_mul, eval₂_finsetProd, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies] at h ⊢
  exact (h.2 l).2

def w149695 (P : MvPolynomial (σ ⊕ Fin r) ℤ) (g : ℕ) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] :=
  ∑ α ∈ P.support, C (MvPolynomial.C (P.coeff α)) * ((∏ l, 𝒮.A l ^ α l) * 𝒮.B ^ (g - α.sum fun _ e => e))

omit [Fintype γ] [DecidableEq σ] in
theorem w376422 {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (P : MvPolynomial (σ ⊕ Fin r) ℤ)
    {g : ℕ} (hP : P.totalDegree ≤ g) (hB : w930919 c t ϑ 𝒮.B ≠ 0) :
    w930919 c t ϑ (w149695 𝒮 P g) = MvPolynomial.aeval (𝒮.v724479 c t ϑ) P * w930919 c t ϑ 𝒮.B ^ g := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
  simp only [w149695, w930919, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_finsetProd, eval₂_pow]
  refine Finset.sum_congr rfl fun α hα => ?_
  have w795580 : (α.sum fun _ e => e) ≤ g := (MvPolynomial.le_totalDegree hα).trans hP
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at w795580 ⊢
  simp only [w930919] at hB
  simp only [w156643.v724479, w930919, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
    pow_sub₀ _ hB w795580]
  simp [w021680]
  field_simp

def w091458 (e : Fin s ↪ σ) (j : Fin s) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] :=
  𝒮.A (.inl (e j)) - C (MvPolynomial.X (.inr j)) * 𝒮.B

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem w903790 {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (e : Fin s ↪ σ) (j : Fin s) :
    w930919 c t ϑ (w091458 𝒮 e j) = w930919 c t ϑ (𝒮.A (.inl (e j))) - t j * w930919 c t ϑ 𝒮.B := by
  simp [w091458, w930919, w021680]

def w030506 (F : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) : (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)[X] :=
  F.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom

omit [Fintype γ] in
theorem w260628 {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (F : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) :
    w930919 (Sum.elim c Empty.elim) t ϑ (w030506 F) = w930919 c t ϑ F := by
  unfold w930919 w030506
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [w021680]
  · rcases i with i | i <;> simp [w021680]

end w156643

section Bounds
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : w156643 γ s (σ ⊕ Fin r))

omit [Fintype γ] [DecidableEq σ] in
theorem w813487 {g : ℕ} (hW : v686540 g g 𝒮.W) (hB : v686540 g g 𝒮.B) (hA : ∀ l, v686540 g g (𝒮.A l)) :
    v686540 (g + (card σ + r) * (g + g)) (g + g + (card σ + r) * (g + g + (g + 1) + (g + g) + 1) + (g + 1))
      (guard 𝒮) := by
  have h := w779533 (w587112 hW)
    (w250435 Finset.univ (fun l => 𝒮.A l * 𝒮.B) fun l _ => w779533 (hA l) hB)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h
  exact h

omit [Fintype γ] [DecidableEq σ] in
theorem w520850 {g : ℕ} (hB : v686540 g g 𝒮.B) (hA : ∀ l, v686540 g g (𝒮.A l)) {P : MvPolynomial (σ ⊕ Fin r) ℤ}
    (hP : v992012 g P) :
    v686540 ((card σ + r) * (g * g) + g * g)
      (g + ((card σ + r) * (g * (g + g + 1) + g * g + 1) + g * (g + g + 1) + ((card σ + r) * (g * g) + 1)))
      (w149695 𝒮 P g) := by
  refine w210127 _ _ _ hP.2 fun α hα => ?_
  have hle : ∀ l, α l ≤ g := fun l => (w450958.w663916 P hα l).trans hP.1
  have w728137 := w250435 Finset.univ (fun l => 𝒮.A l ^ α l) fun l _ =>
    w587752 (w992573 (hA l) (α l)) (Nat.mul_le_mul_right _ (hle l)) (Nat.mul_le_mul_right _ (hle l))
  have w462571 := w587752 (w992573 hB (g - α.sum fun _ e => e)) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have h := w779533 w728137 w462571
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h
  exact h

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem w246269 {g : ℕ} (hB : v686540 g g 𝒮.B) (hA : ∀ l, v686540 g g (𝒮.A l)) (e : Fin s ↪ σ) (j : Fin s) :
    v686540 g (g + 3) (w091458 𝒮 e j) := by
  have hX : v686540 0 1 (C (MvPolynomial.X (.inr j)) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) :=
    w467643 (w450958.w721313 _)
  have h := w779533 hX hB
  exact w118717 (w587752 (hA _) le_rfl (by omega)) (w587752 h (by omega) (by omega))

theorem w010388 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (g : ℕ) {y : ℕ} (hy : y ≤ 16 * (a + g + 2) ^ 3) :
    y ≤ G g := by
  have hx : 2 ≤ a + g + 2 := by omega
  have w306891 : 16 ≤ (a + g + 2) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (a + g + 2) ^ 4 := Nat.pow_le_pow_left hx 4
  have h7 : (a + g + 2) ^ 7 ≤ (a + g + 2) ^ ((a + 10) ^ 2) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  calc y ≤ 16 * (a + g + 2) ^ 3 := hy
    _ ≤ (a + g + 2) ^ 4 * (a + g + 2) ^ 3 := Nat.mul_le_mul_right _ w306891
    _ = (a + g + 2) ^ 7 := by ring
    _ ≤ w522146 a g := h7
    _ ≤ G g := hG.2 g

end Bounds

end w959330

open w959330 in
theorem w819945 : w566605 := by
  intro a G hG γ σ _ _ _ s r g 𝒮 ρ e ha hS
  obtain ⟨-, hW, hB, hA, hρ⟩ := hS
  have hW' : v686540 g g 𝒮.W := hW
  have hB' : v686540 g g 𝒮.B := hB
  have hA' : ∀ l, v686540 g g (𝒮.A l) := hA
  set x := a + g + 2 with w099048
  have hL : card σ + r ≤ x := by omega
  have hg : g ≤ x := by omega
  have h1 : 1 ≤ x := by omega
  have hx2 : x * x ≤ x * x * x := Nat.le_mul_of_pos_right _ h1
  have hx1 : x ≤ x * x * x := by nlinarith
  have hx0 : 1 ≤ x * x * x := by nlinarith
  have w570746 : x ^ 3 = x * x * x := by ring
  refine ⟨Fin r ⊕ Fin s, inferInstance, fun _ => w030506 (guard 𝒮),
    Sum.elim (fun i => w030506 (w149695 𝒮 (ρ i) g)) (fun j => w030506 (w091458 𝒮 e j)), fun j => ⟨?_, ?_⟩, ?_⟩
  · refine w587752 (w356025 (w813487 𝒮 hW' hB' hA') _) (w010388 hG g ?_) (w010388 hG g ?_)
    · rw [← w099048, w570746]
      calc g + (card σ + r) * (g + g) ≤ x + x * (x + x) := by gcongr
        _ ≤ 16 * (x * x * x) := by nlinarith
    · rw [← w099048, w570746]
      calc g + g + (card σ + r) * (g + g + (g + 1) + (g + g) + 1) + (g + 1)
          ≤ x + x + x * (x + x + (x + 1) + (x + x) + 1) + (x + 1) := by gcongr
        _ ≤ 16 * (x * x * x) := by nlinarith
  · rcases j with i | j
    · refine w587752 (w356025 (w520850 𝒮 hB' hA' (hρ i)) _) (w010388 hG g ?_)
        (w010388 hG g ?_)
      · rw [← w099048, w570746]
        calc (card σ + r) * (g * g) + g * g ≤ x * (x * x) + x * x := by gcongr
          _ ≤ 16 * (x * x * x) := by nlinarith
      · rw [← w099048, w570746]
        calc g + ((card σ + r) * (g * (g + g + 1) + g * g + 1) + g * (g + g + 1) + ((card σ + r) * (g * g) + 1))
            ≤ x + (x * (x * (x + x + 1) + x * x + 1) + x * (x + x + 1) + (x * (x * x) + 1)) := by gcongr
          _ ≤ 16 * (x * x * x) := by nlinarith
    · refine w587752 (w356025 (w246269 𝒮 hB' hA' e j) _) (w010388 hG g ?_)
        (w010388 hG g ?_)
      · rw [← w099048, w570746]; nlinarith
      · rw [← w099048, w570746]; nlinarith
  · intro S _ c t ϑ
    constructor
    · intro h j w547309 hD
      rw [w260628] at hD
      obtain ⟨w401770, ht⟩ := h ((w376664 𝒮 c t ϑ).2 ⟨w547309, hD⟩)
      rcases j with i | j
      · simp only [Sum.elim_inl]
        rw [w260628, w376422 𝒮 c t ϑ _ (hρ i).1 (w259878 𝒮 (.inr i) hD), w401770 i, zero_mul]
      · simp only [Sum.elim_inr]
        rw [w260628, w903790]
        have hB0 := w259878 𝒮 (.inl (e j)) hD
        have h2 := ht j
        simp only [w156643.v724479] at h2
        rw [div_eq_iff hB0] at h2
        rw [h2, sub_self]
    · intro h hreg
      obtain ⟨w547309, hD⟩ := (w376664 𝒮 c t ϑ).1 hreg
      have hD' : w930919 (Sum.elim c Empty.elim) t ϑ (w030506 (guard 𝒮)) ≠ 0 := by rwa [w260628]
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have hB0 := w259878 𝒮 (.inr i) hD
        have h2 := h (.inl i) w547309 hD'
        simp only [Sum.elim_inl] at h2
        rw [w260628, w376422 𝒮 c t ϑ _ (hρ i).1 hB0] at h2
        exact (mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ hB0)
      · have hB0 := w259878 𝒮 (.inl (e j)) hD
        have h2 := h (.inr j) w547309 hD'
        simp only [Sum.elim_inr] at h2
        rw [w260628, w903790, sub_eq_zero] at h2
        simp only [w156643.v724479]
        rw [div_eq_iff hB0, h2]
end w439130.v262029.w988133.v645707.w049159
