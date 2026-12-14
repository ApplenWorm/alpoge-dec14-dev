module
public import P.M58928
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w364882
open MvPolynomial w439130.V.w618655 Fintype
open scoped Nat Matrix

private theorem w175792 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

private theorem w285555 {σ : Type} {g : ℕ} : v992012 g (0 : MvPolynomial σ ℤ) := by
  obtain ⟨-, h, -⟩ := w951798 σ σ g g 0 0
  exact h

private theorem w218958 {q : ℚ} {n : ℕ} (h : q.den ∣ n) : ∃ k : ℤ, (n : ℚ) * q = k := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t * q.num, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

private theorem w945905 {σ : Type} (p : MvPolynomial σ ℚ) {n : ℕ} (h : ∀ c ∈ p.coeffs, c.den ∣ n) :
    n • p ∈ Set.range (map (Int.castRingHom ℚ)) := by
  rw [mem_range_map_iff_coeffs_subset]
  intro c hc
  obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hc
  rw [coeff_smul, nsmul_eq_mul]
  by_cases hm : p.coeff m = 0
  · exact ⟨0, by simp [hm]⟩
  · obtain ⟨k, hk⟩ := w218958 (h _ (coeff_mem_coeffs m hm))
    exact ⟨k, by simp [hk]⟩

private theorem w941023 {σ κ : Type} [Finite κ] (z : κ → MvPolynomial σ ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ z' : κ → MvPolynomial σ ℤ, ∀ j, w110843 ℚ (z' j) = n • z j := by
  classical
  have := Fintype.ofFinite κ
  set n := ∏ j, ∏ c ∈ (z j).coeffs, c.den
  refine ⟨n, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun c _ => c.den_ne_zero
  · have h : ∀ j, n • z j ∈ Set.range (map (Int.castRingHom ℚ)) := fun j =>
      w945905 _ fun c hc =>
        (Finset.dvd_prod_of_mem _ hc).trans (Finset.dvd_prod_of_mem (fun j => ∏ c ∈ (z j).coeffs, c.den)
          (Finset.mem_univ j))
    exact ⟨fun j => (h j).choose, fun j => (h j).choose_spec⟩

theorem w346092 {σ μ κ : Type} [Fintype κ] {m : ℕ} (A : Matrix μ κ (MvPolynomial σ ℤ))
    (B : Matrix κ (Fin m) (MvPolynomial σ ℤ)) (N : ℕ)
    (hB : ∀ x, A.map (w110843 ℚ) *ᵥ x = 0 → ∃ z, B.map (w110843 ℚ) *ᵥ z = x)
    (hT : ∀ (n : ℕ) (b : κ → MvPolynomial σ ℤ), n ≠ 0 → (∃ x, B *ᵥ x = n • b) →
      ∃ (a : ℕ) (x : Fin m → MvPolynomial σ ℤ), B *ᵥ x = N ^ a • b)
    (x : κ → MvPolynomial σ ℤ) (hx : A *ᵥ x = 0) :
    ∃ (a : ℕ) (z : Fin m → MvPolynomial σ ℤ), B *ᵥ z = N ^ a • x := by
  have h1 : A.map (w110843 ℚ) *ᵥ (w110843 ℚ ∘ x) = 0 := funext fun i => by
    rw [← RingHom.map_mulVec, hx, Pi.zero_apply, map_zero, Pi.zero_apply]
  obtain ⟨z, hz⟩ := hB _ h1
  obtain ⟨n, hn, z', hz'⟩ := w941023 z
  refine hT n x hn ⟨z', funext fun i => MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_⟩
  have h2 : w110843 ℚ ∘ z' = n • z := funext hz'
  change w110843 ℚ ((B *ᵥ z') i) = w110843 ℚ ((n • x) i)
  rw [RingHom.map_mulVec, h2, Matrix.mulVec_smul, hz, Pi.smul_apply, Pi.smul_apply, map_nsmul]
  rfl

namespace v827334
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : v827334 g w) [Fintype ι] [DecidableEq ι]

theorem w198147 (n : ℕ) (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.v891008 (fun β => n • a β) = n • M.v891008 a := by
  simp only [v891008, map_nsmul, smul_mul_assoc, Finset.smul_sum]

end v827334

private theorem w084614 {R α : Type} [Zero R] [Fintype α] (h : α → R) {n : ℕ} (hn : card α ≤ n) :
    ∃ f : Fin n → R, (∀ k, f k = 0 ∨ ∃ a, f k = h a) ∧ ∀ a, ∃ k, f k = h a := by
  classical
  refine ⟨fun k => if hk : (k : ℕ) < card α then h ((equivFin α).symm ⟨k, hk⟩) else 0, fun k => ?_, fun a => ?_⟩
  · dsimp only
    split_ifs with hk
    exacts [Or.inr ⟨_, rfl⟩, Or.inl rfl]
  · refine ⟨⟨equivFin α a, (equivFin α a).2.trans_le hn⟩, ?_⟩
    simp

section w057328
variable {G : ℕ → ℕ} (h : w767388 G) {i j b x y : ℕ}
include h

private theorem w308609 (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b :=
  h.v707039 (h.up hx (le_max_left _ _)) (h.up hy (le_max_right _ _))

private theorem w488814 (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b :=
  h.v904578 (h.up hx (le_max_left _ _)) (h.up hy (le_max_right _ _))

private theorem w136103 (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b :=
  h.v049081 (h.up hx (le_max_left _ _)) (h.up hy (le_max_right _ _))

end w057328

theorem w510503 : w340446 := by
  intro G G' hL w149453 w601432 E g ι _ w hw
  classical
  obtain ⟨w180044, w961347, -⟩ := w149453
  have hG := hL.1
  obtain ⟨M⟩ := w601432 E g ι w hw
  have w588642 : G g ≤ G^[1] g := le_rfl
  have w751243 : card ι ≤ G^[1] g := hw.2.1.trans (hG.v269580 g).le
  have A1 : 1 ≤ G^[1] g := by have := hG.w188650 g; simp only [Function.iterate_one]; omega
  have A2 : 2 ≤ G^[1] g := by have := hG.w188650 g; simp only [Function.iterate_one]; omega
  have w974735 : ∀ {x : ℕ}, x ≤ G^[99] g → x ≤ G' g := fun hx => hx.trans (hL.2 g)
  have hS : w211005 (G g) (card ι) ≤ G^[30] g := by
    have tt := w308609 hG (w488814 hG A2 w588642) A1
    exact hG.up (w308609 hG (w308609 hG (w308609 hG w588642 (w308609 hG (w308609 hG (w488814 hG
      (w488814 hG w751243 w588642) w588642) w588642) A1)) (w308609 hG (w136103 hG (w308609 hG w588642 A1) w751243)
      (w308609 hG (w488814 hG (w488814 hG w751243 w588642) w588642) A1))) (w308609 hG w588642 (w308609 hG
      (w488814 hG (w488814 hG w751243 w588642) tt) (w488814 hG w751243 (w488814 hG w588642 (w308609 hG tt tt))))))
      (by norm_num)
  set g1 := w211005 (G g) (card ι)
  have hB1 : G g1 ≤ G^[31] g := hG.v073861 hS
  have w347809 : G (G g1) ≤ G^[32] g := hG.v073861 hB1
  obtain ⟨m, B, hBs, hAB, w358339⟩ := w180044 g1 (Fin M.dim) _ _ M.w215121 M.w215318
  have hT := w961347 (G g1) _ _ _ B hBs
  have w441061 := w346092 M.w215121 B (G (G g1))! (fun x hx => w358339 ℚ trivial
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)).isUnit x hx) hT
  have hcol : ∀ j, M.w215121 *ᵥ (fun r => B r j) = 0 := fun j => funext fun i => by
    have := congrFun (congrFun hAB i) j
    rw [Matrix.mul_apply] at this
    exact this
  let w083519 : ι ⊕ Fin m → MvPolynomial ι ℤ := Sum.elim M.w479475 fun j => M.v891008 fun β => B (.inl β) j
  have hm : m ≤ G g1 := by have := hBs.1; simp only [Fintype.card_fin] at this; omega
  have w725415 : card (ι ⊕ Fin m) ≤ G' g := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact w974735 (hG.up (w308609 hG w751243 (hB1.trans' hm)) (by norm_num))
  obtain ⟨f, w029106, hf1⟩ := w084614 w083519 w725415
  have w480907 : ∀ a, w083519 a ∈ Ideal.span (Set.range f) := fun a => by
    obtain ⟨k, hk⟩ := hf1 a
    exact Ideal.subset_span ⟨k, hk⟩
  refine ⟨f, fun k => ?_, fun F hF => ?_⟩
  · rcases w029106 k with h | ⟨a, h⟩
    · rw [h]
      exact ⟨zero_mem _, w285555⟩
    · rw [h]
      rcases a with l | j
      · refine ⟨M.w470926 l, w175792 (w974735 ?_) (M.w153503 l)⟩
        exact hG.up (w308609 hG (w308609 hG (w308609 hG w588642 (w488814 hG w588642 w588642))
          (w488814 hG w588642 (w308609 hG w588642 A1))) (w308609 hG w588642 A1)) (by norm_num)
      · change M.v891008 (fun β => B (.inl β) j) ∈ v064536 w ∧
          v992012 (G' g) (M.v891008 fun β => B (.inl β) j)
        refine ⟨M.w626013 (fun r => B r j) (hcol j), w175792 (w974735 ?_)
          (M.w216501 (b := G g1) _ fun β => hBs.2 _ _)⟩
        exact hG.up (w308609 hG (w308609 hG (w308609 hG hB1 (w488814 hG hB1 w588642))
          (w488814 hG w751243 (w488814 hG w588642 (w308609 hG w588642 A1)))) (w136103 hG (w308609 hG w588642 A1) w751243))
          (by norm_num)
  ·
    obtain ⟨k, a, hk⟩ := M.w117190 F
    have w513829 : Ideal.span (Set.range M.w479475) ≤ Ideal.span (Set.range f) :=
      Ideal.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact w480907 (.inl l))
    have hJ' : Ideal.span (Set.range M.w479475) ≤ v064536 w :=
      Ideal.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact M.w470926 l)
    have ha : M.v891008 a ∈ v064536 w := by
      have := Ideal.sub_mem _ (Ideal.mul_mem_left _ ((M.lead : MvPolynomial ι ℤ) ^ k) hF) (hJ' hk)
      rwa [sub_sub_cancel] at this
    obtain ⟨s, hs⟩ := M.w866786 a ha
    obtain ⟨e, z, hz⟩ := w441061 _ hs
    set N := (G (G g1))!
    have w354342 : (N ^ e) • M.v891008 a ∈ Ideal.span (Set.range f) := by
      have h1 : M.v891008 (fun β => ∑ j, B (.inl β) j * z j) = (N ^ e) • M.v891008 a := by
        rw [← M.w198147]
        congr 1
        funext β
        have := congrFun hz (.inl β)
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Sum.elim_inl] at this
        exact this
      rw [← h1, M.w996288]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (w480907 (.inr j))
    have hF' : (N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F) ∈ Ideal.span (Set.range f) := by
      have : (N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F) =
          (N ^ e) • M.v891008 a + (N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F - M.v891008 a) := by
        rw [← smul_add, add_sub_cancel]
      rw [this]
      refine add_mem w354342 ?_
      rw [nsmul_eq_mul]
      exact Ideal.mul_mem_left _ _ (w513829 hk)
    obtain ⟨r1, hr1⟩ := Nat.factorial_dvd_factorial (w974735 (hG.up w347809 (by norm_num)))
    have hlead : M.lead ≤ G' g := w974735 (hG.up (M.size.2.1.trans w588642) (by norm_num))
    obtain ⟨r2, w367731⟩ := Nat.dvd_factorial M.w364104 hlead
    refine ⟨e + k, ?_⟩
    have key : (G' g)! ^ (e + k) • F =
        ((r1 ^ e * r2 ^ k : ℕ) : MvPolynomial ι ℤ) * ((N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F)) := by
      have w926895 : (G' g)! ^ e = (N * r1) ^ e := by rw [← hr1]
      have E2 : (G' g)! ^ k = (M.lead * r2) ^ k := by rw [← w367731]
      rw [pow_add, w926895, E2, nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    rw [key]
    exact Ideal.mul_mem_left _ _ hF'

end w439130.w364882
