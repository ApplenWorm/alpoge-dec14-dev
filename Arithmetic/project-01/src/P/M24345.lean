module

public import P.M81242
public import P.M28704

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open MvPolynomial Matrix
open w439130.w966260.w930355 (v721114 w526300)
open w439130.w966260.w930355.w161731
open Fintype (card)

private def v791119 (a : ℕ) : ℕ := a + 4 + w353121 (2 * a + 4) 1

private theorem w656114 (a : ℕ) : 3 * v791119 a + 1 ≤ w353121 a 2 := by
  unfold v791119 w353121
  simp only [pow_one]
  nlinarith [Nat.zero_le a]

private theorem w792909 (a : ℕ) : 4 ≤ v791119 a := by
  unfold v791119
  omega

private theorem w666759 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem v566596 {ι : Type} (u : ℤˣ) (P : MvPolynomial ι ℤ) :
    w526300 (u • P) = w526300 P ∧ (u • P).totalDegree = P.totalDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul, w423254, totalDegree_neg]
    exact ⟨rfl, rfl⟩

private theorem w669383 {ι : Type} (i : ι) : w526300 (X i : MvPolynomial ι ℤ) = 1 := by
  rw [X, w289370]
  rfl

private theorem w843185 {ι n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial ι ℤ))
    (h : ∀ i j, w526300 (M i j) ≤ 1 ∧ (M i j).totalDegree ≤ 1) :
    w526300 M.det ≤ (card n).factorial ∧ M.det.totalDegree ≤ card n := by
  rw [det_apply]
  constructor
  · refine (w856059 _ _).trans ?_
    calc ∑ σ : Equiv.Perm n, w526300 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ ∑ _σ : Equiv.Perm n, 1 := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [(v566596 _ _).1]
          exact (w192587 _ _).trans (Finset.prod_le_one fun i _ => (h _ _).1)
      _ = (card n).factorial := by simp [Fintype.card_perm]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    rw [(v566596 _ _).2]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ i) i).totalDegree ≤ ∑ _i : n, 1 := Finset.sum_le_sum fun i _ => (h _ _).2
      _ = card n := by simp

private theorem w627757 {K V α : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (u : α → V) :
    ∃ (r : ℕ) (f : Fin r → α), LinearIndependent K (u ∘ f) ∧
      Submodule.span K (Set.range (u ∘ f)) = Submodule.span K (Set.range u) := by
  obtain ⟨s, hs, w477261, hli⟩ := exists_linearIndependent K (Set.range u)
  have hfin : s.Finite := hli.setFinite
  have := hfin.fintype
  let eqv := (Fintype.equivFin s).symm
  have hpre : ∀ k : Fin (Fintype.card s), ∃ a, u a = (eqv k : V) := fun k => hs (eqv k).2
  choose f hf using hpre
  have hcomp : u ∘ f = Subtype.val ∘ eqv := funext hf
  refine ⟨Fintype.card s, f, ?_, ?_⟩
  · rw [hcomp]
    exact hli.comp eqv eqv.injective
  · have hrange : Set.range (u ∘ f) = s := by
      rw [hcomp, Set.range_comp, eqv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hrange, w477261]

private theorem w486278 {K μ ι : Type} [Field K] [Fintype ι] (A : μ → ι → K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ι), (Matrix.of fun k k' => A (f k) (e k')).det ≠ 0 ∧
      ∀ m, A m ∈ Submodule.span K (Set.range (A ∘ f)) := by
  obtain ⟨r, f, hli, w477261⟩ := w627757 (K := K) A
  let B : Matrix (Fin r) ι K := Matrix.of (A ∘ f)
  obtain ⟨r', e, w382661, w487726⟩ := w627757 (K := K) B.col
  have hr : r' = r := by
    have h1 := finrank_span_eq_card w382661
    rw [w487726, ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row] at h1
    have h2 := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at h1 h2
    rw [← h1]
    exact h2
  subst hr
  refine ⟨r', f, e, ?_, fun m => ?_⟩
  · have hcols : LinearIndependent K (Matrix.of fun k k' => A (f k) (e k')).col := w382661
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero
  · rw [w477261]
    exact Submodule.subset_span ⟨m, rfl⟩

private theorem w259566 {K μ ν : Type} [Field K] [Fintype μ] [Fintype ν] (N : Matrix μ ν K) {r : ℕ}
    (f : Fin r → μ) (e : Fin r → ν) (h : (N.submatrix f e).det ≠ 0) : r ≤ N.rank := by
  classical
  have hli : LinearIndependent K (N.submatrix f e).row :=
    linearIndependent_rows_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
  have w382661 : LinearIndependent K (N.row ∘ f) := LinearIndependent.of_comp (LinearMap.funLeft K K e) hli
  rw [rank_eq_finrank_span_row]
  calc r = Module.finrank K (Submodule.span K (Set.range (N.row ∘ f))) := by
        rw [finrank_span_eq_card w382661, Fintype.card_fin]
    _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

private theorem w552734 {K μ ν : Type} [Field K] [Fintype μ] [Fintype ν] (N : Matrix μ ν K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ν), (N.submatrix f e).det ≠ 0 ∧ N.rank ≤ r := by
  obtain ⟨r, f, e, w557112, w477261⟩ := w486278 N
  refine ⟨r, f, e, w557112, ?_⟩
  rw [rank_eq_finrank_span_row]
  calc _ ≤ Module.finrank K (Submodule.span K (Set.range (N.row ∘ f))) :=
        Submodule.finrank_mono (Submodule.span_le.2 (by rintro _ ⟨m, rfl⟩; exact w477261 m))
    _ ≤ r := by
      have h := finrank_range_le_card (R := K) (N.row ∘ f)
      rw [Set.finrank] at h
      simpa using h

private theorem w149480 {K μ : Type} [Field K] {s : ℕ} (A : μ → Fin s → K) :
    ∃ w196953 : Finset (Fin s), (∀ t : Fin s → K, ∃ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) ∧
      ∀ f ∈ w196953, x f = t f) ∧
      ∀ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) → (∀ f ∈ w196953, x f = 0) → x = 0 := by
  classical
  let P : Finset (Fin s) → Prop := fun w196953 => ∀ t : Fin s → K, ∃ x : Fin s → K,
    (∀ m, ∑ i, A m i * x i = 0) ∧ ∀ f ∈ w196953, x f = t f
  have hP0 : P ∅ := fun t => ⟨0, fun m => by simp, by simp⟩
  obtain ⟨w196953, hF, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP0⟩⟩
  have w887421 : P w196953 := (Finset.mem_filter.1 hF).2
  refine ⟨w196953, w887421, fun x hx h0 => ?_⟩
  by_contra w713276
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 w713276
  have w966920 : i ∉ w196953 := fun h => hi (h0 i h)
  have hPi : P (insert i w196953) := by
    intro t
    obtain ⟨w, hw, w631577⟩ := w887421 t
    refine ⟨w + ((t i - w i) / x i) • x, fun m => ?_, fun f hf => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hw m, zero_add]
      simp_rw [mul_left_comm (A m _)]
      rw [← Finset.mul_sum, hx m, mul_zero]
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hi]
        ring
      · simp [w631577 f hf, h0 f hf]
  have := hmax (insert i w196953) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hPi⟩)
  rw [Finset.card_insert_of_notMem w966920] at this
  omega

private theorem w268920 {K ι : Type} [Field K] [CharZero K] (s : Finset ι) (c : ι → K)
    (v : ι → Derivation ℚ K K) (x : K) : (∑ a ∈ s, c a • v a) x = ∑ a ∈ s, c a * v a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

private theorem w557432 {y : 𝒢.K} (h : y ∈ 𝒢.z.A) : 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩ := by
  simp [v294081.val, h]

private theorem v767216 : 𝒢.z.val 0 = 0 := by
  rw [w557432 𝒢 (zero_mem _)]
  exact map_zero 𝒢.z.φ

private theorem lift {m n : Type} (M : Matrix m n 𝒢.K) (h : ∀ i j, M i j ∈ 𝒢.z.A) :
    ∃ M' : Matrix m n 𝒢.z.A, M = M'.map (↑) ∧ M.map 𝒢.z.val = M'.map 𝒢.z.φ :=
  ⟨Matrix.of fun i j => ⟨M i j, h i j⟩, by ext i j; rfl, by ext i j; exact w557432 𝒢 (h i j)⟩

private theorem w722807 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n 𝒢.K) (h : ∀ i j, M i j ∈ 𝒢.z.A) :
    M.det ∈ 𝒢.z.A ∧ (M.map 𝒢.z.val).det = 𝒢.z.val M.det := by
  obtain ⟨M', hM, w573381⟩ := lift 𝒢 M h
  have w557112 : M.det = (M'.det : 𝒢.K) := by
    rw [hM, show M'.map (↑) = 𝒢.z.A.subtype.mapMatrix M' from rfl, ← RingHom.map_det]
    rfl
  refine ⟨w557112 ▸ M'.det.2, ?_⟩
  rw [w573381, w557432 𝒢 (w557112 ▸ M'.det.2), show M'.map 𝒢.z.φ = 𝒢.z.φ.mapMatrix M' from rfl, ← RingHom.map_det]
  congr 1
  exact Subtype.ext w557112.symm

variable {𝒢}

private theorem w461751 {a X L L' : ℕ} (h : 𝒢.w131981 a X L 2) (hL : L ≤ L') (hL' : L' + 1 ≤ L + w353121 a 2) :
    𝒢.w131981 a X L' 0 := by
  obtain ⟨hs, w073567, hX, hH⟩ := h
  have w240261 := w666759 (show L' + w353121 a 0 ≤ L + w353121 a 2 by simpa [w353121] using hL')
  exact ⟨hs, w073567.trans hL, hX, fun H w152520 w387345 =>
    hH H w152520 ⟨w387345.1.trans w240261, w387345.2.trans (Nat.pow_le_pow_right (by omega) w240261)⟩⟩

variable [CharZero F]

private theorem w781718 (hR : w311652) {X L L' : ℕ} {f : 𝒢.K} (hX : 2 ≤ X) (h : L ≤ L') (hf : 𝒢.w799124 X L f) :
    𝒢.w799124 X L' f :=
  (hR F 𝒢 0 X L).1 X L' f (by omega) le_rfl h hf

private theorem w800318 (hR : w311652) {a X L : ℕ} (hs : 𝒢.s ≤ a) (w073567 : a ≤ L) (hX : 2 ≤ X) {ι : Type}
    [Fintype ι] (hι : card ι ≤ (a + 2) * (a + 2)) (y : ι → 𝒢.K) (hy : ∀ l, 𝒢.w799124 X L (y l))
    (P : MvPolynomial ι ℤ) (w795580 : P.totalDegree ≤ a + 2) (w239942 : w526300 P ≤ (a + 2) ^ (a + 2)) :
    𝒢.w799124 X (L + v791119 a) (aeval y P) := by
  have h2 : a + 2 ≤ 2 ^ (a + 2) := Nat.lt_two_pow_self.le
  have hsq : (a + 2) * (a + 2) ≤ 2 ^ (2 * a + 4) := by
    rw [show 2 * a + 4 = (a + 2) + (a + 2) by ring, pow_add]
    exact Nat.mul_le_mul h2 h2
  have hN : (a + 2) * (a + 2) ≤ size (L + a + 4) := by
    refine hsq.trans ((Nat.pow_le_pow_right two_pos (by omega : 2 * a + 4 ≤ L + a + 4)).trans ?_)
    exact Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le
  have w740289 : v721114 X (size (L + a + 4)) P := by
    refine ⟨w795580.trans ((Nat.le_mul_self _).trans hN), w239942.trans ?_⟩
    calc (a + 2) ^ (a + 2) ≤ (2 ^ (a + 2)) ^ (a + 2) := Nat.pow_le_pow_left h2 _
      _ = 2 ^ ((a + 2) * (a + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ size (L + a + 4) := Nat.pow_le_pow_right two_pos hN
      _ ≤ X ^ size (L + a + 4) := Nat.pow_le_pow_left hX _
  have h := (hR F 𝒢 (2 * a + 4) X (L + a + 4)).2.2.2.1 ι y P (by omega) (by omega) hX (hι.trans hsq)
    (fun l => w781718 hR hX (by omega) (hy l)) w740289
  have he : L + v791119 a = L + a + 4 + w353121 (2 * a + 4) 1 := by unfold v791119; ring
  rwa [he]

private theorem w972953 (hR : w311652) {a X L : ℕ} (hs : 𝒢.s ≤ a) (w073567 : a ≤ L) (hX : 2 ≤ X) :
    𝒢.w799124 X (L + v791119 a) 0 := by
  simpa using w800318 hR hs w073567 hX (ι := Empty) (by simp) Empty.elim (fun l => l.elim) 0 (by simp)
    (by simp [w802252])

private theorem w487452 (hR : w311652) {a X L : ℕ} (hs : 𝒢.s ≤ a) (w073567 : a ≤ L) (hX : 2 ≤ X) :
    𝒢.w799124 X (L + v791119 a) 1 := by
  simpa using w800318 hR hs w073567 hX (ι := Empty) (by simp) Empty.elim (fun l => l.elim) 1 (by simp)
    (by rw [w775602]; exact Nat.one_le_pow _ _ (by omega))

private theorem w919850 (hR : w311652) {a X L : ℕ} (hs : 𝒢.s ≤ a) (w073567 : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.w799124 X L f) (hg : 𝒢.w799124 X L g) : 𝒢.w799124 X (L + v791119 a) (f * g) := by
  have h := w800318 hR hs w073567 hX (ι := Fin 2) (by simp; nlinarith) ![f, g]
    (fun l => by fin_cases l <;> assumption) (MvPolynomial.X 0 * MvPolynomial.X 1) ?_ ?_
  · simpa using h
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X]
    omega
  · refine (w748342 _ _).trans ?_
    rw [w669383, w669383]
    exact Nat.one_le_pow _ _ (by omega)

private theorem w464676 (hR : w311652) {a X L : ℕ} (hs : 𝒢.s ≤ a) (w073567 : a ≤ L) (hX : 2 ≤ X) {n : Type}
    [Fintype n] [DecidableEq n] (hn : card n ≤ a) (M : Matrix n n 𝒢.K) (hM : ∀ i j, 𝒢.w799124 X L (M i j)) :
    𝒢.w799124 X (L + v791119 a) M.det := by
  let P : Matrix n n (MvPolynomial (n × n) ℤ) := Matrix.of fun i j => MvPolynomial.X (i, j)
  have hb := w843185 P fun i j => by
    simp only [P, Matrix.of_apply, w669383, totalDegree_X, le_refl, and_self]
  have h := w800318 hR hs w073567 hX (ι := n × n) (by rw [Fintype.card_prod]; exact Nat.mul_le_mul (by omega) (by omega))
    (fun p => M p.1 p.2) (fun p => hM _ _) P.det (hb.2.trans (by omega)) ?_
  · have he : aeval (fun p : n × n => M p.1 p.2) P.det = M.det := by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp [P]
    rwa [he] at h
  · calc w526300 P.det ≤ (card n).factorial := hb.1
      _ ≤ card n ^ card n := Nat.factorial_le_pow _
      _ ≤ (a + 2) ^ card n := Nat.pow_le_pow_left (by omega) _
      _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w781289 (hR : w311652) {a X L L' : ℕ} (h : 𝒢.w131981 a X L 2) (hL : L ≤ L')
    (hL' : L' + 1 ≤ L + w353121 a 2) {f : 𝒢.K} (hf : 𝒢.w799124 X L' f) :
    (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.w799124 X (L' + 1) f⁻¹ :=
  (hR F 𝒢 a X L').2.2.2.2.1 f (w461751 h hL hL') hf

private theorem w112382 (hR : w311652) {a X L : ℕ} (hr : 𝒢.w131981 a X L 2) {μ ν : Type} [Fintype μ] [Fintype ν]
    (M : Matrix μ ν 𝒢.K) (hν : card ν ≤ a) (hM : ∀ i j, 𝒢.w799124 X L (M i j)) :
    (M.map 𝒢.z.val).rank = M.rank := by
  classical
  have ⟨hs, w073567, hX, _⟩ := hr
  have hb := w656114 a
  have w036682 : ∀ (r : ℕ) (f : Fin r → μ) (e : Fin r → ν), r ≤ card ν →
      ((M.map 𝒢.z.val).submatrix f e).det = 𝒢.z.val (M.submatrix f e).det ∧
        ((M.submatrix f e).det ≠ 0 → 𝒢.z.val (M.submatrix f e).det ≠ 0) := by
    intro r f e w923854
    refine ⟨(w722807 𝒢 (M.submatrix f e) fun i j => (hM _ _).1).2, ?_⟩
    refine (w781289 hR hr (Nat.le_add_right L (v791119 a)) (by omega)
      (w464676 hR hs w073567 hX (by simp; omega) _ fun i j => hM _ _)).1
  obtain ⟨r, f, e, h1, h2⟩ := w552734 M
  obtain ⟨r', f', e', w860464, h2'⟩ := w552734 (M.map 𝒢.z.val)
  have hr1 : r ≤ card ν := (w259566 M f e h1).trans (rank_le_card_width M)
  have w701365 : r' ≤ card ν := (w259566 _ f' e' w860464).trans (rank_le_card_width _)
  apply le_antisymm
  · refine h2'.trans (w259566 M f' e' fun h0 => w860464 ?_)
    rw [(w036682 r' f' e' w701365).1, h0, v767216]
  · exact h2.trans (w259566 _ f e (by rw [(w036682 r f e hr1).1]; exact (w036682 r f e hr1).2 h1))

private theorem v940944 (hR : w311652) {a X L : ℕ} (hr : 𝒢.w131981 a X L 2) {μ : Type} [Fintype μ] [DecidableEq μ]
    (M : Matrix μ μ 𝒢.K) (hμ : card μ ≤ a) (hM : ∀ i j, 𝒢.w799124 X L (M i j)) :
    𝒢.w799124 X (L + w353121 a 2) M.det ∧ (∀ i j, 𝒢.w799124 X (L + w353121 a 2) (M⁻¹ i j)) ∧
      M⁻¹.map 𝒢.z.val = (M.map 𝒢.z.val)⁻¹ := by
  have ⟨hs, w073567, hX, _⟩ := hr
  have hb := w656114 a
  have h4 := w792909 a
  have w557112 := w464676 hR hs w073567 hX hμ M hM
  have hA : ∀ i j, M i j ∈ 𝒢.z.A := fun i j => (hM i j).1
  have w624778 := (w722807 𝒢 M hA).2
  have w352500 : ∀ i j, 𝒢.w799124 X (L + 3 * v791119 a) (M⁻¹ i j) := by
    intro i j
    by_cases hd : M.det = 0
    · rw [nonsing_inv_apply_not_isUnit M (by rw [hd]; exact not_isUnit_zero)]
      exact w781718 hR hX (by omega) (w972953 hR hs w073567 hX)
    · rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
      have hi := (w781289 hR hr (Nat.le_add_right L (v791119 a)) (by omega) w557112).2
      have hadj : 𝒢.w799124 X (L + v791119 a + v791119 a) (M.updateRow j (Pi.single i 1)).det := by
        refine w464676 hR hs (by omega) hX hμ _ fun i' j' => ?_
        rw [updateRow_apply]
        split_ifs
        · rw [Pi.single_apply]
          split_ifs
          exacts [w487452 hR hs w073567 hX, w972953 hR hs w073567 hX]
        · exact w781718 hR hX (by omega) (hM _ _)
      have := w919850 hR hs (by omega) hX (w781718 hR hX (by omega) hi) hadj
      exact w781718 hR hX (by omega) this
  refine ⟨w781718 hR hX (by omega) w557112, fun i j => w781718 hR hX (by omega) (w352500 i j), ?_⟩
  by_cases hd : M.det = 0
  · have w323333 : (M.map 𝒢.z.val).det = 0 := by rw [w624778, hd, v767216]
    rw [nonsing_inv_apply_not_isUnit M (by rw [hd]; exact not_isUnit_zero),
      nonsing_inv_apply_not_isUnit _ (by rw [w323333]; exact not_isUnit_zero)]
    ext i j
    simp [v767216]
  · have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hd
    obtain ⟨M', hM', w230514⟩ := lift 𝒢 M hA
    obtain ⟨N', hN', w974297⟩ := lift 𝒢 M⁻¹ fun i j => (w352500 i j).1
    have hinj : Function.Injective (𝒢.z.A.subtype.mapMatrix : Matrix μ μ 𝒢.z.A →+* Matrix μ μ 𝒢.K) :=
      fun x y h => by ext i j; exact congrFun (congrFun h i) j
    have h1 : M' * N' = 1 := hinj (by
      rw [map_mul, map_one, show 𝒢.z.A.subtype.mapMatrix M' = M from hM'.symm,
        show 𝒢.z.A.subtype.mapMatrix N' = M⁻¹ from hN'.symm]
      exact mul_nonsing_inv M hu)
    symm
    refine inv_eq_right_inv ?_
    rw [w230514, w974297, show M'.map 𝒢.z.φ * N'.map 𝒢.z.φ = 𝒢.z.φ.mapMatrix (M' * N') by rw [map_mul]; rfl, h1,
      map_one]

private theorem w291381 (hR : w311652) (d : Derivation ℚ 𝒢.K 𝒢.K) (h : ∀ i, d (𝒢.T i) = 0) : d = 0 := by
  rw [(hR F 𝒢 0 2 0).2.2.1 d]
  simp [h]

omit [CharZero F] in
private theorem w142878 (w : Fin 𝒢.s → 𝒢.K) (i : Fin 𝒢.s) : (∑ j, w j • 𝒢.D j) (𝒢.T i) = w i := by
  rw [w268920]
  simp [𝒢.dual]

private theorem v821012 (hR : w311652) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (w573381 : LinearIndependent 𝒢.K v) (c : κ → 𝒢.K) (hc : ∀ i, ∑ b, c b * v b (𝒢.T i) = 0) : c = 0 := by
  have h0 : ∑ b, c b • v b = 0 := w291381 hR _ fun i => by rw [w268920]; exact hc i
  funext b
  exact Fintype.linearIndependent_iff.1 w573381 c h0 b

private theorem v728609 (hR : w311652) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (w573381 : LinearIndependent 𝒢.K v) : card κ ≤ 𝒢.s := by
  let w779333 : Derivation ℚ 𝒢.K 𝒢.K →ₗ[𝒢.K] (Fin 𝒢.s → 𝒢.K) :=
    { toFun := fun d i => d (𝒢.T i), map_add' := fun d e => by ext i; simp
      map_smul' := fun c d => by ext i; simp }
  have hL : LinearIndependent 𝒢.K (w779333 ∘ v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h := v821012 hR v w573381 c fun i => by
      have := congrFun hc i
      simpa [w779333, Finset.sum_apply] using this
    exact fun b => congrFun h b
  simpa using hL.fintype_card_le_finrank

private theorem w678653 (hR : w311652) {a X L L₁ : ℕ} (hr : 𝒢.w131981 a X L 2) (hL : L ≤ L₁)
    (hL₁ : L₁ + 2 * v791119 a + 1 ≤ L + w353121 a 2) {μ ι : Type} [Fintype ι] (hι : card ι ≤ a) (A : μ → ι → 𝒢.K)
    (b : μ → 𝒢.K) (hA : ∀ m j, 𝒢.w799124 X L₁ (A m j)) (hb : ∀ m, 𝒢.w799124 X L₁ (b m))
    (w050337 : ∃ c : ι → 𝒢.K, ∀ m, ∑ j, A m j * c j = b m) :
    ∃ c : ι → 𝒢.K, (∀ j, 𝒢.w799124 X (L₁ + 2 * v791119 a + 1) (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m := by
  classical
  have ⟨hs, w073567, hX, _⟩ := hr
  obtain ⟨c', hc'⟩ := w050337
  obtain ⟨r, f, e, w557112, w477261⟩ := w486278 A
  set M : Matrix (Fin r) (Fin r) 𝒢.K := Matrix.of fun k k' => A (f k) (e k')
  have he : Function.Injective e := by
    intro k k' w058584
    by_contra w713276
    exact w557112 (Matrix.det_zero_of_column_eq w713276 fun i => by simp [M, w058584])
  let c0 : Fin r → 𝒢.K := M.det⁻¹ • M.cramer (b ∘ f)
  let c : ι → 𝒢.K := Function.extend e c0 0
  have hsum : ∀ w : ι → 𝒢.K, ∑ j, w j * c j = ∑ k, w (e k) * c0 k := fun w => by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.sum_map]
    · simp [c, he.extend_apply]
    · intro j _ hj
      have hj' : ¬∃ k, e k = j := by
        rintro ⟨k, rfl⟩
        exact hj (by simp)
      simp [c, Function.extend_apply' _ _ _ hj']
  have w908846 : ∀ k, ∑ j, A (f k) j * c j = b (f k) := fun k => by
    have hmul : M.mulVec c0 = b ∘ f := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ w557112]
    have hk := congrFun hmul k
    rw [hsum]
    simpa [M, Matrix.mulVec, dotProduct] using hk
  have hr' : card (Fin r) ≤ a := (Fintype.card_le_of_injective e he).trans hι
  refine ⟨c, fun j => ?_, fun m => ?_⟩
  · by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      have w107972 : c (e k) = M.det⁻¹ * (M.updateCol k (b ∘ f)).det := by
        simp [c, he.extend_apply, c0, Matrix.cramer_apply]
      rw [w107972]
      have hd := w464676 hR hs (w073567.trans hL) hX hr' M fun k₁ k₂ => hA _ _
      have hi := (w781289 hR hr (by omega) (by omega) hd).2
      have hn := w464676 hR hs (w073567.trans hL) hX hr' (M.updateCol k (b ∘ f)) fun k₁ k₂ => by
        rw [Matrix.updateCol_apply]
        split_ifs
        exacts [hb _, hA _ _]
      have := w919850 hR hs (by omega) hX hi (w781718 hR hX (by omega) hn)
      exact w781718 hR hX (by omega) this
    · rw [show c j = 0 by simp [c, Function.extend_apply' _ _ _ hj]]
      exact w781718 hR hX (by omega) (w972953 hR hs (w073567.trans hL) hX)
  · obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (w477261 m)
    have w745081 : ∀ w : ι → 𝒢.K, ∑ j, A m j * w j = ∑ k, l k * ∑ j, A (f k) j * w j := fun w => by
      rw [← hl]
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [w745081, ← hc', w745081]
    simp only [w908846, hc']

private theorem v300086 (hR : w311652) {a X L : ℕ} (hr : 𝒢.w131981 a X L 2) {κ : Type} [Fintype κ]
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (w559697 : 𝒢.v810589 X L v) (μ : Type) (A : μ → Fin 𝒢.s → 𝒢.K)
    (hA : ∀ m i, 𝒢.w799124 X L (A m i)) (w057364 : ∀ m b, ∑ i, A m i * v b (𝒢.T i) = 0) :
    ∃ (n : ℕ) (u : Fin n → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.v810589 X (L + w353121 a 2) (Sum.elim v u) ∧
      ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) ↔
        ∀ m, ∑ i, A m i * d (𝒢.T i) = 0 := by
  classical
  have ⟨hs, w073567, hX, _⟩ := hr
  have hb := w656114 a
  obtain ⟨w196953, hsurj, hinj⟩ := w149480 A
  have hw : ∀ f : w196953, ∃ w : Fin 𝒢.s → 𝒢.K, (∀ j, 𝒢.w799124 X (L + v791119 a + 2 * v791119 a + 1) (w j)) ∧
      (∀ m, ∑ i, A m i * w i = 0) ∧ ∀ f' : w196953, w f' = if f' = f then 1 else 0 := by
    intro f
    have h0 : 𝒢.w799124 X (L + v791119 a) 0 := w972953 hR hs w073567 hX
    have h1 : 𝒢.w799124 X (L + v791119 a) 1 := w487452 hR hs w073567 hX
    obtain ⟨x, hx, hxF⟩ := hsurj (fun i => if i = (f : Fin 𝒢.s) then 1 else 0)
    obtain ⟨c, hc, w215363⟩ := w678653 hR hr (L₁ := L + v791119 a) (by omega) (by omega) (μ := μ ⊕ w196953)
      (ι := Fin 𝒢.s) (by simpa using hs)
      (Sum.elim A fun f' i => if i = (f' : Fin 𝒢.s) then 1 else 0)
      (Sum.elim 0 fun f' => if f' = f then 1 else 0)
      (by rintro (m | f') j; exacts [w781718 hR hX (by omega) (hA m j), by simp only [Sum.elim_inr]; split_ifs <;> assumption])
      (by rintro (m | f'); exacts [h0, by simp only [Sum.elim_inr]; split_ifs <;> assumption])
      ⟨x, by rintro (m | f'); exacts [by simpa using hx m, by simp [hxF _ f'.2]]⟩
    exact ⟨c, hc, fun m => by simpa using w215363 (.inl m), fun f' => by simpa using w215363 (.inr f')⟩
  choose w w711671 w293587 w631577 using hw
  let U : w196953 → Derivation ℚ 𝒢.K 𝒢.K := fun f => ∑ j, w f j • 𝒢.D j
  have hUT : ∀ f i, U f (𝒢.T i) = w f i := fun f => w142878 (w f)
  let Q : Submodule 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) :=
    { carrier := {d | ∀ m, ∑ i, A m i * d (𝒢.T i) = 0}
      add_mem' := fun {d e} hd he m => by
        simp only [Derivation.add_apply, mul_add, Finset.sum_add_distrib]
        rw [hd m, he m, add_zero]
      zero_mem' := fun m => by simp
      smul_mem' := fun c d hd m => by
        simp only [Derivation.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm (A m _)]
        rw [← Finset.mul_sum, hd m, mul_zero] }
  let t₀ : Set (Derivation ℚ 𝒢.K 𝒢.K) := Set.range v ∪ Set.range U
  have w719919 : t₀ ⊆ Q := by
    rintro d (⟨b, rfl⟩ | ⟨f, rfl⟩)
    · exact fun m => w057364 m b
    · exact fun m => by simp only [hUT]; exact w293587 f m
  have w553802 : ∀ d ∈ t₀, ∀ i, 𝒢.w799124 X (L + w353121 a 2) (d (𝒢.T i)) := by
    rintro d (⟨b, rfl⟩ | ⟨f, rfl⟩) i
    · exact w781718 hR hX (by omega) (w559697.2 b i)
    · rw [hUT]
      exact w781718 hR hX (by omega) (w711671 f i)
  have w422795 : Function.Injective v := w559697.1.injective
  obtain ⟨B, hBt, hsB, w371273, hB⟩ := exists_linearIndepOn_id_extension
    ((linearIndepOn_id_range_iff w422795).2 w559697.1) (Set.subset_union_left : Set.range v ⊆ t₀)
  have hfin : (B \ Set.range v).Finite :=
    ((Set.finite_range v).union (Set.finite_range U)).subset (Set.sdiff_subset.trans hBt)
  let e := hfin.toFinset.equivFin.symm
  let u : Fin hfin.toFinset.card → Derivation ℚ 𝒢.K 𝒢.K := fun k => (e k : Derivation ℚ 𝒢.K 𝒢.K)
  have hu : ∀ k, u k ∈ B \ Set.range v := fun k => hfin.mem_toFinset.1 (e k).2
  have w991442 : Function.Injective u := fun k l h => e.injective (Subtype.ext h)
  have hrange : Set.range (Sum.elim v u) = B := by
    rw [Set.Sum.elim_range]
    have : Set.range u = B \ Set.range v := by
      ext d
      exact ⟨fun ⟨k, hk⟩ => hk ▸ hu k, fun hd => ⟨e.symm ⟨d, hfin.mem_toFinset.2 hd⟩, by simp [u]⟩⟩
    rw [this, Set.union_sdiff_cancel hsB]
  have w376249 : Function.Injective (Sum.elim v u) :=
    w422795.sumElim w991442 (fun b k h => (hu k).2 ⟨b, h⟩)
  have hli : LinearIndependent 𝒢.K (Sum.elim v u) :=
    (linearIndepOn_id_range_iff w376249).1 (by rw [hrange]; exact hB)
  have w477261 : Submodule.span 𝒢.K (Set.range (Sum.elim v u)) = Submodule.span 𝒢.K t₀ := by
    rw [hrange]
    exact le_antisymm (Submodule.span_mono hBt) (Submodule.span_le.2 w371273)
  have hmem : ∀ b, Sum.elim v u b ∈ t₀ := fun b => hBt (hrange.subset (Set.mem_range_self b))
  refine ⟨_, u, ⟨hli, fun b i => w553802 _ (hmem b) i⟩, fun d => ?_⟩
  rw [w477261]
  refine ⟨fun hd => Submodule.span_le.2 w719919 hd, fun hd => ?_⟩
  · have w354342 : d = ∑ f : w196953, d (𝒢.T f) • U f := by
      rw [← sub_eq_zero]
      have hy := hinj (fun i => (d - ∑ f : w196953, d (𝒢.T f) • U f) (𝒢.T i)) (fun m => ?_) (fun f hf => ?_)
      · exact w291381 hR _ fun i => congrFun hy i
      · simp only [Derivation.sub_apply, w268920, hUT, mul_sub, Finset.sum_sub_distrib, hd m,
          zero_sub, neg_eq_zero]
        simp_rw [Finset.mul_sum, mul_left_comm (A m _)]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, w293587 _ m, mul_zero, Finset.sum_const_zero]
      · have h := fun f' : w196953 => w631577 f' ⟨f, hf⟩
        simp only at h
        simp [hUT, h]
    rw [w354342]
    exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨f, rfl⟩))

end Germ

theorem w904379 : w917769 := by
  intro hR F _ _ 𝒢 a X L hr
  have ⟨hs, w073567, hX, _⟩ := hr
  have hb := w656114 a
  refine ⟨fun μ ν _ _ M hν hM => Germ.w112382 hR hr M hν hM,
    fun μ _ _ M hμ hM => Germ.v940944 hR hr M hμ hM, fun κ _ v w573381 => ?_⟩
  have hκ := Germ.v728609 hR v w573381.1
  refine ⟨hκ, fun c hc b => ?_, fun μ A hA w057364 => Germ.v300086 hR hr v w573381 μ A hA w057364⟩
  obtain ⟨c', hc', heq⟩ := Germ.w678653 hR hr le_rfl (by omega) (μ := Fin 𝒢.s) (ι := κ) (hκ.trans hs)
    (fun i b => v b (𝒢.T i)) (fun i => (∑ b, c b • v b) (𝒢.T i)) (fun i b => w573381.2 b i) hc
    ⟨c, fun i => by rw [w268920]; simp only [mul_comm]⟩
  have h : c - c' = 0 := Germ.v821012 hR v w573381.1 _ fun i => by
    have h := heq i
    rw [w268920] at h
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero, ← h]
    simp only [mul_comm]
  rw [sub_eq_zero.1 h]
  exact Germ.w781718 hR hX (by omega) (hc' b)

end w439130.V.w121505
