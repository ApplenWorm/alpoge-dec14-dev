module
public import P.M96245
public import P.M35996

@[expose] public section

noncomputable section

namespace w439130.w611278.w451509

open MvPolynomial Matrix w439130.V.w618655 w439130.w364882 v100749
open scoped Nat

theorem w586498 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ}
    (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem w920146 {σ μ κ : Type} [Fintype σ] [Fintype μ] [Fintype κ] {g g' : ℕ} (h : g ≤ g')
    {A : Matrix μ κ (MvPolynomial σ ℤ)} (hA : v721114 g A) : v721114 g' A :=
  ⟨hA.1.trans h, fun m i => w586498 h (hA.2 m i)⟩

theorem w162458.mono {c ι B : Type} [CommRing B] [Fintype c] [Fintype ι] {w : ι → B}
    {g g' a b : ℕ} {ta : Fin a → ℤ} {tb : Fin b → ℤ}
    {D : Matrix (Fin a) (Fin b) (MvPolynomial c B)} (hD : w162458 w g ta tb D)
    (h : g ≤ g') : w162458 w g' ta tb D :=
  ⟨hD.exists_small.imp fun _ hA => ⟨w920146 h hA.1, hA.2⟩, hD.homogeneous,
    fun k => ⟨(hD.w616247 k).1, (hD.w616247 k).2.trans (Int.ofNat_le.mpr h)⟩,
    fun l => ⟨(hD.w138048 l).1, (hD.w138048 l).2.trans (Int.ofNat_le.mpr h)⟩⟩

theorem w649002 {E : w198150} {s : ℕ} {ι c : Type} [Fintype ι] [Fintype c] {w : ι → E.K}
    {y : c → E.K} (hy : E.w889322 s y) (hw : E.w889322 s w) : E.w889322 (s + s) (Sum.elim y w) := by
  refine ⟨hw.1.trans (Nat.le_add_right _ _), ?_, ?_⟩
  · rw [Fintype.card_sum]
    exact add_le_add hy.2.1 hw.2.1
  · rintro (l | l)
    exacts [(hy.2.2 l).imp fun _ h => ⟨h.1, w586498 (Nat.le_add_right _ _) h.2.1, h.2.2⟩,
      (hw.2.2 l).imp fun _ h => ⟨h.1, w586498 (Nat.le_add_right _ _) h.2.1, h.2.2⟩]

section Away

variable {K ι : Type} [Field K] [CharZero K] {N : ℕ} (w : ι → K)

def w351712 (N : ℕ) (i : ι) : w116803 N w :=
  ⟨w i, Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩

omit [CharZero K] in
theorem w355457 (N : ℕ) (P : MvPolynomial ι ℤ) :
    ((aeval (w351712 w N) P : w116803 N w) : K) = aeval w P :=
  DFunLike.congr_fun (comp_aeval (w351712 w N) (w116803 N w).subtype.toIntAlgHom) P

theorem w098875 (hN : N ≠ 0) {n : ℕ} (hn : n ∣ N) :
    IsUnit (n : w116803 N w) := by
  refine isUnit_of_dvd_unit (Nat.cast_dvd_cast hn) (IsUnit.of_mul_eq_one
    ⟨(N : K)⁻¹, Subring.subset_closure (Set.mem_insert _ _)⟩ (Subtype.ext ?_))
  simp [hN]

theorem w413474 (hN : N ≠ 0) : w813612 N (w351712 w N) := by
  have key : ∀ b ∈ w116803 N w, ∃ (k : ℕ) (P : MvPolynomial ι ℤ), (N : K) ^ k * b = aeval w P := by
    intro b hb
    induction hb using Subring.closure_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨i, rfl⟩
      exacts [⟨1, 1, by simp [hN]⟩, ⟨0, X i, by simp⟩]
    | zero => exact ⟨0, 0, by simp⟩
    | one => exact ⟨0, 1, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨k, P, hP⟩ := hx
      obtain ⟨l, Q, hQ⟩ := hy
      refine ⟨k + l, N ^ l * P + N ^ k * Q, ?_⟩
      simp only [map_add, map_mul, map_pow, map_natCast, ← hP, ← hQ]
      ring
    | neg x _ hx =>
      obtain ⟨k, P, hP⟩ := hx
      exact ⟨k, -P, by rw [map_neg, ← hP, mul_neg]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨k, P, hP⟩ := hx
      obtain ⟨l, Q, hQ⟩ := hy
      refine ⟨k + l, P * Q, ?_⟩
      rw [map_mul, ← hP, ← hQ]
      ring
  intro b
  obtain ⟨k, P, hP⟩ := key b b.2
  exact ⟨k, P, Subtype.ext (by rw [w355457, ← hP]; simp)⟩

end Away

theorem w148478 {G : ℕ → ℕ} (hG : w767388 G) {i b g : ℕ} (h : g ≤ G^[i] b) :
    2 * g * (g + 1) ≤ G^[i + 2] b := by
  have h₁ : g + 1 ≤ G^[i + 1] b := by
    rw [Function.iterate_succ_apply']
    exact (hG.v269580 g).trans_le (hG.1 h)
  exact hG.v904578 (two_mul g ▸ hG.v707039 h h) h₁

theorem w194021 (w441061 : w558039) (hrel : w814400)
    (hcomp : w567676) (hgen : w727876) (w015207 : w289644)
    {G G' : ℕ → ℕ} (w723954 : v383889 1 G G') (w383548 : w090038 G) (hR : v281166 G) :
    w695996 G' := by
  intro E s ι c _ _ _ w y N hw hy hN hdvd 𝔞 hhom hloc B' ν _ _ q m hm
  have hG := w723954.1
  set x : ℕ → ℕ := fun j => G^[3 * j + 5] s with hx
  have hmono : ∀ {i j}, i ≤ j → x i ≤ x j := fun h => hG.w324033 (by omega) le_rfl
  have htop : G^[99] (x (Fintype.card c)) ≤ G' s :=
    (hG.w230601 (x := x) (hy.2.1.trans (hG.w016201 _ _))
      (hG.w324033 (i := 3 * 0 + 5) (by omega) le_rfl) fun j _ => by
        simp only [hx, ← Function.iterate_add_apply]
        exact hG.w324033 (by omega) le_rfl).trans (w723954.2 s)
  have hunit : ∀ {n}, n ≤ G (x (Fintype.card c)) → IsUnit ((n ! : ℕ) : w116803 N w) := fun h =>
    w098875 w hN ((Nat.factorial_dvd_factorial
      (h.trans ((hG.w324033 (i := 1) (by omega) le_rfl).trans htop))).trans hdvd)
  have hle : ∀ {n i j}, n ≤ G^[i] s → i ≤ 5 → n ≤ x j := fun h hi => hG.up h (by omega)
  have w070485 := w098875 w hN dvd_rfl
  have hB := w413474 w hN
  have hs₂ : G (s + s) ≤ G^[2] s := hG.v073861 (hG.v707039 (i := 0) le_rfl le_rfl)
  have hs₁ : G s ≤ G^[1] s := le_rfl
  obtain ⟨f, hf, w276893⟩ := hR E (s + s) _ _ (w649002 hy hw)
  obtain ⟨h, hh, w123637⟩ := hR E s _ w hw
  have w197232 : 𝔞 = Ideal.span (Set.range fun j => w809924 c (w351712 w N) (f j)) :=
    hrel c ι _ _ E.K N (G (s + s))! (w351712 w N) y f hB w070485
      (hunit ((hle hs₂ (by omega)).trans (hG.v269580 _).le)) (fun j => (hf j).1) w276893
  obtain ⟨n, w525304, D, hD, w178182⟩ := hgen c ι _ (w351712 w N) (G^[3] s) 1 (G (s + s))
    (fun _ => 0) (Submodule.pi Set.univ fun _ => 𝔞) (Matrix.of fun _ j => f j) (by simp)
    (fun v w573381 d l _ => by
      unfold w588491
      split_ifs
      exacts [hhom _ (w573381 l trivial) _, zero_mem _])
    ⟨by
      have h₁ : s + s + 1 + G (s + s) ≤ G^[3] s := hG.v707039 (hs₂.trans' (hG.v269580 (s + s))) hs₂
      have := hy.2.1
      have := hw.2.1
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega, fun _ j => w586498 (hG.up hs₂ (by omega)) (hf j).2⟩
    fun v => by
      simp only [Submodule.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_one, w197232,
        Ideal.mem_span_range_iff_exists_fun, _root_.funext_iff, mulVec, dotProduct,
        Matrix.map_apply, of_apply, mul_comm]
  obtain ⟨C, h₀, h₁, w895881, hdiff, hex, hP⟩ := w015207 c (w116803 N w) (Fintype.card c)
    (fun j _ _ ta tb D => w162458 (w351712 w N) (x j) ta tb D)
    (fun _ _ _ _ _ _ h => h.homogeneous) (fun j hj a b ta tb D hD => by
      obtain ⟨A, hA, rfl⟩ := hD.exists_small
      obtain ⟨m, A', hA', hiff⟩ := w441061 G w383548 c ι _ _ N (G s)! (x j) a b (w351712 w N) h A
        hB w070485 (hunit ((hle hs₁ (by omega)).trans (hG.v269580 _).le)) (hunit (hG.1 (hmono hj.le)))
        (by simpa using hle hs₁ (by omega))
        (fun i => ⟨Subtype.ext (by rw [w355457]; exact (hh i).1),
          w586498 (hle hs₁ (by omega)) (hh i).2⟩)
        (fun F hF => w123637 F (by
          rw [RingHom.mem_ker, ← w355457 w N, hF, Subring.coe_zero])) hA
      obtain ⟨n, w525304, D', hD', w987937⟩ := hgen c ι _ (w351712 w N) (G (x j)) b m tb
        (LinearMap.ker (A.map (w809924 c (w351712 w N))).mulVecLin) A'
        (fun l => ⟨(hD.w138048 l).1,
          (hD.w138048 l).2.trans (Int.ofNat_le.mpr (hG.v269580 _).le)⟩)
        (fun v w573381 d => hcomp c _ _ _ ta tb _ hD.homogeneous v w573381 d) hA' hiff
      exact ⟨n, w525304, D', hD'.mono (w148478 hG (hG.v073861 le_rfl)), w987937⟩)
    1 n _ w525304 D (hD.mono (w148478 hG le_rfl))
  refine w752233 _ c C 𝔞 (x (Fintype.card c)) 0 ⟨h₀, w895881, fun v => ?_⟩
    (fun j hj => w237010 (hex j (by omega)) 0)
    (fun j hj l => ((hP j hj).w616247 l).2.trans (Int.ofNat_le.mpr (hmono hj))) hloc B' ν q m
    ((hG.v269580 _).trans_le ((hG.w324033 (i := 1) (by omega) le_rfl).trans (htop.trans hm)))
  have hmul : ∀ (u : Fin n → _) k, (C.diff 0 *ᵥ (u ∘ Fin.cast h₁)) k = (D *ᵥ u) (Fin.cast h₀ k) :=
    fun u k => Fintype.sum_equiv (finCongr h₁) _ _ fun l => by simp [hdiff]
  constructor
  · rintro ⟨u, rfl⟩ k
    have := hmul (u ∘ Fin.cast h₁.symm) k
    exact this ▸ (w178182 _).mpr ⟨_, rfl⟩ _ trivial
  · intro w573381
    obtain ⟨z, hz⟩ := (w178182 (v ∘ Fin.cast h₀.symm)).mp fun k _ => w573381 _
    exact ⟨z ∘ Fin.cast h₁, funext fun k => by rw [hmul, hz]; rfl⟩

end w439130.w611278.w451509
