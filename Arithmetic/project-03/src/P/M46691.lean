module
public import P.M45291
public import P.M32716
public import P.M31568
public import P.M75637
public import P.M03213
public import P.M35996
public import P.M88644

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.v587466 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : w854558 a y x)
    (hab : a ≤ b) : w854558 b y x :=
  h.imp fun _ hH => ⟨hH.1, (w951798 _ Unit a b _ 0).1 hab hH.2.1, hH.2.2⟩

private theorem w590140 {E : w198150} {a b : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K} (h : E.w889322 a w) (hab : a ≤ b) :
    E.w889322 b w :=
  ⟨h.1.trans hab, h.2.1.trans hab, fun l => w968506 (h.2.2 l) hab⟩

private theorem w069882 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : w596923 a q)
    (hab : a ≤ b) : w596923 b q :=
  ⟨h.1.trans hab, fun k => (w951798 _ Unit a b _ 0).1 hab (h.2 k)⟩

private theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) {b : ℕ} (hb : 1 ≤ b) : w854558 b y 0 := by
  refine ⟨X none, X_ne_zero _, (w951798 _ Unit 1 b _ 0).1 hb ((w951798 _ Unit 1 1 0 0).2.2.1 none), ?_⟩
  simp

private theorem w176094 {G : ℕ → ℕ} (hG : w767388 G) (w571516 : v074912.w353828 G) (E : w198150) {b n : ℕ} {x : E.K}
    (hx : w854558 b E.y x) (hn : n ≤ b) : w854558 (G^[2] b) E.y ((n : E.K) * x) := by
  have hn' : w854558 (G b) E.y ((n : ℤ) : E.K) :=
    (w571516 E b x x hx hx).2.2.2.2.2 n (by simpa using hn.trans Nat.lt_two_pow_self.le)
  rw [Int.cast_natCast] at hn'
  exact (w571516 E (G b) _ _ hn' (w968506 hx (hG.v269580 b).le)).2.1

private theorem w674941 {x : w951984 g} {b c k : ℕ} (w532320 : 0 < k) (hk : k ^ b ≤ 2 ^ c)
    {q : Polynomial (MvPolynomial (w935068 g M) ℤ)} (hqm : q.Monic) (hqb : w596923 b q)
    (hq : q.eval₂ (eval₂Hom (Int.castRingHom (w951984 g)) (w131093 M)) x = 0) :
    ∃ q' : Polynomial (MvPolynomial (w935068 g M) ℤ), q'.Monic ∧ w596923 (b + c) q' ∧
      q'.eval₂ (eval₂Hom (Int.castRingHom (w951984 g)) (w131093 M)) ((k : w951984 g) * x) = 0 := by
  refine ⟨q.scaleRoots (k : MvPolynomial (w935068 g M) ℤ), (Polynomial.monic_scaleRoots_iff _).mpr hqm,
    ⟨?_, fun i => ?_⟩, ?_⟩
  · rw [Polynomial.natDegree_scaleRoots]
    exact hqb.1.trans (Nat.le_add_right _ _)
  · rw [Polynomial.coeff_scaleRoots, ← map_natCast (C : ℤ →+* MvPolynomial (w935068 g M) ℤ), ← map_pow]
    refine (w951798 _ Unit b c _ _).2.2.2.2.2.2.1 (hqb.2 i) ((w951798 _ Unit c c 0 0).2.2.2.1 _ ?_)
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (Nat.pow_le_pow_right w532320 ((Nat.sub_le _ _).trans hqb.1)).trans hk
  · simpa using Polynomial.scaleRoots_eval₂_eq_zero (eval₂Hom (Int.castRingHom (w951984 g)) (w131093 M))
      (s := (k : MvPolynomial (w935068 g M) ℤ)) hq

private theorem w303606 {α : Type} [AddCommMonoid α] (f : ℕ → α) (a b : ℕ) :
    ∑ d ∈ Finset.range a, (if d < b then f d else 0) = ∑ d ∈ Finset.range (min a b), f d := by
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp [lt_min_iff]

private theorem w992303 {L : Type} [Field L] [Algebra ℚ L] {R S : Subalgebra ℚ L}
    (h : ∀ a ∈ S, IsIntegral R a) {x : L} (hx : IsIntegral S x) : IsIntegral R x := by
  let f : S →+* integralClosure R L := (algebraMap S L).codRestrict (integralClosure R L) fun a => h a a.2
  obtain ⟨p, w527694, hp⟩ := hx
  exact isIntegral_trans x ⟨p.map f, w527694.map _, by rwa [Polynomial.eval₂_map]⟩

private theorem w924115 {L : Type} [Field L] [Algebra ℚ L] {R : Subalgebra ℚ L} {x : L} (hx : x ∈ R) :
    IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

private theorem w818564 {S : Subalgebra ℚ (w951984 g)} {x : w951984 g} {n : ℕ}
    (hn : 0 < n) (h : (n : w951984 g) * x ∈ S) : x ∈ S := by
  have hn' : (n : w951984 g) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (w951984 g))]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hn.ne')
  have h' := S.smul_mem h ((n : ℚ)⁻¹)
  rwa [Algebra.smul_def, map_inv₀, map_natCast, inv_mul_cancel_left₀ hn'] at h'

private theorem w789257 :
    Algebra.adjoin ℚ (Set.range (w131093 (g := g) M)) ≤ w407475 g M :=
  Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    exact Subalgebra.mem_map.mpr ⟨w252331 M a, w343485 M a, rfl⟩)

private theorem w729976 {r : w034115 g}
    (hr : r ∈ Algebra.adjoin ℚ (Set.range (w252331 (g := g) M))) :
    algebraMap (w034115 g) (w951984 g) r ∈ Algebra.adjoin ℚ (Set.range (w131093 (g := g) M)) := by
  set f := IsScalarTower.toAlgHom ℚ (w034115 g) (w951984 g)
  have h : f r ∈ (Algebra.adjoin ℚ (Set.range (w252331 (g := g) M))).map f :=
    Subalgebra.mem_map.mpr ⟨r, hr, rfl⟩
  rw [AlgHom.map_adjoin] at h
  refine Algebra.adjoin_mono ?_ h
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨a, rfl⟩

private theorem w680281 {s : Finset (w034115 g)}
    (hs : (w666587 g M : Set (w034115 g)) =
      Submodule.span (Algebra.adjoin ℚ (Set.range (w252331 (g := g) M))) (s : Set (w034115 g)))
    (N : Submodule (Algebra.adjoin ℚ (Set.range (w131093 (g := g) M))) (w951984 g))
    (hN : ∀ F ∈ s, algebraMap (w034115 g) (w951984 g) F ∈ N) {y : w951984 g}
    (hy : y ∈ w407475 g M) : y ∈ N := by
  obtain ⟨F, hF, rfl⟩ := Subalgebra.mem_map.mp hy
  have hF' : F ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (w252331 (g := g) M))) (s : Set _) := by
    rw [← SetLike.mem_coe, ← hs]; exact hF
  clear hF hy
  induction hF' using Submodule.span_induction with
  | mem x hx => exact hN x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact N.smul_mem (⟨_, w729976 a.2⟩ : Algebra.adjoin ℚ _) hx

private theorem w163714 (hfin : w399623 g M) {x : w951984 g}
    (hx : x ∈ w407475 g M) : IsIntegral (Algebra.adjoin ℚ (Set.range (w131093 (g := g) M))) x := by
  classical
  obtain ⟨s, hs⟩ := hfin
  set w466090 := Algebra.adjoin ℚ (Set.range (w131093 (g := g) M))
  set f := IsScalarTower.toAlgHom ℚ (w034115 g) (w951984 g)
  set N : Submodule w466090 (w951984 g) := Submodule.span w466090 (f '' (s : Set (w034115 g)))
  have hsub₁ : ∀ y ∈ w407475 g M, y ∈ N := fun y hy =>
    w680281 hs N (fun F hF => Submodule.subset_span ⟨F, hF, rfl⟩) hy
  have w831474 : ∀ y ∈ N, y ∈ w407475 g M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F, hFs, rfl⟩ := hx
      exact Subalgebra.mem_map.mpr ⟨F, by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span hFs, rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def]
      exact mul_mem (w789257 a.2) hx
  refine isIntegral_of_smul_mem_submodule N ?_ ⟨s.image f, by rw [Finset.coe_image]⟩ x
    fun n hn => hsub₁ _ (mul_mem hx (w831474 n hn))
  exact fun h => one_ne_zero ((Submodule.mem_bot _).mp (h ▸ hsub₁ 1 (one_mem _)))

private theorem w382907 (o : Option (w935068 g M ⊕ Frame g M ⊕ (Fin g → w935068 g M))) :
    w874278 g M o ∈ w407475 g M := by
  rcases o with _ | a | f | E
  · exact Subalgebra.mem_map.mpr ⟨_, w536690 M, rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, w343485 M a, rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, w616626 M f, rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, w740119 M E, rfl⟩

private theorem w909528 (P : w466598 g M) (q : Polynomial (MvPolynomial (w935068 g M) ℤ))
    (y : P.η) : aeval P.w763552 (q.eval₂ (rename Sum.inl).toRingHom (X (.inr y) : MvPolynomial P.v185394 ℤ)) =
      q.eval₂ (eval₂Hom (Int.castRingHom (w951984 g)) (w131093 M)) (P.gen y) := by
  have hφ : ((aeval P.w763552 : MvPolynomial P.v185394 ℤ →ₐ[ℤ] w951984 g) : MvPolynomial P.v185394 ℤ →+* w951984 g).comp
      (rename Sum.inl).toRingHom = eval₂Hom (Int.castRingHom (w951984 g)) (w131093 M) :=
    MvPolynomial.ringHom_ext (fun c => by simp) (fun a => by simp [w466598.w763552])
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, hφ, AlgHom.coe_toRingHom, aeval_X]
  rfl

theorem v028541 {G : ℕ → ℕ} (hG : w767388 G) (hT : w247482 G) (hF : w231086) (w926297 : w131898 g M)
    {s : ℕ} (hs : g + M ≤ s) (hw : w786004 s (w918602 g M)) : ∃ P : w466598 g M, w340785 P (G^[12] s) := by
  classical
  obtain ⟨τ, hτ, y, hy, w346044, w349006, hsize⟩ := hw
  let E : w198150 := w198150.mk (w660187 g) τ y hy
  let ψ : w951984 g →+* E.K := w415910 g
  have w571713 : ∀ o, w854558 s E.y (ψ (w874278 g M o)) := fun o => by
    rw [show ψ (w874278 g M o) = w918602 g M (.inl o) from w702187 o]
    exact hsize _
  have w571516 : v074912.w353828 G := hT.1.1.1
  have hle : ∀ {i j : ℕ}, i ≤ j → G^[i] s ≤ G^[j] s := fun h => hG.w324033 h le_rfl
  have hsG : ∀ i, s ≤ G^[i] s := fun i => hG.w016201 i s
  have hfin : w399623 g M := w926297.2.2.2.1
  have w970408 : card (Option (w935068 g M ⊕ Frame g M ⊕ (Fin g → w935068 g M))) ≤ s :=
    (Fintype.card_le_of_injective _ Sum.inl_injective).trans w349006
  have w867651 : card (w935068 g M) ≤ s :=
    (Fintype.card_le_of_injective (fun a => (some (Sum.inl a) : Option (w935068 g M ⊕ Frame g M ⊕
      (Fin g → w935068 g M)))) fun a b h => by simpa using h).trans w970408
  have w318921 : card (Frame g M ⊕ (Fin g → w935068 g M)) ≤ s :=
    (Fintype.card_le_of_injective (fun o => (some (Sum.inr o) : Option (w935068 g M ⊕ Frame g M ⊕
      (Fin g → w935068 g M)))) fun a b h => by simpa using h).trans w970408
  have hw0 : E.w889322 s fun o => ψ (w874278 g M o) := ⟨w346044, w970408, w571713⟩
  have hθ : ∀ b, s ≤ b → E.w889322 b fun a => ψ (w131093 M a) := fun b hb =>
    w590140 ⟨w346044, w867651, fun a => w571713 (some (.inl a))⟩ hb
  have w656272 : Algebra.adjoin ℚ (Set.range (w131093 (g := g) M)) ≤ w181654 g M :=
    Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact Algebra.subset_adjoin ⟨some (.inl a), rfl⟩)
  have w610352 : w181654 g M ≤ w407475 g M :=
    Algebra.adjoin_le (Set.range_subset_iff.mpr w382907)
  have w299800 : ∀ x, IsIntegral (w181654 g M) x →
      IsIntegral (Algebra.adjoin ℚ (Set.range (w131093 (g := g) M))) x := fun x hx =>
    w992303 (fun a ha => w163714 hfin (w610352 ha)) hx
  obtain ⟨z, w394294, w525093, w477261⟩ := w633502 hT.2.2.2.2.2.2.2 E ψ hw0
  choose D xs hxs hsum using fun i => w208355 (w525093 i).1 (w525093 i).2
  have w629137 := fun i => w723650 hT.1 hG E ψ (hs.trans (hG.v269580 s).le) (w590140 hw0 (hG.v269580 s).le)
    (w525093 i).1 (w394294.2.2 i) (fun d => ⟨(hxs i d).1, (hxs i d).2.1⟩) (hsum i)
  let K := G^[4] (G s)
  have w521865 : ∀ i, ∀ d < D i, K ≤ d → xs i d = 0 := fun i => (w629137 i).1
  have w316976 : ∀ i, ∀ d < D i, w854558 K E.y (ψ (xs i d)) := fun i => (w629137 i).2
  have hK : K ≤ G^[5] s := le_rfl
  have hsK : s ≤ K := hsG 5
  let fr : Fin (G s) → Fin K → w951984 g := fun i d => if (d : ℕ) < D i then xs i d else 0
  have w428832 : ∀ i (d : Fin K), w677134 d (fr i d) := fun i d => by
    simp only [fr]
    split_ifs
    · exact (hxs i d).1
    · simpa using (hxs i d).1.v172046 0
  have w835478 : ∀ i d, fr i d ∈ w868461 g M := fun i d => by
    simp only [fr]
    split_ifs
    exacts [(hxs i d).2.1, zero_mem _]
  have w749870 : ∀ i d, IsIntegral (w181654 g M) (fr i d) := fun i d => by
    simp only [fr]
    split_ifs
    exacts [(hxs i d).2.2, isIntegral_zero]
  have w836582 : ∀ i d, w854558 K E.y (ψ (fr i d)) := fun i d => by
    simp only [fr]
    split_ifs with h
    · exact w316976 i d h
    · rw [map_zero]
      exact w568469 _ (le_trans (by omega : 1 ≤ s + 2) ((hG.w188650 s).trans (hG.w016201 4 (G s))))
  have w797330 : ∀ i, z i = ∑ d : Fin K, fr i d := fun i => by
    have h1 : ∑ d : Fin K, fr i d = ∑ d ∈ Finset.range K, (if d < D i then xs i d else 0) :=
      Fin.sum_univ_eq_sum_range (fun d => if d < D i then xs i d else 0) K
    rw [h1, w303606, min_comm, ← w303606, hsum i]
    refine Finset.sum_congr rfl fun d hd => ?_
    split_ifs with h
    · rfl
    · exact w521865 i d (Finset.mem_range.mp hd) (not_lt.mp h)
  choose m hm0 w542088 q hqm hqb w689728 using fun i d =>
    w128527 hT.1 hG E ψ (hθ K hsK) (w836582 i d) (w299800 _ (w749870 i d))
  let w990832 : Frame g M ⊕ (Fin g → w935068 g M) → w951984 g := fun o => w874278 g M (some (.inr o))
  choose w824006 w587418 w314815 w338216 w897223 w519362 w407008 using fun o =>
    w128527 hT.1 hG E ψ (hθ s le_rfl) (w571713 (some (.inr o)))
      (w163714 hfin (w382907 (some (.inr o))))
  let n := ∏ o, w824006 o
  have w143865 : 0 < n := Finset.prod_pos fun o _ => w587418 o
  have hnle : n ≤ G^[4] s :=
    (Finset.prod_le_pow_card _ _ _ fun o _ => w314815 o).trans
      ((Nat.pow_le_pow_right ((hG.v269580 _).trans_le' (Nat.zero_le _)) (by rw [Finset.card_univ]; exact w318921)).trans
        (hG.v049081 (i := 3) (b := s) le_rfl (hsG 3)))
  have w090621 : ∀ o, ∃ q' : Polynomial (MvPolynomial (w935068 g M) ℤ), q'.Monic ∧
      w596923 (G^[12] s) q' ∧
      q'.eval₂ (eval₂Hom (Int.castRingHom (w951984 g)) (w131093 M)) ((n : w951984 g) * w990832 o) = 0 := by
    intro o
    obtain ⟨k, hk⟩ : w824006 o ∣ n := Finset.dvd_prod_of_mem w824006 (Finset.mem_univ o)
    have w532320 : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk; omega
    have hkle : k ≤ n := by rw [hk]; exact Nat.le_mul_of_pos_left k (w587418 o)
    have w627276 : k ^ G^[3] s ≤ 2 ^ G^[5] s :=
      (Nat.pow_le_pow_left (hkle.trans hnle) _).trans ((Nat.pow_le_pow_right (by omega) (hle (by norm_num))).trans
        ((hG.v049081 le_rfl le_rfl).trans Nat.lt_two_pow_self.le))
    obtain ⟨q', h1, h2, h3⟩ := w674941 w532320 w627276 (w897223 o) (w519362 o) (w407008 o)
    refine ⟨q', h1, w069882 h2 ((hG.v707039 (hle (by norm_num)) le_rfl).trans (hle (by norm_num))), ?_⟩
    rw [show (n : w951984 g) * w990832 o = (k : w951984 g) * ((w824006 o : w951984 g) * w990832 o) by
      rw [hk]; push_cast; ring]
    exact h3
  have w432456 : algebraMap ℂ (w951984 g) (w794249 M) = w874278 g M none :=
    IsScalarTower.algebraMap_apply ℂ (w034115 g) (w951984 g) _
  let gen : Unit ⊕ ((Frame g M ⊕ (Fin g → w935068 g M)) ⊕ (Fin (G s) × Fin K)) → w951984 g :=
    Sum.elim (fun _ => algebraMap ℂ (w951984 g) (w794249 M))
      (Sum.elim (fun o => (n : w951984 g) * w990832 o) fun p => (m p.1 p.2 : w951984 g) * fr p.1 p.2)
  let wt : Unit ⊕ ((Frame g M ⊕ (Fin g → w935068 g M)) ⊕ (Fin (G s) × Fin K)) → ℕ :=
    Sum.elim (fun _ => 0) (Sum.elim (Sum.elim (fun _ => w277345 g) fun _ => g + 2) fun p => (p.2 : ℕ))
  have w175690 : ∀ l, ∃ q : Polynomial (MvPolynomial (w935068 g M) ℤ), q.Monic ∧ w596923 (G^[12] s) q ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (w951984 g)) (w131093 M)) (gen l) = 0 := by
    rintro (_ | o | ⟨i, d⟩)
    · have hM : 0 < M := w926297.2.1
      have hN : 8 * M ^ 2 ≠ 0 := by positivity
      refine ⟨Polynomial.X ^ (8 * M ^ 2) - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hN, ⟨?_, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.natDegree_X_pow_sub_C]
        have hMs : M ≤ G^[1] s := (by omega : M ≤ s).trans (hsG 1)
        have w376869 : 8 ≤ G^[2] s := (by norm_num : 8 ≤ 1000).trans (hG.w397981 s)
        have w432643 : M * M ≤ G^[2] s := hG.v904578 hMs hMs
        rw [sq]
        exact (hG.v904578 w376869 w432643).trans (hle (by norm_num))
      · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        have hC : ∀ c : ℤ, c.natAbs ≤ 1 → v992012 (G^[12] s) (C c : MvPolynomial (w935068 g M) ℤ) :=
          fun c hc => (w951798 _ Unit (G^[12] s) 0 0 0).2.2.2.1 c (hc.trans Nat.one_le_two_pow)
        split_ifs
        · simpa using hC 0 (by norm_num)
        · simpa using hC 1 (by norm_num)
        · simpa using hC (-1) (by norm_num)
        · simpa using hC 0 (by norm_num)
      · have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN).pow_eq_one
        push_cast at h
        simp [gen, w794249, ← map_pow, h]
    · exact w090621 o
    · exact ⟨q i d, hqm i d, w069882 (hqb i d)
        ((hG.w907279 3 hK).trans (hle (by norm_num))), w689728 i d⟩
  have w263236 : ∀ l, w677134 (wt l) (gen l) := by
    rintro (_ | (f | E') | ⟨i, d⟩)
    · change w677134 0 (algebraMap ℂ (w951984 g) (w794249 M))
      rw [IsScalarTower.algebraMap_apply ℂ (w034115 g) (w951984 g)]
      exact w016911 (w817499 _)
    · have h := (w016911 (w656840 M f)).v172046 (n : ℤ)
      rw [Int.cast_natCast] at h
      exact h
    · have h := (w016911 (w808388 M E')).v172046 (n : ℤ)
      rw [Int.cast_natCast] at h
      exact h
    · have h := (w428832 i d).v172046 (m i d : ℤ)
      rw [Int.cast_natCast] at h
      exact h
  have w045329 : ∀ l, gen l ∈ w868461 g M := by
    rintro (_ | o | ⟨i, d⟩)
    · change algebraMap ℂ (w951984 g) (w794249 M) ∈ _
      rw [w432456]
      exact Subfield.subset_closure ⟨none, rfl⟩
    · exact mul_mem (natCast_mem _ n) (Subfield.subset_closure ⟨some (.inr o), rfl⟩)
    · exact mul_mem (natCast_mem _ _) (w835478 i d)
  have w571711 : ∀ x ∈ w868461 g M, x ∈ w165526 g M := fun x hx =>
    (Subfield.closure_le.mpr (Set.range_subset_iff.mpr fun o =>
      w860980 g M (w382907 o))) hx
  set A := Algebra.adjoin ℚ (Set.range (Sum.elim (w131093 M) gen))
  have w144653 : ∀ o, w874278 g M o ∈ A := by
    rintro (_ | a | o)
    · rw [← w432456]
      exact Algebra.subset_adjoin ⟨.inr (.inl ()), rfl⟩
    · exact Algebra.subset_adjoin ⟨.inl a, rfl⟩
    · exact w818564 w143865 (Algebra.subset_adjoin ⟨.inr (.inr (.inl o)), rfl⟩)
  have hRA : w181654 g M ≤ A := Algebra.adjoin_le (Set.range_subset_iff.mpr w144653)
  have w338755 : ∀ i, z i ∈ A := fun i => by
    rw [w797330 i]
    exact Subalgebra.sum_mem _ fun d _ =>
      w818564 (hm0 i d) (Algebra.subset_adjoin ⟨.inr (.inr (.inr (i, d))), rfl⟩)
  have w171892 : ∀ x ∈ w868461 g M, IsIntegral (w181654 g M) x → x ∈ A := by
    intro x hx hi
    have h := w477261 x hx hi
    clear hx hi
    induction h using Submodule.span_induction with
    | mem x hx' =>
      obtain ⟨i, rfl⟩ := hx'
      exact w338755 i
    | zero => exact zero_mem _
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | smul a _ _ h =>
      rw [Subalgebra.smul_def]
      exact mul_mem (hRA a.2) h
  have w192098 : w407475 g M ≤ A := by
    intro x hx
    have h := hF g M w926297 x (w860980 g M hx)
    have hr : (Set.range fun o => w918602 g M (.inl o)) = (w415910 g) '' Set.range (w874278 g M) := by
      ext t
      constructor
      · rintro ⟨o, rfl⟩
        exact ⟨_, ⟨o, rfl⟩, w702187 o⟩
      · rintro ⟨_, ⟨o, rfl⟩, rfl⟩
        exact ⟨o, (w702187 o).symm⟩
    rw [hr, ← RingHom.map_field_closure] at h
    obtain ⟨x', hx', hxx⟩ := Subfield.mem_map.mp h
    rw [(w415910 g).injective hxx] at hx'
    exact w171892 x hx' (w992303 (fun a ha => w924115 (w656272 ha))
      (w163714 hfin hx))
  have w313142 : ∀ l, IsIntegral (w181654 g M) (gen l) := by
    rintro (_ | o | ⟨i, d⟩)
    · change IsIntegral _ (algebraMap ℂ (w951984 g) (w794249 M))
      rw [w432456]
      exact w924115 (Algebra.subset_adjoin ⟨none, rfl⟩)
    · exact w924115 (mul_mem (natCast_mem _ n) (Algebra.subset_adjoin ⟨some (.inr o), rfl⟩))
    · exact (w924115 (natCast_mem _ _)).mul (w749870 i d)
  have hAF : ∀ a ∈ A, a ∈ w868461 g M := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      rcases l with a | l
      exacts [Subfield.subset_closure ⟨some (.inl a), rfl⟩, w045329 l]
    | algebraMap r =>
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ r
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  have hAI : ∀ a ∈ A, IsIntegral (w181654 g M) a := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      rcases l with a | l
      exacts [w924115 (Algebra.subset_adjoin ⟨some (.inl a), rfl⟩), w313142 l]
    | algebraMap r => exact w924115 (Subalgebra.algebraMap_mem _ r)
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | mul _ _ _ _ h1 h2 => exact h1.mul h2
  have hnormal : IsIntegrallyClosed A := by
    rw [isIntegrallyClosed_iff (FractionRing A)]
    intro x hx
    let phi : FractionRing A →+* w951984 g :=
      IsFractionRing.lift (g := algebraMap A (w951984 g)) Subtype.val_injective
    have hφ : ∀ a : A, phi (algebraMap A (FractionRing A) a) = a := fun a => IsFractionRing.lift_algebraMap _ _
    have hcomp : phi.comp (algebraMap A (FractionRing A)) = algebraMap A (w951984 g) := RingHom.ext hφ
    have hxA : IsIntegral A (phi x) := by
      obtain ⟨p, w527694, hp⟩ := hx
      refine ⟨p, w527694, ?_⟩
      have h := congrArg phi hp
      rwa [Polynomial.hom_eval₂, hcomp, map_zero] at h
    have hxF : phi x ∈ w868461 g M := by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
      rw [map_div₀, hφ, hφ]
      exact div_mem (hAF _ a.2) (hAF _ b.2)
    refine ⟨⟨phi x, w171892 _ hxF (w992303 hAI hxA)⟩, phi.injective ?_⟩
    rw [hφ]
  refine ⟨{
    η := Unit ⊕ ((Frame g M ⊕ (Fin g → w935068 g M)) ⊕ (Fin (G s) × Fin K))
    w330885 := inferInstance
    w958949 := inferInstance
    wt := wt
    gen := gen
    root := .inl ()
    w139191 := rfl
    w847378 := rfl
    w857739 := w263236
    w859859 := fun l => w571711 _ (w045329 l)
    integral := fun l => (w175690 l).imp fun _ h => ⟨h.1, h.2.2⟩
    w362094 := w192098
    normal := hnormal }, ?_⟩
  refine ⟨hs.trans (hsG 12), ⟨τ, hτ, y, hy, w346044.trans (hsG 12), ?_, ?_⟩, ?_, ?_, ?_⟩
  ·
    have hX : 1000 ≤ G^[6] s := (hG.w397981 s).trans (hle (by norm_num))
    have hGK : G s * K ≤ G^[6] s := hG.v904578 (i := 5) (hle (i := 1) (j := 5) (by norm_num)) hK
    have h5 : s ≤ G^[6] s := hsG 6
    have w477127 : G^[6] s * G^[6] s ≤ G^[12] s := (hG.v904578 le_rfl le_rfl).trans (hle (by norm_num))
    have w198536 : 5 * G^[6] s ≤ G^[6] s * G^[6] s := Nat.mul_le_mul_right _ (by omega)
    simp only [w466598.v185394, card_sum, card_prod, card_fin, card_unit] at w318921 w867651 w349006 ⊢
    linarith
  · rintro ((a | (_ | o | ⟨i, d⟩)) | l)
    · exact w968506 (w571713 (some (.inl a))) (hsG 12)
    · change w854558 _ E.y (ψ (algebraMap ℂ (w951984 g) (w794249 M)))
      rw [w432456]
      exact w968506 (w571713 none) (hsG 12)
    · change w854558 _ E.y (ψ ((n : w951984 g) * w990832 o))
      rw [map_mul, map_natCast]
      exact w968506 (w176094 hG w571516 E (w968506 (w571713 (some (.inr o))) (hsG 4)) hnle)
        ((hG.w907279 2 le_rfl).trans (hle (by norm_num)))
    · change w854558 _ E.y (ψ ((m i d : w951984 g) * fr i d))
      rw [map_mul, map_natCast]
      exact w968506 (w176094 hG w571516 E (w968506 (w836582 i d) (hG.w016201 3 K))
        (w542088 i d)) (((hG.w907279 2 (le_refl (G^[3] K))).trans (hG.w907279 5 hK)).trans
          (hle (by norm_num)))
    · exact w968506 (hsize l) (hsG 12)
  · rintro (_ | (f | E') | ⟨i, d⟩)
    · exact Nat.zero_le _
    · change w277345 g ≤ _
      have hg : g ≤ s := by omega
      have h1 : w277345 g ≤ (s + 2) * (s + 2) := by
        have := Nat.div_le_self (g * (g + 1)) 2
        simp only [w277345]
        nlinarith
      exact h1.trans ((hG.v904578 (i := 1) (hG.w188650 s) (hG.w188650 s)).trans (hle (by norm_num)))
    · change g + 2 ≤ _
      exact (by omega : g + 2 ≤ s + 2).trans ((hG.w188650 s).trans (hle (by norm_num : 1 ≤ 12)))
    · exact d.2.le.trans (hK.trans (hle (by norm_num)))
  · intro l
    obtain ⟨q', h1, h2, h3⟩ := w175690 l
    refine ⟨q', h1, h2, RingHom.mem_ker.2 ?_⟩
    rw [w909528]
    exact h3
  · exact ⟨n, w143865, hnle.trans (hle (by norm_num)), fun f => ⟨.inr (.inl (.inl f)), rfl⟩,
      fun E' => ⟨.inr (.inl (.inr E')), rfl⟩⟩

end w439130.w611278.w808686
