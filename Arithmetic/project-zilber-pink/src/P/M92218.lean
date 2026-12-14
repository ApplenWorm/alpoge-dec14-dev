import P.M13006
import P.M07433
import P.M47081

set_option autoImplicit false
noncomputable section
namespace w399838.w424436.w333915
open w581521 w581521.w851932 Matrix Finset Polynomial w399838.w060607
variable {F G : Sc} {R n a c : ℕ} (g : w265480 F)
include g

theorem w595379 (k R : ℕ) : A (9 * k) R ≤ F^[k] R := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply', mul_add, add_comm, ← w400815]; exact (g.le _).trans (g.mono ih)
omit g in
theorem v512875 (j : ℕ) : F (F^[j] R) ≤ F^[j + 1] R := (Function.iterate_succ_apply' F j R).ge
variable (b : w524132 R)
include b
omit g in
theorem w404815 {K : Type} [CommRing K] (l : c ≤ R) : w123946 R (c : K) := by
  simpa using w511838 (K := K) (c := c) (R := R) (by simpa using l) (w583709 b)
section
variable (j : ℕ) {K ι : Type} [CommRing K] {x y : K} {s : Finset ι} {u v : ι → K}
theorem v665522 (h : a ≤ F^[j] R) (h' : c ≤ F^[j] R) : a * c ≤ F^[j + 1] R :=
  (v904578 h h').trans ((w578259 g (w244288 g b j) (k := 1)).trans (v512875 j))
theorem w613781 (h : a ≤ F^[j] R) (h' : c ≤ F^[j] R) : a ^ c ≤ F^[j + 1] R :=
  (v049081 (le_add_right h) (le_add_right h')).trans ((w578259 g (w244288 g b j) (k := 1)).trans (v512875 j))
theorem v132842 (h : a ≤ F^[j] R) (h' : c ≤ F^[j] R) : a + c ≤ F^[j + 1] R := (w502888 g (w244288 g b j) h h').trans (v512875 j)
theorem w811987 (h : w123946 (F^[j] R) x) (h' : w123946 (F^[j] R) y) : w123946 (F^[j + 1] R) (x + y) := w758391 (w321025 g (w244288 g b j) h h') (v512875 j)
theorem w814714 (h : w123946 (F^[j] R) x) (h' : w123946 (F^[j] R) y) : w123946 (F^[j + 1] R) (x - y) := w758391 (w639463 g (w244288 g b j) h h') (v512875 j)
theorem w278095 (l : #s ≤ F^[j] R) (h : w734571 (F^[j] R) u) : w123946 (F^[j + 1] R) (∏ i ∈ s, u i) :=
  w758391 (w669405 g (w244288 g b j) l fun i _ => h i) (v512875 j)
theorem w139615 (l : #s ≤ F^[j] R) (h : w734571 (F^[j] R) u) (h' : w734571 (F^[j] R) v) : w123946 (F^[j + 1] R) (∑ i ∈ s, u i * v i) :=
  w758391 (w229536 g (w244288 g b j) l h h') (v512875 j)
theorem w619242 (h : w123946 (F^[j] R) x) (l : c ≤ F^[j] R) : w123946 (F^[j + 1] R) (x ^ c) := by
  have := w278095 g b j (s := range c) ((card_range c).trans_le l) fun _ => h
  rwa [prod_const, card_range] at this
theorem w084356 {x : ℂ} {z : ℤ} (h : w123946 (F^[j] R) x) (l : |z| ≤ (F^[j] R : ℕ)) : w123946 (F^[j + 1] R) (x ^ z) := by
  obtain ⟨k, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [zpow_natCast]; exact w619242 g b j h (by simpa using l)
  · rw [_root_.zpow_neg, zpow_natCast]; exact w128281 (w619242 g b j h (by simpa using l))
end
theorem w701883 (l : n ≤ R) {M : w427199 n ℚ} (h : w943200 R M) (l' : c ≤ R) : w943200 (F^[2] R) (M ^ c) := by
  have B := w774495 g b
  have : ∀ k, w943200 (w857491^[8 * k] (F R)) (M ^ k) := fun k => by
    induction k with
    | zero => exact fun i j => by rw [pow_zero, one_apply]; split_ifs; exacts [w428646 B, w031921 (w583709 B)]
    | succ k ih =>
      have e := (w389279 g R).trans (w180749 (8 * k) _)
      intro i j
      rw [pow_succ, show 8 * (k + 1) = 4 + (4 + 8 * k) by ring, Function.iterate_add_apply, Function.iterate_add_apply, mul_apply]
      exact w430289 ((card_fin n).trans_le (l.trans (e.trans (w180749 4 _)))) fun t _ => w722621 (ih i t) (w758391 (h t j) e) ((w583709 b).trans e)
  have e : 32 * c ≤ F R := (v904578 (w583709 b) l').trans (w578259 g b (k := 1))
  exact (this c).mono ((w325292 (R := F R) (by omega)).trans ((w476376 g (F^[1] R)).trans (v512875 1)))

theorem w344779 (l : n ≤ R) {M : w427199 n ℚ} (h : w943200 R M) : ∃ P : ℚ[X], w599178 (F^[16] R) (aeval M P) ∧ Set.InjOn (aeval · P) (w022064 M) ∧
    ∀ x ∈ w022064 M, aeval x P ≠ 0 ∧ ∀ y ∈ w022064 M, x + y ∈ w022064 M → aeval (x + y) P = aeval x P * aeval y P := by
  classical
  have B := w244288 g b
  obtain ⟨Λ, e, lc⟩ : ∃ Λ : Finset ℂ, w022064 M = Λ ∧ Λ.card ≤ (minpoly ℚ M).natDegree := ⟨_, rootSet_def _ _,
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)⟩
  have dg : (minpoly ℚ M).natDegree ≤ n :=
    (natDegree_le_of_dvd M.minpoly_dvd_charpoly M.charpoly_monic.ne_zero).trans_eq (by simp)
  replace lc := (lc.trans dg).trans l
  have w126696 : ∀ t : Λ, w123946 (F^[5] R) (t : ℂ) := fun t => by
    obtain ⟨z, z0, w617143⟩ := w788531 M (e.ge t.2)
    exact w758391 (v436134.w648953 b ((Fintype.card_fin n).trans_le l) (h.map _) z0 w617143) ((w894628 (by omega) R).trans (w595379 g 5 R))
  have w462446 : A 1 (F^[2] R) ≤ F^[3] R := (w476376 g _).trans (v512875 2)
  obtain ⟨u, u1, χ, c1, c2, w915672⟩ := w729700 Λ (A 1 (F^[2] R))
    (fun σ a ha => e.le (rootSet_mapsTo σ.toRingHom.toRatAlgHom (e.ge ha))) (fun a a' ne => by
      obtain ⟨ψ, hψ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℚ (a - a' : ℂ)).1 (sub_ne_zero.2 (Subtype.coe_ne_coe.2 ne)))
      obtain ⟨x, ⟨x1, w838305⟩, w862646⟩ := (K.v783589.w153067 Λ (F^[2] R) {v | ∃ a b c : Λ, (c : ℂ) = a + b ∧
          v = fun i => (Pi.single a 1 : Λ → ℂ) i + (Pi.single b 1 : Λ → ℂ) i - (Pi.single c 1 : Λ → ℂ) i} (B 2)
        ((Fintype.card_coe Λ).trans_le (lc.trans (up g R 0 2))) (by
          rintro _ ⟨p, q, r, -, rfl⟩
          exact w105967.2 fun i => w814714 g b 1 (w811987 g b 0 (w337737 b p i) (w337737 b q i)) (w337737 (B 1) r i))).2
        (.X a - .X a') ((MvPolynomial.totalDegree_sub _ _).trans (le_trans (by simp) (w583709 (B 2) (k := 1)))) ⟨fun i => ψ i, by
          rintro _ ⟨p, q, r, k, rfl⟩
          simp [dotProduct, add_mul, sub_mul, sum_add_distrib, Pi.single_apply, k], by
          rw [map_sub] at hψ
          simpa using (Rat.cast_ne_zero (α := ℂ)).2 hψ⟩
      have w379932 : ∀ i, ((x i).num : ℚ) = x i := fun i => Rat.coe_int_num_of_den_eq_one (w838305 i).1
      refine ⟨fun i => (x i).num, fun p q r k => ?_, fun i => ?_, fun k => w862646 ?_⟩
      · have := x1 _ ⟨p, q, r, k, rfl⟩
        simp only [dotProduct, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
          sum_ite_eq', mem_univ, if_true, sub_eq_zero] at this
        rw [← w379932 p, ← w379932 q, ← w379932 r] at this
        exact_mod_cast this.symm
      · have := (w838305 i).2
        rw [← w379932 i] at this
        exact_mod_cast this
      · rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X, ← w379932 a, ← w379932 a', show (x a).num = (x a').num from k, sub_self])
    (M := F^[7] R) (v665522 g b 6 (w613781 g b 5 (v132842 g b 4 (v665522 g b 3 (w583709 (B 3)) w462446) (w583709 (B 4))) (lc.trans (up g R 0 5)))
      ((v665522 g b 3 w462446 w462446).trans (up g R 4 6)))
  replace u1 : u ≤ F^[11] R := u1.trans (v665522 g b 10 ((v665522 g b 0 lc lc).trans (up g R 1 10))
    (v132842 g b 9 (v665522 g b 8 (lc.trans (up g R 0 8)) (v132842 g b 7 le_rfl le_rfl)) (w583709 (B 9))))
  obtain ⟨P, hP⟩ := w034678 (minpoly ℚ M) χ fun σ a ha => c1 σ a (e.le ha)
  have w097175 := minpoly.monic (w516004 M)
  obtain ⟨y, w223984, y2⟩ := (v957874 g.le (F^[14] R) (Fin (n + 1)) Λ (of fun t k => (t : ℂ) ^ k.1) (fun t => χ t) ⊥ (B 14)
    ((Fintype.card_fin _).trans_le ((v132842 g b 0 l (w583709 b)).trans (up g R 1 14)))
    (fun t k => w758391 (w619242 g b 5 (w126696 t) ((Nat.lt_succ_iff.1 k.2).trans (l.trans (up g R 0 5)))) (up g R 6 14)) fun t => by
      obtain ⟨k, w456038, w475049⟩ := (w915672 t t.2).1
      beta_reduce
      rw [w475049]
      exact w278095 g b 13 ((Fintype.card_coe Λ).trans_le (lc.trans (up g R 0 13))) fun s => w084356 g b 12
        (w811987 g b 11 (w404815 (B 11) u1) (w758391 (w126696 s) (up g R 5 11))) ((w456038 s).trans (Nat.cast_le.2 (up g R 7 12)))).2
    (fun k => (P %ₘ minpoly ℚ M).coeff k) (funext fun t => by
      rw [← hP t (e.ge t.2), ← aeval_modByMonic_eq_self_of_root (q := minpoly ℚ M) (mem_rootSet.1 (e.ge t.2)).2,
        aeval_eq_sum_range' (Nat.lt_succ_of_le ((natDegree_modByMonic_le P w097175).trans dg)), sum_range]
      simp only [mulVec, dotProduct, of_apply, Rat.smul_def, mul_comm])
  have ev : ∀ t ∈ Λ, aeval t (∑ k : Fin (n + 1), monomial k.1 (y k)) = χ t := fun t ht => by
    refine Eq.trans ?_ (congrFun w223984 ⟨t, ht⟩)
    simp only [map_sum, aeval_monomial, mulVec, dotProduct, of_apply, eq_ratCast, mul_comm]
  refine ⟨∑ k : Fin (n + 1), monomial k.1 (y k), fun i j => ?_, e ▸ fun s hs t ht k => c2 hs ht ((ev s hs).symm.trans (k.trans (ev t ht))),
    e ▸ fun s hs => ⟨(ev s hs).symm ▸ (w915672 s hs).2.1, fun t ht k => by rw [ev s hs, ev t ht, ev _ k, (w915672 s hs).2.2 t ht k]⟩⟩
  simp only [map_sum, aeval_monomial, ← Algebra.smul_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact w139615 g b 15 ((card_fin _).trans_le ((v132842 g b 0 l (w583709 b)).trans (up g R 1 15))) (y2.mono (v512875 14)) fun k =>
    w758391 (w701883 g b l h ((Nat.lt_succ_iff.1 k.2).trans l) i j) (up g R 2 15)

omit g b in
theorem v709014 (h : w961495 F G) : w973852 G := fun D 𝔱 x R s t m => by
  have g := h.1
  have b := s.1
  have l : D.n ≤ R := s.2.1
  refine w287092 D 𝔱 x m (w734571 (F^[5] R)) (w599178 (G R)) (fun i j => ?_) (fun ι V f c k => ?_) fun a ha => ?_
  · rw [one_apply]; split_ifs
    exacts [w428646 (b.trans (h.v858917 R 0)), w031921 ((w583709 b).trans (h.v858917 R 0))]
  · obtain ⟨v, v1, v2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ {x ∈ 𝔱 | w734571 R x}
    have r := ((Submodule.finrank_le (Submodule.span ℚ {x ∈ 𝔱 | w734571 R x})).trans_eq (Module.finrank_fin_fun ℚ)).trans l
    obtain ⟨u, u1, w780697⟩ := v207764 ((Submodule.span_range_subtype_eq_top_iff 𝔱 fun i => (v1 i).1).2
      (v2.trans (le_antisymm (Submodule.span_le.2 fun _ a => a.1) t))) V f k
    replace u1 : u ≤ F^[3] R := u1.trans (v665522 g b 2 (c.trans (v132842 g b 1 (v665522 g b 0 l l) (l.trans (up g R 0 1)))) (r.trans (up g R 0 2)))
    refine ⟨_, fun i => ?_, w780697⟩
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact w139615 g b 4 ((card_fin _).trans_le (r.trans (up g R 0 4))) (fun k => w619242 g b 3 (w404815 (w244288 g b 3) u1)
      (k.2.le.trans (r.trans (up g R 0 3)))) fun k => w758391 ((v1 k).2 i) (up g R 0 4)
  · exact (w344779 g (w244288 g b 6) (l.trans (up g R 0 6)) ((w747043 g (s.mono (up g R 0 5)) ha).mono (v512875 5))).imp fun P p =>
      ⟨w943200.mono ((Function.iterate_add_apply F 16 6 R).ge.trans (h.v858917 R _)) p.1, p.2⟩

end w399838.w424436.w333915
