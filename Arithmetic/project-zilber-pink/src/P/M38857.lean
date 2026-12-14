import P.M35161
import P.M14378
import P.M43601

set_option autoImplicit false
noncomputable section
namespace w399838.w424436.w284653
open w581521 Matrix Finset w060607 K K.P
open w581521.w441269 hiding w943200 w230289 v071449 w816339 v080436

section
variable {S : K.Sc} {j : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {M N : w892880 ι}
theorem w758487 {r : ℕ} {A : w290879 r} {ϖ v : w719592 r} {s : Finset (w719592 r)} {col} : w943200 (S.v836415 j) (w248530 A ϖ s col v) := fun p q => by
  rw [w248530, of_apply]
  split_ifs
  exacts [w962425 (S.w774495 j) 1 (by omega) (by rw [v458770, show ∀ z : ℂ, z ^ 4 = z * z * (z * z) from fun z => by ring, w570428]; simp), w012489]
omit [Fintype ι] in
theorem v873229 : w943200 (S.v836415 j) (1 : w892880 ι) := fun p q => by rw [one_apply]; split_ifs; exacts [w802905, w012489]
theorem w913342 {σ : Type} [Fintype σ] (a : Fintype.card σ ≤ S.v836415 1) (b : Fintype.card ι ≤ S.v836415 1) (f : ι → ι → σ) {R : ℕ} (l : S.v836415 4 ≤ R) :
    w117227 R (of fun p q => MvPolynomial.X (f p q) : Matrix ι ι (MvPolynomial σ ℤ)).det := by
  have : w399838.v071449 R (of fun p q => MvPolynomial.X (f p q) : Matrix ι ι (MvPolynomial σ ℤ)).det := by
    rw [det_apply']
    refine w172116 (w530893 (R := S.v836415 3) ?_ fun e _ => w172116 (w234773 (R := S.v836415 2) (a.trans S.up) ?_ (w172116 (w791833 a b
      fun i _ => w913296 (v224196 (S.w774495 1)) _) (S.v512875 1 8)) (v224196 (S.w774495 2))) (S.v512875 2 8)) ((S.v512875 3 4).trans l)
    · rw [card_univ, Fintype.card_perm]
      exact ((Nat.factorial_le b).trans (w414567 _)).trans ((S.v512875 1 1).trans S.up)
    · rw [← map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ)]
      exact w907492 (w511838 (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; exact Int.ofNat_le.2 (v224196 (S.w774495 2))) (v224196 (S.w774495 2)))
  exact ⟨this.1, fun m => by simpa using ((w891315.w085240 R _ (w174985 (Int.castRingHom ℂ) (this.2 m))).2.2.2.2.2.2 _ (Rat.cast_intCast _).symm).2⟩
variable (c : ∀ j, #(univ : Finset ι) ≤ S.v836415 j)
include c
omit [DecidableEq ι] in
theorem w563112 (a : w943200 (S.v836415 j) M) (b : w943200 (S.v836415 j) N) : w943200 (S.v836415 (j + 2)) (M * N) := fun p q => w942729 (c _) fun k _ => v665522 (a p k) (b k q)
theorem w596249 {d : ℝ} {u : ℚ} (a : w123946 (S.v836415 6) (d : ℂ)) (b : w123946 (S.v836415 6) (u : ℂ)) (y : w943200 (S.v836415 6) M) : w943200 (S.v836415 12) (w219224 d u M) := fun p q =>
  v132842 (j := 11) (v873229 p q) (v665522 (j := 10) (v665522 (j := 9) (up (v665522 (o153732 (c := 2) (v224196 (S.w774495 _))) b)) (w128281 (v132842 (j := 8) w802905 (v665522 (j := 7) (up a)
    (w877684 b (v224196 (S.w774495 _))))))) (v132842 (j := 9) (up (y p q)) (v665522 (j := 8) (up b) (w563112 c y y p q))))
end
variable {F G : Sc}
theorem w186730 (hG : w961495 F G) : w788443 G := by
  intro r A ϖ s col E η μ w hη _ R b l
  have w512593 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  have c : #s ≤ G R := (card_le_card_of_injOn (t := Fintype.piFinset fun _ => Icc (-1 : ℤ) 1) (wt A ϖ) (fun m a =>
    Fintype.mem_piFinset.2 fun i => mem_Icc.2 (abs_le.1 (w.w236842 m a i))) fun m _ m' _ e => sub_eq_zero.1 (by_contra fun d => by
      have := w.pos _ d
      rw [mulVec_sub, ← w.w951490, ← w.w951490, sub_right_injective e, sub_self, dotProduct_zero] at this
      exact this.false)).trans (le_trans (by simp) ((v049081 (a := 3) ((v224196 b).trans (Nat.le_add_right _ _))
        (l.trans (Nat.le_add_right _ _))).trans (((w601798 hG.1 b).v512875 0 1).trans (fin hG b 1))))
  refine ⟨c, fun p a i => ?_, fun I I' β t i => ?_⟩
  · obtain ⟨u, v⟩ := w.v777704 (P := fun m => (∀ i, 0 ≤ m i) ∧ ∑ i, m i ≤ #{m' ∈ s | ∑ i, m' i < ∑ i, m i}) (by simp) (fun m a i _ k =>
      ⟨fun j => add_nonneg (k.1 j) (by rw [Pi.single_apply]; split_ifs <;> simp), by
        have e : ∑ j, (m + Pi.single i 1 : w719592 r) j = ∑ j, m j + 1 := by simp [sum_add_distrib]
        rw [e]
        exact k.2.trans_lt (Int.ofNat_lt.2 (card_lt_card ⟨monotone_filter_right _ fun _ _ h => by omega,
          fun h => (mem_filter.1 (h (mem_filter.2 ⟨a, by omega⟩))).2.false⟩))⟩) p a
    rw [abs_of_nonneg (u i)]
    exact (single_le_sum (fun j _ => u j) (mem_univ i)).trans (v.trans (Int.ofNat_le.2 ((card_filter_le _ _).trans c)))
  clear c
  obtain ⟨-, cn⟩ := t.sub i
  obtain ⟨_, ⟨σ, rfl⟩, m0, -⟩ := t.nd i
  let g := (I' i).orderEmbOfFin rfl
  have g1 : ∀ a, g a ∈ I' i := orderEmbOfFin_mem _ _
  have g2 : ∀ j ∈ I' i, ∃ a, g a = j := fun j a => (range_orderEmbOfFin _ rfl).ge a
  have re := fun a => w.w093693 (g1 a)
  refine ⟨_, A.submatrix g g, fun a => w248530 A ϖ s col (Pi.single (g a) 1), fun a => -(η (g a) : ℂ)⁻¹, fun τ a => μ τ (g a),
    fun a => w758487 (S := w601798 hG.1 b) (j := 0), cn.1,
    by rw [transpose_submatrix, w.sym], (PosDef.of_dotProduct_mulVec_pos w.sym w.pos).submatrix g.injective, fun S ⟨a, b⟩ c => ?_,
    ⟨σ, fun z => ?_⟩, fun a => ⟨w.two _, w.w205532 _, w945789 E, ?_, fun τ => by rw [w678752, single_dotProduct, one_mul], fun b =>
      ⟨fun n => ⟨w.neg _ _ (g.injective.ne n), ?_⟩, ?_⟩⟩, ⟨w.v056009, fun a => w.v540313.1.2 _ (g1 a)⟩,
    fun W h => w.v540313.2 ⟨h.1, fun j a => let ⟨b, e⟩ := g2 j a; e ▸ h.2 b⟩⟩
  · classical
    have := (cn.2 {j ∈ I' i | ∃ a ∈ S, g a = j} (filter_subset _ _) ⟨_, mem_filter.2 ⟨g1 a, a, b, rfl⟩⟩ fun j u k v z => by
      obtain ⟨-, a, b, rfl⟩ := mem_filter.1 u
      obtain ⟨d, rfl⟩ := g2 k v
      exact mem_filter.2 ⟨v, d, c a b d z, rfl⟩).ge
    exact Set.eq_univ_of_forall fun a => let ⟨_, _, u, e⟩ := mem_filter.1 (this (g1 a)); g.injective e ▸ u
  · obtain ⟨j, a, b⟩ := m0
    obtain ⟨d, rfl⟩ := g2 j a
    exact b (congrFun z d)
  · rw [w745028, w596053 w512593, smul_smul, prod_eq_single (g a) (fun j _ n => by simp [n]) (by simp)]
    simp [w512593]
  · have := w.neg _ _ (g.injective.ne n)
    have e : Pi.single (g a) 1 ⬝ᵥ A *ᵥ -Pi.single (g b) 1 = -A (g a) (g b) := by simp [mulVec_neg]
    have k := w.w059037 (re a) (re b).v480196 (by omega)
    rw [if_neg (by omega), zero_smul, sub_eq_zero] at k
    simp only [w.w060009, Matrix.mul_smul, Matrix.smul_mul, k]
  · simp only [w.w607346 (re b), w.w679305, w.v426578, Int.cast_smul_eq_zsmul]
    simp

theorem w645499 (hG : w961495 F G) : w573397 G := by
  intro r A ϖ s col E η μ w hη w236842 R I I' β π w595790 _ w980156 hR t
  classical
  have w512593 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  let c : w719592 r → ℝ := fun b => (∏ i, η i ^ b i)⁻¹
  let Y := fun b => w248530 A ϖ s col b - (c b : ℂ) • (w248530 A ϖ s col b)ᵀ
  have c0 : ∀ b ∈ β, 0 < c b := fun b m => inv_pos.2 (by
    have := prod_pos (s := univ) fun i _ => zpow_pos (hη i).2 (b i)
    simp only [mul_zpow, prod_mul_distrib, ← _root_.zpow_mul] at this
    rwa [w441269.v431237, show ∑ i, _ = _ from (dotProduct_comm _ _).trans
      ((t.w645499 b m).2.1 _ ⟨_, rfl⟩), zpow_zero, mul_one] at this)
  have x1 := fun b m => w.w695273 (t.w645499 b m).1
  have w838305 : ∀ b ∈ β, w248530 A ϖ s col b * ((w248530 A ϖ s col b)ᵀ * w248530 A ϖ s col b) = w248530 A ϖ s col b := fun b m => by
    rw [← mul_assoc, (x1 b m).1, v424999, v608009 (d' := fun _ => 1) fun p q e => if_pos (by
      simpa using (w.up (t.w645499 b m).1 p.2).1.1 (e ▸ q.2)), diagonal_one, mul_one]
  have w862646 : ∀ b ∈ β, (w248530 A ϖ s col b)ᵀ * (w248530 A ϖ s col b)ᵀ = 0 := fun b m => by rw [← transpose_mul, (x1 b m).2.2, transpose_zero]
  have y2 : ∀ b ∈ β, Y b * Y b = -(c b : ℂ) • v201174 fun p : s => (b ⬝ᵥ wt A ϖ p) ^ 2 := fun b m => by
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, x1 b m, w862646 b m, smul_zero, zero_sub, sub_zero, neg_smul]
    rw [← neg_add', ← smul_add, v424999, v424999, diagonal_add]
    refine congrArg (fun d => -((c b : ℂ) • diagonal d)) (funext fun p => ?_)
    obtain ⟨-, a, b⟩ := w.up (t.w645499 b m).1 p.2
    simp only [mem_filter, mem_univ, true_and]
    generalize _ ⬝ᵥ wt A ϖ p.1 = x at a b
    interval_cases x <;> simp
  have w501625 : ∀ b ∈ β, Y b * (Y b * Y b) = -(c b : ℂ) • Y b := fun b m => by
    have a := (x1 b m).2.2
    have d := congrArg transpose (w838305 b m)
    simp only [transpose_mul, transpose_transpose, mul_assoc] at d
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, a, w838305 b m, w862646 b m, d, ← mul_assoc (w248530 A ϖ s col b) (w248530 A ϖ s col b),
      ← mul_assoc (w248530 A ϖ s col b)ᵀ (w248530 A ϖ s col b)ᵀ, zero_mul, mul_zero]
    module
  have w281531 : ∀ b ∈ β, ∀ b' ∈ β, b ≠ b' → Y b * Y b' = Y b' * Y b := fun b m b' m' n => by
    have k : ∀ u v, w441269.w816339 A I u → w441269.w816339 A I v → u ⬝ᵥ A *ᵥ v = 0 → Commute (w248530 A ϖ s col u) (w248530 A ϖ s col v) := fun u v a a' e =>
      sub_eq_zero.1 ((w.w059037 a a' (by omega)).trans (by simp [e]))
    have e := (t.w645499 b m).2.2.2 b' m' n
    have a := (t.w645499 b m).1
    have a' := (t.w645499 b' m').1
    simp only [Y, w.w060009]
    exact ((k _ _ a a' e).sub_right (((k _ _ a a'.v480196 (by simp [mulVec_neg, e])).smul_right _).smul_right _)).sub_left
      ((((k _ _ a.v480196 a' (by simp [e])).sub_right (((k _ _ a.v480196 a'.v480196 (by simp [mulVec_neg, e])).smul_right _).smul_right
        _)).smul_left _).smul_left _)
  have w597002 : ∀ {M N : w892880 s}, w853093 E M → w853093 E N → w853093 E (M * N) := fun a b p q => sum_mem fun k _ => mul_mem (a p k) (b k q)
  have w774227 : w853093 E (1 : w892880 s) := fun p q => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  let S := v940888 0 w595790
  have cs : ∀ j, #(univ : Finset s) ≤ S.v836415 j := fun j => (card_univ.trans (Fintype.card_coe s)).trans_le (w980156.trans (S.up j.zero_le))
  have : Nonempty s := ⟨⟨0, w.z.1⟩⟩
  choose! pp qq w837989 using fun b (m : b ∈ β) => w.v481252 (t.w645499 b m).1
  have w570789 : S.v836415 (12 + 2 * #β) ≤ G R := by
    have a : #β ≤ #((univ : Finset s) ×ˢ (univ : Finset s)) := card_le_card_of_injOn (fun b => (pp b, qq b)) (fun _ _ => by simp)
      fun b m b' m' e => by
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        exact add_left_cancel ((w837989 b m).symm.trans (by rw [e1, e2, w837989 b' m']))
    rw [card_product] at a
    have a' := a.trans (v904578 (x := R) (cs 0) (cs 0))
    have w747348 : 65536 ≤ w857491 R := w595790.trans (w962675 R)
    have w583709 := w962675 R
    exact (w289634 4 _ _).trans ((ack_le_ack (by omega) (le_trans (by omega : R + (12 + 2 * #β) ≤ 4 * w857491 R) ((v904578 (a := 4) (by omega) le_rfl).trans
      ((w601798 hG.1 w595790).v512875 0 2)))).trans ((v799560 hG.1 _).trans (((w601798 hG.1 w595790).v639272 1).ge.trans (fin hG w595790 2))))
  have sY : ∀ b ∈ β, ∀ u : ℚ, (∃ k ≤ 80 * (Fintype.card s * Fintype.card s), (u : ℂ) = k) →
      w943200 (S.v836415 12) (w219224 (c b) u (Y b)) ∧ w943200 (S.v836415 12) (w219224 (c b) u (-Y b)) := fun b m u ⟨k, w456038, w475049⟩ => by
    have e : (c b : ℂ) = (∏ i, (η i : ℂ) ^ (pp b).1 i) * (∏ i, (η i : ℂ) ^ (qq b).1 i)⁻¹ := by
      simp only [c, w837989 b m, Pi.add_apply, zpow_add₀ (w512593 _), prod_mul_distrib, mul_inv,
        mul_inv_cancel_left₀ (prod_ne_zero_iff.2 fun i _ => zpow_ne_zero ((pp b).1 i) (w512593 i))]
      push_cast; rfl
    have c1 : w123946 (S.v836415 1) (c b : ℂ) := by rw [e]; exact v665522 (j := 0) (hR (pp b)) (w128281 (hR (qq b)))
    have u1 : w123946 (S.v836415 1) (u : ℂ) := w475049 ▸ o153732 (w456038.trans ((v904578 ((v224196 w595790).trans (w962675 R)) (v904578 (cs 0) (cs 0))).trans (S.v512875 0 2)))
    have w223984 : w943200 (S.v836415 4) (Y b) := fun p q => w582664 (w758487 p q) (v665522 c1 (w758487 q p))
    exact ⟨w596249 cs (up c1) (up u1) fun p q => up (w223984 p q), w596249 cs (up c1) (up u1) fun p q => (congrArg _ (zero_sub _)).mp (w582664 w012489 (w223984 p q))⟩
  clear w837989
  obtain ⟨K, K', w076561, ⟨w450000, w456038⟩, w475049, w303567, w824431, w353047⟩ : ∃ K K' : w892880 s, (w943200 (S.v836415 (12 + 2 * #β)) K ∧ w943200 (S.v836415 (12 + 2 * #β)) K') ∧ (K * K' = 1 ∧ w853093 E K ∧ w853093 E K' ∧ Kᴴ * diagonal (fun p : s =>
      ∏ i, (η i : ℂ) ^ p.1 i) * K = diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) ∧
      (∀ I₁, I ⊆ I₁ → w441269.w536022 (v817012 A ϖ s col I₁) K K' ∧ w441269.w536022 (v817012 A ϖ s col I₁) K' K) ∧
      (∀ T, ((∀ b ∈ β, T * Y b = Y b * T) → T * K = K * T) ∧ ((∀ b ∈ β, T * Y b = -Y b * T) → T * K = K' * T)) ∧
      (∀ Z, K ^ 4 * Z = Z * K ^ 4 → ∀ b ∈ β, Y b * Z = Z * Y b) ∧ ∀ Z : w892880 s, K ^ 4 * Z = Z → K * Z = Z ∧ ∀ b ∈ β, Y b * Z = 0 := by
    have w022064 := fun b m => (t.w645499 b m).1
    clear y2 w570789
    replace x1 := fun b m => (x1 b m).2.2
    clear t
    induction β using Finset.induction with
    | empty => exact ⟨1, 1, ⟨v873229, v873229⟩, ⟨by simp, w774227, w774227, by simp⟩, by simp [w441269.w536022], by simp⟩
    | insert b β n ih =>
      simp only [forall_mem_insert] at c0 x1 w838305 w862646 w501625 w022064 sY ⊢
      obtain ⟨G, G', w648733, ⟨w586492, g1, g2, w731638⟩, w969539, w120277, w393090, w002667⟩ := ih c0.2 w838305.2 w862646.2 w501625.2
        (fun a m a' m' => w281531 a (mem_insert_of_mem m) a' (mem_insert_of_mem m')) sY.2 w022064.2 x1.2
      have cg : Commute (Y b) G := (w120277 _).1 fun a m => w281531 b (mem_insert_self _ _) a (mem_insert_of_mem m) fun e => n (e ▸ m)
      obtain ⟨u, u0, u1, w780697⟩ := w756071 c0.1 w501625.1 w586492 cg
      have i := w558138 c0.1 w501625.1 u
      have w879939 : (c b : ℂ) ∈ E := by simp only [c]; push_cast; exact inv_mem (prod_mem fun i _ => zpow_mem (hη i).1 _)
      have w087680 : (u : ℂ) ∈ E := SubfieldClass.ratCast_mem E u
      have w012955 : ∀ Y : w892880 s, w853093 E Y → w853093 E (w219224 (c b) u Y) := fun Y a p q => add_mem (w774227 p q) (mul_mem (div_mem
        (mul_mem (ofNat_mem E 2) w087680) (add_mem (one_mem _) (mul_mem w879939 (pow_mem w087680 2)))) (add_mem (a p q) (mul_mem w087680 (w597002 a a p q))))
      have w393202 : w853093 E (Y b) := fun p q => sub_mem (w945789 E p q) (mul_mem w879939 (w945789 E q p))
      have c1 : Commute G (w219224 (c b) u (Y b)) := w942827 u cg.symm
      have c2 : G' * w219224 (c b) u (-Y b) = w219224 (c b) u (-Y b) * G' := w942827 u (by
        rw [← mul_one (G' * _), ← w586492, ← mul_assoc, mul_assoc G', cg.neg_left.eq, ← mul_assoc, mul_eq_one_comm.1 w586492, one_mul])
      refine ⟨G * w219224 (c b) u (Y b), w219224 (c b) u (-Y b) * G', by
        rw [card_insert_of_notMem n]
        exact ⟨w563112 cs w648733.1 fun p q => up ((sY.1 u u0).1 p q) le_self_add, w563112 cs (fun p q => up ((sY.1 u u0).2 p q) le_self_add) w648733.2⟩,
        ⟨by rw [mul_assoc, ← mul_assoc _ _ G', i, one_mul, w586492], w597002 g1 (w012955 _ w393202),
        w597002 (w012955 _ fun p q => neg_mem (w393202 p q)) g2, ?_⟩, fun I₁ l => ?_, fun T => ⟨fun a => ?_, fun a => ?_⟩, fun Z e => ?_, fun Z e => ?_⟩
      · have a := w596053 (A := A) (ϖ := ϖ) (s := s) (col := col) (v := b) w512593
        have a' := congrArg transpose a
        rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose] at a'
        have z : ∏ i, (η i : ℂ) ^ b i ≠ 0 := prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (w512593 i)
        rw [conjTranspose_mul, mul_assoc _ Gᴴ, mul_assoc, ← mul_assoc _ G, w731638, ← mul_assoc,
          show (w219224 (c b) u (Y b))ᴴ = w219224 (c b) u (Y b)ᴴ by simp [w219224], ← w942827 (Y := -Y b) u (by
            simp [Y, c, mul_sub, sub_mul, a, a', smul_smul, z, w745028, show (w248530 A ϖ s col b)ᵀᴴ = w248530 A ϖ s col b by rw [← w745028, conjTranspose_conjTranspose]]), mul_assoc,
          mul_eq_one_comm.1 i, mul_one]
      · have a := w344839 c0.1 (w.v056009 _ (w598701 (w022064.1.mono l))) (w.v056009 _ (w.w764670 (w022064.1.mono l))) x1.1 w862646.1 w838305.1 u
        exact ⟨(w969539 I₁ l).1.mul a.1, a.2.mul (w969539 I₁ l).2⟩
      · rw [← mul_assoc, (w120277 T).1 a.2, mul_assoc, w942827 u a.1, mul_assoc]
      · rw [← mul_assoc, (w120277 T).2 a.2, mul_assoc, w942827 u a.1, ← mul_assoc, c2]
      · refine ⟨u1 Z e, w393090 Z (((IsUnit.of_mul_eq_one _ i).pow 4).mul_right_cancel ?_)⟩
        rwa [mul_assoc, mul_assoc, (Commute.pow_right (w942827 u (u1 Z e).symm) 4).eq, ← mul_assoc, ← c1.mul_pow]
      · have a : w219224 (c b) u (Y b) * Z = Z := by simp [w219224, add_mul, mul_assoc, w780697 Z e]
        have := w002667 Z (by simpa only [c1.mul_pow, pow_succ (w219224 (c b) u (Y b)), pow_zero, one_mul, mul_assoc, a] using e)
        exact ⟨by rw [mul_assoc, a, this.1], w780697 Z e, this.2⟩
  have w805103 := mul_eq_one_comm.1 w450000
  have w420966 : ∀ i π, w514042 (w938593 s (I' i) π) * K = K' * w514042 (w938593 s (I' i) π) ∧ w514042 (w938593 s (I' i) π) * K' = K * w514042 (w938593 s (I' i) π) := fun i π => by
    refine (fun a => ⟨a, ?_⟩) ((w303567 _).2 fun b m => ?_)
    swap
    · rw [← one_mul (_ * K'), ← w450000, mul_assoc, ← mul_assoc K', ← a, mul_assoc _ K, w450000, mul_one]
    · have a := (t.w645499 b m).2.2.1 i
      have a' : Odd (w875373 (I' i) (-b)) := by simpa [w875373] using a
      simp only [Y, w.w060009, mul_sub, mul_smul_comm, w598464, a.neg_one_zpow, a'.neg_one_zpow, neg_mul, sub_mul, smul_mul_assoc]
      module
  have tt : ∀ U V : Finset s, w514042 U * w514042 V = w514042 V * w514042 U := fun _ _ => w396367 _ _
  have sq : ∀ b ∈ β, (-c b : ℂ) ≠ 0 := fun b m => neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (c0 b m).ne')
  refine ⟨K, K', fun p q => w758391 (w076561.1 p q) w570789, fun p q => w758391 (w076561.2 p q) w570789, fun I₁ l => ⟨⟨w450000, w456038⟩, fun σ => ((w303567 _).1 fun b m => ?_).symm, fun X m => ⟨(w475049 I₁ l).1 X m, (w475049 I₁ l).2 X m⟩⟩,
    fun C h => (w303567 C).1 fun b m => h _ (sub_mem (w598701 (t.w645499 b m).1) (Submodule.smul_mem _ _ (w.w764670 (t.w645499 b m).1))),
    fun σ Z m pp a0 a1 => Matrix.ext fun p q => by_contra fun n => ?_, fun _ tb => ⟨?_, fun V hV => ?_⟩⟩
  · have k : ∀ b : w719592 r, b ⬝ᵥ μ σ = 0 → Commute (w248530 A ϖ s col b) (v201174 fun p : s => p.1 ⬝ᵥ μ σ) := fun b e =>
      sub_eq_zero.1 ((w678752 _).trans (by rw [e, zero_smul]))
    have e := (t.w645499 b m).2.1 _ ⟨σ, rfl⟩
    simp only [Y, w.w060009]
    exact ((k b e).sub_left (((k _ (by simp [e])).smul_left _).smul_left _)).symm
  · have e := w824431 Z (v715385 w450000 (w420966 0 _) (w420966 1 _) (tt _ _) (w352645 _) (w352645 _) a0 a1)
    rw [mul_assoc K', (w303567 Z).1 fun b m => (e b m).symm, ← mul_assoc K', w805103, one_mul] at a1
    obtain ⟨r1, -, w080042⟩ := w921015 m pp n
    obtain ⟨i, v⟩ := t.tr _ _ ⟨σ, rfl⟩ w080042 r1 fun b k => by
      have c1 : Z * (Y b * Y b) = Y b * Y b * Z := (Commute.mul_left (e b k) (e b k)).symm
      rw [y2 b k, mul_smul_comm, smul_mul_assoc] at c1
      have c2 := sq_eq_sq_iff_eq_or_eq_neg.1 (w983612 (smul_right_injective _ (sq b k) c1) n)
      have z := (t.w645499 b k).2.1 _ ⟨σ, rfl⟩
      have w915672 := w.pos (q.1 - p.1 + b) fun e => r1 (by rw [eq_neg_of_add_eq_zero_left e, neg_dotProduct, z, neg_zero])
      have w905775 := w.pos (q.1 - p.1 + -b) fun e => r1 (by rw [add_neg_eq_zero.1 e, z])
      rw [w.v728589, w080042.1, (t.w645499 b k).1.1] at w915672
      rw [w.v728589, w080042.1, (t.w645499 b k).1.v480196.1, mulVec_neg, dotProduct_neg] at w905775
      rw [w.w685942, ← w.v489123] at w915672 w905775 ⊢
      omega
    have := congrFun₂ (Fin.forall_fin_two (p := fun i => w514042 (w938593 s (I' i) (π i)) * Z = -(Z * w514042 (w938593 s (I' i) (π i)))).2 ⟨a0, a1⟩ i) p q
    simp only [w514042, diagonal_mul, Matrix.neg_apply, mul_diagonal, w744000] at this
    rw [← sub_add_cancel q.1 p.1, w225935] at this
    simp only [add_assoc, Int.even_add (m := w875373 (I' i) (q.1 - p.1)), v, true_iff] at this
    refine n (?_ : Z p q = 0)
    split_ifs at this
    exacts [by linear_combination -this / 2, by linear_combination this / 2]
  · simpa only [w355232] using tb.cd
  obtain ⟨π', e⟩ : ∃ π' : Fin 2 → ℤ, ∀ i, V i = w938593 s (I' i) (π' i) := (Classical.skolem (p := fun i t => V i = w938593 s (I' i) t)).1
    fun i => (hV i).elim (⟨_, ·⟩) fun e =>
    ⟨π i + 1, e.1.trans (Finset.ext fun p => by simp only [mem_compl, w744000]; grind)⟩
  obtain ⟨p₀, h₀⟩ : ∃ p₀ : s, ∀ p ∈ V 0, p ∉ V 1 → (∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0) → p = p₀ := by
    by_cases x : ∃ p ∈ V 0, p ∉ V 1 ∧ ∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0
    swap
    · exact ⟨⟨0, w.z.1⟩, fun p a b c => absurd ⟨p, a, b, c⟩ x⟩
    obtain ⟨q, a', b', c'⟩ := x
    refine ⟨q, fun p a b c => tb.cr.elim (fun ⟨w085608, f1, f2⟩ => absurd ?_ b) fun f => Subtype.ext (f _ p.2 _ q.2
      (fun b m => ⟨c b m, c' b m⟩) (Fin.forall_fin_two.2 (by simp only [e, w744000] at a b a' b'; grind)))⟩
    have k : ∀ W : Finset s, ¬ (W = (w938593 s (I' 0) (π 0))ᶜ ∧ #W = #(w938593 s (I' 0) (π 0))) := fun W ⟨u, v⟩ => f2 (by
      rw [← w355232, two_mul, ← Fintype.card_coe s, ← card_add_card_compl (w938593 s (I' 0) (π 0)), ← u, v])
    have v1 := hV 1
    simp only [← w085608, ← f1] at v1
    exact (((hV 0).resolve_right (k _)).trans (v1.resolve_right (k _)).symm).le a
  refine le_of_eq_of_le ?_ (v857391 _ _ (LinearMap.proj p₀) fun x a b => funext fun p => by_contra fun n => ?_)
  · rw [v424999, rank_diagonal, Fintype.card_subtype]
    simpa [-univ_eq_attach] using ((hV 0).elim (congrArg card) And.right).symm
  have w085608 : ∀ p ∉ V 0, (v424999 (V 0) *ᵥ x) p = 0 := fun p h => by simp [v424999, mulVec_diagonal, h]
  generalize v424999 (V 0) *ᵥ x = x at a b n w085608
  have f1 : ∀ p ∈ V 1, ∀ q, (K' * of fun p (_ : s) => x p) p q = 0 := fun p h q => show (K' *ᵥ x) p = 0 by
    simpa [← mulVec_mulVec, v424999, mulVec_diagonal, h] using congrFun a p
  obtain ⟨w586492, g1⟩ := w353047 (of fun p _ => x p) (w987737 w450000 (w420966 0 (π' 0)) (w420966 1 (π' 1)) (tt _ _) (Matrix.ext fun p q => by
    by_cases h : p ∈ V 0 <;> simp [← e, w514042, h, w085608]) (Matrix.ext fun p q => by by_cases h : p ∈ V 1 <;> simp [← e, w514042, h, f1]))
  rw [← w586492, ← mul_assoc, w805103, one_mul] at f1
  refine n (h₀ p (by_contra fun h => n (w085608 p h)) (fun h => n (f1 p h p)) (fun b m => ?_) ▸ b)
  have := congrFun₂ ((mul_assoc (Y b) _ _).trans ((congrArg _ (g1 b m)).trans (mul_zero _))) p p
  rw [y2 b m, smul_mul_assoc, v201174, Matrix.smul_apply, diagonal_mul] at this
  exact_mod_cast pow_eq_zero_iff two_ne_zero |>.1 (Int.cast_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (sq b m))).resolve_right n))

theorem v034202 (hG : w961495 F G) : w600981 G := by
  intro r A ϖ s col E η μ w hη _ R I' π n g w595790 w980156 nR ⟨⟨c, _, w015617⟩, ⟨m₀, h₀, e₀, s₀⟩, sep, iso⟩ cn
  have w512593 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  have c₀ : v157470 A ϖ g m₀ = {0} := Finset.ext fun k => by
    have a := fun i => (s₀ i).symm.trans (w236289 w c h₀ i)
    have b := a ⟨0, by omega⟩
    induction k using Fin.induction with
    | zero => simp at b; grind
    | succ i ih => have := a i; simp at this ih ⊢; grind
  have o : ∀ m a b, w875373 I' (m + (w614456 g b - w614456 g a)) = w875373 I' m := fun m a b => w225935.trans (add_eq_left.2 (sum_eq_zero
    fun j u => w770147 j fun v => mem_compl.1 u (forall_mem_image (p := (· ∈ I')).2 (fun i _ => w015617 i) j v)))
  have o' : ∀ m k, w875373 I' (m + w614456 g k) = w875373 I' m := fun m k => by simpa [w947562] using o m 0 k
  let U' : Finset s := {p | Even (w875373 I' p.1 + π) ∧ #(v157470 A ϖ g p) = 1}
  have mU : ∀ p, p ∈ U' ↔ Even (w875373 I' p.1 + π) ∧ #(v157470 A ϖ g p) = 1 := by simp [U']
  have w685942 : ∀ p ∈ U', ∃ k, ∃ m ∈ s, (Even (w875373 I' m + π) ∧ v157470 A ϖ g m = {0}) ∧ v157470 A ϖ g p = {k} ∧ p.1 = m + w614456 g k := fun p u => by
    obtain ⟨k, e⟩ := card_eq_one.1 ((mU p).1 u).2
    exact ⟨k, _, (w323197 w c p.2 e 0).1, ⟨(o _ _ _).symm ▸ ((mU p).1 u).1, (w323197 w c p.2 e 0).2⟩, e, by simp [w947562]⟩
  have pB : ∀ m ∈ s, Even (w875373 I' m + π) → v157470 A ϖ g m = {0} → v424999 U' * w139207 s g m = w139207 s g m := fun m a b e => Matrix.ext fun p k => by
    rw [v424999, diagonal_mul, w139207, of_apply]
    by_cases q : p.1 = m + w614456 g k
    · rw [if_pos ((mU p).2 (by rw [q, o', (v381367 w c a e k).2]; exact ⟨b, rfl⟩)), one_mul]
    · rw [if_neg q, mul_zero]
  have w364621 : ∀ C, w145145 (v817012 A ϖ s col (univ.image g)) C → ∀ p q, C p q ≠ 0 → v157470 A ϖ g p = v157470 A ϖ g q := fun C k p q z =>
    w849160 fun i => (w.w743703 (k _ (w838024 (w.w093693 (mem_image_of_mem g (mem_univ i))).2)) z).1
  have w441057 : w145145 (v817012 A ϖ s col (univ.image g)) (v424999 U') := w071588 w fun a b ne => (w835834 fun p q e => by
    have := (w898987 w c p.2 ne).1 (e ▸ q.2)
    simp only [mU, e, o, w566976 w c p.2 ne (e ▸ q.2), card_insert_of_notMem (mt mem_of_mem_erase this.2), card_erase_add_one this.1]).symm
  let u : Fin (n + 1) → s := fun k => ⟨_, (v381367 w c h₀ c₀ k).1⟩
  have w283160 : ∀ x : w892880 s, x.submatrix u u = (w139207 s g m₀)ᵀ * x * w139207 s g m₀ := fun x => Matrix.ext fun a b =>
    ((w734432 w c h₀ c₀ _ a b).trans ((congrFun₂ (transpose_mul xᵀ _) a _).symm.trans (w734432 w c h₀ c₀ _ _ a))).symm
  refine ⟨U', (and_iff_right_of_imp fun k₀ => ⟨⟨fun p a => w744000.2 ((mU p).1 a).1, w441057, fun C k => w337623 fun p q z => ?_, fun X m z => ?_⟩, fun σ C k =>
    w337623 fun p q z => ?_, k₀.imp fun _ => And.right⟩).2 ⟨w441269.v071449 A ϖ s g (of fun a b => .X (u a, u b)), fun p q => ?_, ?_⟩⟩
  · have a := fun j m => (w.w743703 (k _ (w838024 (w.w093693 (i := j) m).2)) z).1
    have := sep _ p.2 _ q.2 a
    simp only [mU, w849160 fun i => a _ (w015617 i)]
    grind
  · refine (((w.w942729 cn).min (_ ⊓ LinearMap.ker (LinearMap.mulRight ℂ (v424999 U'))) inf_le_left fun Y a Z b => ⟨w.v056009 Y a Z b.1, ?_⟩).resolve_right
      fun e => ?_).le ⟨m, z⟩
    · show (Y * Z - Z * Y) * v424999 U' = 0
      rw [sub_mul, mul_assoc, mul_assoc, ← w441057 Y a, ← mul_assoc Z, show Z * v424999 U' = 0 from b.2, mul_zero, zero_mul, sub_zero]
    · have := congrFun₂ (e.ge (w838024 (w.w093693 (mem_image_of_mem g (mem_univ ⟨0, by omega⟩))).2)).2 ⟨m₀, h₀⟩ ⟨m₀, h₀⟩
      simp [w805358, v424999, mU, e₀, c₀, s₀ _] at this
  · simp only [v424999, mul_diagonal, diagonal_mul, mul_ne_zero_iff, ite_ne_right_iff] at z
    obtain ⟨⟨w456038, m, a1, a2, a3, w560602⟩, l, m', w747348, w583709, w462446, w810668⟩ := And.intro (w685942 p z.1.1.1) (w685942 q z.2.1)
    have st : ∀ m ∈ s, v157470 A ϖ g m = {0} → Std A ϖ g 0 m := fun m a e i => by simp [w236289 w c a, e]
    simp only [w560602, w810668, add_dotProduct, singleton_injective (a3.symm.trans ((w364621 C k p q z.1.2).trans w462446)),
      iso _ ⟨σ, rfl⟩ m a1 m' w747348 a2.1 w583709.1 (st m a1 a2.2) (st m' w747348 w583709.2)]
  · rw [w441269.v071449, of_apply, w544947]
    split_ifs
    · exact w913342 (S := w601798 hG.1 w595790) (((Fintype.card_prod _ _).trans (by rw [Fintype.card_coe])).trans_le ((v904578 w980156 w980156).trans
        ((w601798 hG.1 w595790).v512875 0 1))) (((Fintype.card_fin _).trans_le (card_le_univ _)).trans ((Fintype.card_fin _).trans_le
        (le_trans (show n + 1 ≤ w857491 R by nlinarith [v032406 R]) ((w601798 hG.1 w595790).v512875 0 1)))) (fun a b => (u (orderEmbOfFin _ rfl a), u (orderEmbOfFin _ ‹_› b)))
        (fin hG w595790 4)
    all_goals exact ⟨by simp, by simp⟩
  intro G
  have w659517 : ∀ x, G x = w441269.v071449 A ϖ s g (x.submatrix u u) := fun x => Matrix.ext fun p q => by
    simp only [G, w441269.v071449, map_apply, of_apply]
    split_ifs
    · refine (w660983 (MvPolynomial.aeval (R := ℤ) fun i : s × s => x i.1 i.2).toRingHom _ _ _).trans ?_
      congr 1
      ext a b
      simp
    · exact map_zero _
  simp only [w659517]
  refine ⟨by rw [w283160, Matrix.mul_one, w469781 w c h₀ c₀, w990885 w c], fun x x1 w838305 w862646 w023185 => ?_⟩
  have w625762 : ∀ m ∈ s, Even (w875373 I' m + π) → v157470 A ϖ g m = {0} → x * w139207 s g m = w139207 s g m * x.submatrix u u := fun m a b e => by
    have t := congrArg transpose (pB _ h₀ e₀ c₀)
    rw [transpose_mul, v424999, diagonal_transpose] at t
    have := congrArg (· * w139207 s g m₀) (w838305 (w139207 s g m * (w139207 s g m₀)ᵀ) (w071588 w fun a' b' ne => by
      rw [← Matrix.mul_assoc, w375998 w c a e ne, Matrix.mul_assoc, ← w170330, ← transpose_mul, w375998 w c h₀ c₀ ne.symm, transpose_mul,
        transpose_single, Matrix.mul_assoc]))
    rw [← Matrix.mul_assoc (v424999 U'), pB m a b e, Matrix.mul_assoc (w139207 s g m), v424999, t] at this
    simpa only [w283160, Matrix.mul_assoc, w469781 w c h₀ c₀, Matrix.mul_one] using this.symm
  have d1 : (x.submatrix u u).det = 1 := by
    refine w023185 _ (Set.mem_of_eq_of_mem (det_eq_prod_roots_charpoly _) (multiset_prod_mem (S := Submonoid.closure _) _
      fun t a => Submonoid.subset_closure ?_)) ?_
    · obtain ⟨v, v0, v1⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ t).symm.trans (Polynomial.isRoot_of_mem_roots a))
      refine fun k => v0 ?_
      rw [← one_mulVec v, ← w469781 w c h₀ c₀, ← mulVec_mulVec, mulVec_injective_iff_isUnit.2 k (a₁ := w139207 s g m₀ *ᵥ v) (a₂ := 0) (by
        rw [mulVec_mulVec, Matrix.sub_mul, w625762 _ h₀ e₀ c₀, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
          smul_eq_mul_diagonal, ← Matrix.mul_sub, ← mulVec_mulVec, mulVec_zero]
        exact (congrArg _ v1).trans (mulVec_zero _)), mulVec_zero]
    let M := {p : s // Even (w875373 I' p.1 + π) ∧ v157470 A ϖ g p = {0}}
    let e : Fin (n + 1) × M → {p : s // Even (w875373 I' p.1 + π) ∧ #(v157470 A ϖ g p) = 1} := fun z => ⟨⟨_, (v381367 w c z.2.1.2 z.2.2.2 z.1).1⟩,
      (o' _ _).symm ▸ z.2.2.1, congrArg card (v381367 w c z.2.1.2 z.2.2.2 z.1).2⟩
    have w070244 : ∀ (a b : M) k l, a.1.1 + w614456 g k = b.1.1 + w614456 g l ↔ l = k ∧ a = b := fun a b k l => ⟨fun z => by
      obtain rfl := singleton_injective ((v381367 w c a.1.2 a.2.2 k).2.symm.trans ((congrArg _ z).trans (v381367 w c b.1.2 b.2.2 l).2))
      exact ⟨rfl, Subtype.ext (Subtype.ext (add_right_cancel z))⟩, fun z => by rw [z.1, z.2]⟩
    have w330657 : ∀ p q : s, ¬ (Even (w875373 I' q.1 + π) ∧ #(v157470 A ϖ g q) = 1) → x p q = (1 : w892880 s) p q := fun p q z => by
      have := congrFun₂ (x1.trans (one_mul _).symm) p q
      rwa [v424999, ← diagonal_one, diagonal_sub, mul_diagonal, mul_diagonal, if_neg (mt (mU q).1 z), sub_zero, mul_one, mul_one] at this
    rw [twoBlockTriangular_det' x _ fun p a q b => (w330657 p q b).trans (one_apply_ne fun z => b (z ▸ a)),
      show x.toSquareBlockProp (fun p : s => ¬ (Even (w875373 I' p.1 + π) ∧ #(v157470 A ϖ g p) = 1)) = 1 from Matrix.ext fun p q =>
        (w330657 _ _ q.2).trans (if_congr Subtype.ext_iff.symm rfl rfl), det_one,
      mul_one, ← det_submatrix_equiv_self (Equiv.ofBijective e ⟨fun a b z => have := (w070244 _ _ _ _).1 (congrArg (·.1.1) z)
        Prod.ext this.1.symm this.2, fun p => let ⟨k, m, a1, a2, _, w560602⟩ := w685942 _ ((mU _).2 p.2)
          ⟨(k, ⟨⟨m, a1⟩, a2⟩), Subtype.ext (Subtype.ext w560602.symm)⟩⟩)] at w862646
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨#(univ : Finset M), card_pos.2 ⟨⟨⟨m₀, h₀⟩, e₀, c₀⟩, mem_univ _⟩, ?_⟩
    rw [← prod_const, ← det_blockDiagonal fun _ : M => x.submatrix u u]
    refine (congrArg det (Matrix.ext fun a b => Eq.trans ?_ ((congrFun₂ (w625762 _ b.2.1.2 b.2.2.1 b.2.2.2) (e a).1 b.1).symm.trans
      (w734432 w c b.2.1.2 b.2.2.2 x _ b.1)))).trans w862646
    simp [mul_apply, w139207, e, w070244, ite_and, blockDiagonal_apply]
  obtain ⟨p1, p2, w042049, w182631⟩ := w478181 w c w512593 m₀ _ d1
  refine ⟨Matrix.ext fun p q => ?_, p2, w042049, fun y e => w182631 _ ?_⟩
  · rw [v424999, mul_diagonal, mul_diagonal]
    split_ifs with a
    · obtain ⟨k, m, a1, a2, -, w560602⟩ := w685942 q a
      rw [show q = ⟨_, (v381367 w c a1 a2.2 k).1⟩ from Subtype.ext w560602, ← w734432 w c a1 a2.2 x, ← w734432 w c a1 a2.2 (w441269.v071449 A ϖ s g _),
        p1 m a1 a2.2, w625762 m a1 a2.1 a2.2]
    · simp
  have hB : (w139207 s g m₀ * diagonal fun k => ∏ i, (η i : ℂ) ^ (m₀ + w614456 g k) i) = (diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) *
      w139207 s g m₀ := Matrix.ext fun p k => by
    simp only [mul_diagonal, diagonal_mul, w139207, of_apply]
    split_ifs with a <;> simp [*]
  rw [transpose_submatrix, w283160 yᵀ, Matrix.mul_assoc _ (w139207 s g m₀), hB, Matrix.mul_assoc, Matrix.mul_assoc _ (w139207 s g m₀),
    ← w625762 _ h₀ e₀ c₀, Matrix.mul_assoc, ← Matrix.mul_assoc yᵀ, ← Matrix.mul_assoc (yᵀ * _), e, ← hB, ← Matrix.mul_assoc,
    w469781 w c h₀ c₀, Matrix.one_mul]
end w399838.w424436.w284653
