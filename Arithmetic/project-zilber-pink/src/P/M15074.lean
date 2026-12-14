import P.M79621
import P.M26471
import P.M79974
import P.M06449

set_option autoImplicit false
noncomputable section
namespace w399838.w476069
open Matrix w581521 w581521.L w581521.w476069 w581521.LT.A w581521.w556393.w786757 w581521.w380013 w060607
open w692049 (w555103)
variable {n N l l₀ R b p : ℕ} {H : w555103 N l} {H₀ : w555103 n l₀}

def w985113 (R : ℕ) {D : w063846} {C : D.v410370} (g : w837581 D C) : Prop := w524132 R ∧ Sc R g.s.L ∧ Sc R g.H₀.L ∧ ∀ i j, w123946 R (g.P₀ i j)
def w761373 (F : ℕ → ℕ) (X : Prop) {P : ∀ {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime], w579524 D C p → ℕ → Prop} (_ : X = w632955 P) : Prop :=
  ∀ (D : w063846) (C : D.v410370) (g : w837581 D C), Top.w976102 D → ∀ R, w985113 R g → ∃ c ≤ F R, 0 < c ∧
    ∀ (p : ℕ) [Fact p.Prime] (e : w579524 D C p), e.tow837581 = g → c < p → P e c
theorem w985113.v115716 {D : w063846} {C : D.v410370} {g : w837581 D C} (h : w985113 R g) : Sc R g.H.L := g.hH.2.1 ▸ h.2.1
def w353565 (R k : ℕ) : ℕ := w857491^[k] R
theorem w337659 (k) : w857491 (w353565 R k) = w353565 R (k + 1) := (Function.iterate_succ_apply' _ _ _).symm
theorem w356371 (j k) : w857491^[j] (w353565 R k) = w353565 R (j + k) := (Function.iterate_add_apply _ _ _ _).symm
theorem w181628 (k) : w857491 R ≤ w353565 R (k + 1) := w761155 (k := 1) le_add_self R
theorem w045266 (h : 99 ≤ R) {k} (a : k ≤ 99 := by omega) : w534253 R k ≤ w353565 R 2 :=
  v049081 (x := w857491 R) ((w962675 R).trans le_self_add) ((v049081 le_self_add (by omega)).trans le_self_add)
theorem w019502 (h : 99 ≤ R) (k) : 99 * w353565 R k ≤ w353565 R (k + 1) := (v904578 (h.trans (w180749 k R)) le_rfl).trans (w337659 k).le
theorem w675162 {f : Fin n × Fin n → ℕ} (c : n ≤ R) {k} (a : ∀ s, f s ≤ w353565 R (k + 1)) : ∑ s, f s ≤ w353565 R (k + 2) :=
  (Finset.sum_le_card_nsmul _ _ _ fun s _ => a s).trans ((v904578 (by simpa using (v904578 c c).trans (w181628 k)) le_rfl).trans (w337659 _).le)
theorem w906098 (h : w524132 R) : 99 ≤ R ∧ R ≤ w353565 R 30 ∧ w534253 R 3 ≤ w353565 R 30 ∧ w534253 R 5 ≤ w353565 R 30 ∧ w534253 R 6 ≤ w353565 R 30 ∧ 99 * w353565 R 30 ≤ w353565 R 31 ∧
    99 * w353565 R 31 ≤ w353565 R 32 ∧ 99 * w353565 R 32 ≤ w353565 R 33 :=
  have a := w794091 h
  have b : w353565 R 2 ≤ w353565 R 30 := w761155 (by omega) R
  ⟨a, w180749 _ _, (w045266 a).trans b, (w045266 a).trans b, (w045266 a).trans b, w019502 a _, w019502 a _, w019502 a _⟩

open Polynomial in
theorem w031476 {a : ℂ} (h : w123946 R a) (r : 2 ≤ R) {W : Type} [CommRing W] {V : ValuationSubring ℂ} {ι : W →+* V} (k : w556393.w570399.v583964 p ι)
    (c : w353565 R 13 < p) : ∃ w, (ι w : ℂ) = a := by
  have i := (K.w891315.w085240 R a h).2.2.2.2.1
  have r' : ∀ j, 2 ≤ w353565 R j := fun j => r.trans (w180749 j R)
  have h1 : w123946 (w353565 R 5) (R.factorial * a) := w356371 4 1 ▸ w722621 (by
    simpa using w511838 (K := ℂ) (c := R.factorial) (R := w353565 R 1) (by simpa using (w414567 R).trans (w181628 0)) (one_le_two.trans (r' 1))) (w758391 h (w962675 R)) (r' 1)
  obtain ⟨u, hu⟩ := (k.int (m := R.factorial) fun z => (((w180749 13 R).trans_lt c).trans_le
    (k.hp.dvd_factorial.1 (Int.natCast_dvd_natCast.1 z))).false).exists_left_inv
  suffices ∃ w, (ι w : ℂ) = R.factorial * a from let ⟨w, e⟩ := this; ⟨u * w, by
    have := congrArg (V.subtype.comp ι) hu
    rw [map_mul, map_intCast, map_one, Int.cast_natCast] at this
    exact (map_mul (V.subtype.comp ι) u w).trans ((congrArg _ e).trans (by rw [← mul_assoc, this, one_mul]))⟩
  generalize R.factorial * a = s at *
  have m := (minpoly.monic i).map (algebraMap ℤ ℂ)
  have w277002 : aeval s (minpoly ℤ s).derivative ≠ 0 := by
    have := (minpoly.irreducible (i.tower_top (A := ℚ))).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ s)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i, derivative_map, aeval_map_algebraMap] at this
  have bi : (aeval s (minpoly ℤ s).derivative)⁻¹ ∈ V := by
    classical
    rw [← eval_map_algebraMap, ← derivative_map, (IsAlgClosed.splits _).eval_root_derivative m ((mem_roots m.ne_zero).2
      ((eval_map_algebraMap _ _).trans (minpoly.aeval ℤ s))), ← Multiset.prod_map_inv]
    refine multiset_prod_mem _ fun x u => ?_
    obtain ⟨t, v, rfl⟩ := Multiset.mem_map.1 u
    have h2 : w123946 (w353565 R 5) t := h1.imp fun P q => ⟨q.1, q.2.1, q.2.2.1, aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.isIntegrallyClosed_dvd i q.2.2.2)
      ((eval_map_algebraMap _ _).symm.trans ((mem_roots m.ne_zero).1 (Multiset.mem_of_mem_erase v)))⟩
    have h3 := w467931 (w758391 h1 (w180749 4 _)) (w722621 (w511838 (c := -1) (by simpa using one_le_two.trans (r' 5)) (one_le_two.trans (r' 5))) h2 (r' 5))
      ((r' 5).trans (w180749 4 _))
    rw [w356371, w356371, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h3
    exact (K.w891315.w085240 _ _ (K.w891315.w128281 h3)).2.2.2.2.2.1 p k.hp c V (by
      simpa using (V.valuation_lt_one_iff _).1 ((k.mem p).1 dvd_rfl))
  exact k.v485831 ((minpoly.monic i).map (Int.castRingHom W)) (by
    rw [eval₂_map, RingHom.ext_int (_root_.RingHom.comp _ _) (algebraMap ℤ ℂ)]; exact minpoly.aeval ℤ _) fun y z =>
      .of_mul_eq_one ⟨_, bi⟩ (Subtype.ext ((map_mul V.subtype _ _).trans (by
        rw [hom_eval₂, derivative_map, eval₂_map, RingHom.ext_int (_root_.RingHom.comp _ _) (algebraMap ℤ ℂ)]
        exact (congrArg (aeval · (minpoly ℤ s).derivative * _) z).trans (mul_inv_cancel₀ w277002))))
theorem w365017 {P : w427199 n ℂ} (c : n ≤ R) (r : 2 ≤ R) (a : ∀ i j, w123946 R (P i j)) : w123946 (w353565 R 12) P.det := by
  have r' := r.trans (w180749 4 R)
  rw [det_apply', ← w356371 4 8]
  refine w430289 (by simpa [Fintype.card_perm] using ((Nat.factorial_le c).trans (w414567 R)).trans (w181628 7))
    fun σ _ => w356371 4 4 ▸ w722621 (w511838 ?_ (one_le_two.trans r')) (w924825 (by simpa using c) fun i _ => a _ _) r'
  rw [Int.abs_eq_natAbs, Int.units_natAbs]
  exact_mod_cast one_le_two.trans r'
theorem w203297 (w : w460388) {P : w427199 n ℂ} (c : n ≤ R) (r : 2 ≤ R) (a : ∀ i j, w123946 R (P i j)) :
    (∃ c : Fin n × Fin n → ℕ, ∑ s, c s ≤ w353565 R 30 ∧ ∀ s p (e : Loc p), c s < p → ∃ w, (e.ι w : ℂ) = P s.1 s.2) ∧
      ∃ c ≤ w353565 R 30, ∀ p (e : Loc p), c < p → ∃ w, (e.ι w : ℂ) = P.det⁻¹ :=
  ⟨⟨fun _ => w353565 R 13, w675162 c fun _ => w761155 (by omega) R, fun _ _ e => w031476 (a _ _) r (w556393.w570399.v565840 w e)⟩, _,
    (w356371 13 12).le.trans (w761155 (by omega) R), fun _ e => w031476 (K.w891315.w128281 (w365017 c r a)) (r.trans (w180749 _ _)) (w556393.w570399.v565840 w e)⟩

def w962158 (b : ℕ) {σ τ : Type} (M : Matrix σ τ ℂ) : Prop := ∃ D : ℤ, D ≠ 0 ∧ D.natAbs ≤ b ∧ ∀ i j, D * M i j ∈ (Int.castRingHom ℂ).range
theorem w355025 (w : w460388) {ι σ τ : Type} (T : ι → Matrix σ τ ℂ → Prop) (h : ∀ i M, T i M → w962158 b M) :
    ∃ c ≤ b, ∀ p (e : Loc p), c < p → ∀ i M, T i M → ∃ M₀ : Matrix σ τ e.W, M₀.map (w665339 e) = M := ⟨b, le_rfl, fun p e l i M t => by
  obtain ⟨D, d0, d1, d2⟩ := h i M t
  choose z hz using d2
  obtain ⟨u, hu⟩ := ((w556393.w570399.v565840 w e).int fun q => d0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs q (d1.trans_lt l))).exists_left_inv
  refine ⟨of fun i j => u * z i j, Matrix.ext fun i j => ?_⟩
  rw [map_apply, of_apply, map_mul, map_intCast, show (z i j : ℂ) = _ from hz i j, ← mul_assoc, ← map_intCast (w665339 e), ← map_mul, hu, map_one, one_mul]⟩
theorem w820682 (L : w148367 n) : w825663 L ℂ = (Int.castRingHom ℂ).mapMatrix (w825663 L ℤ) := Matrix.ext fun _ _ => by simp [w825663]
theorem solve {L : w148367 n} {x : w295602 n ℂ} (h : ∀ i, (w825663 L ℂ *ᵥ x) i ∈ (Int.castRingHom ℂ).range) (i) :
    (w825663 L ℤ).det * x i ∈ (Int.castRingHom ℂ).range := by
  have := w873338 (M := (w825663 L ℂ).adjugate) (fun i j => by rw [w820682, ← RingHom.map_adjugate]; exact ⟨_, rfl⟩) h i
  rwa [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, w820682, ← RingHom.map_det] at this
theorem w417897 (σ : Std H) : (w825663 H.L ℤ).det ≠ 0 := fun z => w451517 σ (by rw [w947640, z, Int.cast_zero])
variable {Q : Matrix (Fin N) (Fin n) ℂ} (s : Sc R H.L) (s₀ : Sc R H₀.L) (h : 99 ≤ R)
include s h
theorem w994429 (σ : Std H) {J : Finset (Fin N)} {π} (a : w688233 H.L π) (e : ∀ i, H.wt i ≠ 0 → π *ᵥ w779527 i = if i ∈ J then w779527 i else 0) : w962158 (w534253 R 3) π := by
  refine ⟨_, w417897 σ, le_of_add_le_left (v743440 σ s h), fun i j => ?_⟩
  rw [show π i j = (π *ᵥ w779527 j) i by simp]
  by_cases f : H.wt j = 0
  swap
  · refine mul_mem (intCast_mem _ _) ?_
    rw [e j f, ite_apply, w779527, Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _, zero_mem _]
  have c : π *ᵥ w779527 j ∈ w757551 H := w606223 σ fun y m => by rw [← a.r, w071410 σ m (w127874 (S := {0}) f), mulVec_zero]
  refine solve (fun t => ?_) i
  rw [← single_one_dotProduct t (_ *ᵥ _), w891079, w654254 c, w689330]
  refine sum_mem fun i _ => ?_
  rw [diag_apply, mul_diagonal]
  refine mul_mem (intCast_mem _ _) ((em (H.wt i = 0)).elim (fun z => ?_) fun z => ?_)
  · rw [w917792 σ c z]; exact zero_mem _
  have := congrFun ((w440546 c i).symm.trans ((a.w384715 _ _).symm.trans (a.r _ _))) i
  rw [e i z, Pi.smul_apply, show w779527 i i = 1 from Pi.single_eq_same _ _, smul_eq_mul, mul_one] at this
  rw [this]
  split_ifs
  exacts [by simp [w532108, w689330], by simp]
include s₀
theorem w804253 (q : w125289 H H₀ Q) {b : Fin l → Fin N} {t : Fin l → Fin n} (hb : ∀ k, H.wt (b k) = Pi.single k 1) (e : ∀ k, Q (b k) (t k) = 1) : w962158 (w534253 R 5) Q := by
  choose r u using q.row
  obtain ⟨V, w⟩ := q.w454046
  have k : ∀ i j, H.wt i ≠ 0 → Q i j ≠ 0 → r i = j := fun i j a c => H₀.one _ _ ((w _ _ (u i)).trans (w i j c).symm) (q.w369883 (u i) a)
  obtain ⟨D, δ, a, -, c⟩ := den q.σ s s₀ h r
  obtain ⟨c, d⟩ := c ℂ Q ⟨(w507285 q.σ).2, q.hm, fun i f => ⟨q.w369883 (u i) f, u i, fun a g => not_not.1 fun z => g (H.one _ _ (q.w303202 (u i) z rfl) f).symm,
    fun j g => not_not.1 fun z => g (k i j f z).symm⟩, fun a j f g => not_not.1 fun z => q.w312908 z g f, fun i j f => by
      obtain rfl := H.one i (b j) (f.trans (hb j).symm) (by simp [f])
      rw [k _ (t j) (by simp [f]) (e j ▸ one_ne_zero), e]⟩
  exact ⟨D, Int.cast_ne_zero.1 c, a, fun i j => ⟨_, congrFun₂ d i j⟩⟩
omit s in
theorem w268344 (q : w125289 H H₀ Q) (d : w962158 (w534253 R 5) Q) {S : Matrix (Fin n) (Fin N) ℂ} (e : Q * S = 1) (c : w688233 H₀.L (S * Q)) : w962158 (w534253 R 6) S := by
  obtain ⟨D, d0, d1, d2⟩ := d
  refine ⟨_, mul_ne_zero (w417897 q.σ₀) d0, (Int.natAbs_mul _ _).trans_le ((Nat.mul_le_mul ((le_of_add_le_left (v743440 q.σ₀ s₀ h)).trans
    (w301140 h (by omega))) d1).trans ((sq _).symm.trans_le (w619003 (e := 1) h (by rw [pow_one]; omega)))), fun i j => ?_⟩
  have k : ad H₀.L ℂ (S *ᵥ w779527 j) = S * ad H.L ℂ (w779527 j) * Q := ext_iff_mulVec.2 fun v => by
    rw [← w532108, ← Matrix.mul_one S, ← e, ← Matrix.mul_assoc, ← mulVec_mulVec, ← c.w384715, ← mulVec_mulVec, q.w059037, mulVec_mulVec (w779527 j), e, one_mulVec,
      Matrix.mul_assoc S, e, Matrix.mul_one, ← mulVec_mulVec, ← mulVec_mulVec, w532108]
  have := solve (L := H₀.L) (x := (D : ℂ) • S *ᵥ w779527 j) (fun t => by
    rw [mulVec_smul, Pi.smul_apply, ← single_one_dotProduct t (_ *ᵥ _), w891079, k, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, q.hm,
      Matrix.mul_assoc, ← Matrix.mul_assoc Q, e, Matrix.one_mul, ← w891079, ← smul_dotProduct, w820682]
    exact sum_mem fun a _ => mul_mem (by rw [mulVec_single_one]; exact d2 a t) ⟨w825663 H.L ℤ a j, by simp⟩) i
  rw [mulVec_single_one] at this
  rw [Int.cast_mul, mul_assoc]
  exact this
omit s₀
theorem v847862 {z : ℤ} (a : w654880 R (3 + (3 + 1) * R + 1) z) : 2 ^ z.natAbs ≤ w353565 R 3 :=
  (v049081 le_add_self (((a.w731930 (k := 2) h (by nlinarith)).trans (w045266 h)).trans le_self_add)).trans (w337659 2).le
theorem w627286 (σ : Std H) : ∃ ν, ∑ t : Fin N × Fin N, 2 ^ (H.wt t.1 ⬝ᵥ ν - H.wt t.2 ⬝ᵥ ν).natAbs ≤ w353565 R 30 ∧
    ∀ t : {t : Fin N × Fin N // H.wt t.1 ≠ H.wt t.2}, (H.wt t.1.1 - H.wt t.1.2) ⬝ᵥ ν ≠ 0 := (w941395 h ((v289906 σ).trans s.1) 3).imp fun ν a =>
  have b := fun i j => a (H.wt i - H.wt j) fun k => ((s.wt σ i k).v121055 h (s.wt σ j k)).le h
  ⟨w675162 s.1 fun t => (v847862 s h (sub_dotProduct _ _ ν ▸ (b t.1 t.2).2)).trans (w761155 (by omega) R), fun t => mt (b _ _).1 (sub_ne_zero.2 t.2)⟩
theorem w270374 (σ : Std H) {op : Fin N → Fin N} {m : Fin N → ℤ} {ν : Fin N → Fin l → ℤ} (c : ∀ o, H.wt o ≠ 0 → w129986 H o (op o) (m o) (ν o)) : ∃ ν₁, ∃ c ≤ w353565 R 30, ∀ t, w743629 H ν t ≠ 0 →
    ∀ (F : Type) [Field F] (p : ℕ), p.Prime → c < p → (p : F) = 0 → (2 : F) ^ (w743629 H ν t ⬝ᵥ ν₁) ≠ 1 := by
  obtain ⟨μ, a⟩ := w941395 h ((v289906 σ).trans s.1) 3
  refine ⟨μ, w353565 R 3, w761155 (by omega) R, fun t f F _ p q d z e => ?_⟩
  obtain ⟨u, v⟩ := a (w743629 H ν t) fun k => by
    have w := fun i => ((w161048 σ i).2 k).le.trans s.1
    have : (∑ o ∈ t.2.2.1, (1 - t.2.2.2 o) * (H.wt t.1 - H.wt t.2.1) ⬝ᵥ ν o * H.wt o k).natAbs ≤ R * (2 * 4 * R) :=
      (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun o _ => (em (H.wt o = 0)).elim (fun z => by simp [z]) fun z => by
        have := (c o z).w236842 t.1
        have := (c o z).w236842 t.2.1
        have := Int.units_natAbs (t.2.2.2 o)
        rw [Int.natAbs_mul, Int.natAbs_mul, sub_dotProduct]
        exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (w o)).trans
          (Nat.mul_le_mul_right _ (t.2.2.1.card_le_univ.trans (by simpa using s.1))))
    have := w t.1
    have := w t.2.1
    have : 4 * R + R * (2 * 4 * R) ≤ R ^ 3 := by nlinarith [Nat.mul_le_mul h h]
    simp only [w654880, w743629, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    omega
  have g := v847862 s h v
  generalize w743629 H ν t ⬝ᵥ μ = r at *
  have o := one_lt_pow₀ (one_lt_two (α := ℤ)) (Int.natAbs_ne_zero.2 (mt u f))
  refine w751526 q z (sub_ne_zero.2 o.ne') (by zify at g d ⊢; rw [abs_lt]; omega) ?_
  rcases r.natAbs_eq with t | t <;> rw [t] at e <;> simpa [sub_eq_zero, -Nat.cast_natAbs] using e

end w399838.w476069
