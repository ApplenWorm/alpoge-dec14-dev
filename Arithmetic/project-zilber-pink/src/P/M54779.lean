import P.M57617
import P.M71329
import P.M24435
import P.M79974
import P.M02019
import P.M39406
import P.M00396

set_option autoImplicit false
noncomputable section
namespace w399838.W.v129527
open Matrix w581521 w581521.L w581521.w569026.w449706 w060607 Submodule
open w581521.W (w137743 v699051 w748115 w921278)

variable {R N k l : ℕ} {a b c : Type} {M M' : Matrix a b ℚ} {q : ℚ}
theorem v858917 (i k R : ℕ) : w857491^[k + i] R = w857491^[i] (w857491^[k] R) := by rw [add_comm, Function.iterate_add_apply]
theorem w271716 (h : w123946 N q) : w123946 N (q : ℂ) := h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans (by rw [k.2.2.2, map_zero])⟩
def Q (R k : ℕ) (M : Matrix a b ℚ) : Prop := w599178 (w857491^[k] R) M
theorem Q.mono (h : Q R k M) (e : k ≤ l := by omega) : Q R l M := fun i j => w758391 (h i j) (w761155 e R)
theorem Q.v159054 (h : Q R k M) : Q R k Mᵀ := fun i j => h j i
section
variable (w085240 : K.w061500)
include w085240
theorem v365686 (h : w123946 N q) : ⌈q⌉₊ ≤ N := Nat.ceil_le.2 (by
  have : (q.num : ℚ) ≤ N := by exact_mod_cast (le_abs_self _).trans ((w085240 N _ (w271716 h)).2.2.2.2.2.2 q rfl).2
  rw [← q.num_div_den, div_le_iff₀ (Nat.cast_pos.2 q.den_pos)]
  exact this.trans (le_mul_of_one_le_right N.cast_nonneg (Nat.one_le_cast.2 q.den_pos)))
theorem den {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℚ} (h : w599178 N M) : w921278 N.factorial M :=
  ⟨_, N.factorial_pos, le_rfl, fun i j => Nat.dvd_factorial (M i j).den_pos ((w085240 N _ (w271716 (h i j))).2.2.2.2.2.2 _ rfl).1⟩
end
variable (g : w524132 R)
include g
theorem v224196 (k : ℕ) : 2 ≤ w857491^[k] R := le_trans (le_trans (by norm_num) g) (w180749 k R)
theorem v458770 {z : ℤ} (h : |z| ≤ 1) : w123946 (w857491^[k] R) (z : ℚ) := have := v224196 g k; w511838 (by omega) (by omega)
theorem Q.v651521 (h : Q R k M) (e : k ≤ 16384 := by omega) : w599178 (A 1 R) M := fun i j => w758391 (h i j) (w461592 g e)
theorem Q.add (h : Q R k M) (h' : Q R k M') : Q R (k + 4) (M + M') := fun i j => v858917 4 k R ▸ w467931 (h i j) (h' i j) (v224196 g k)
theorem Q.smul (p : w123946 (w857491^[k] R) q) (h : Q R k M) : Q R (k + 4) (q • M) := fun i j => v858917 4 k R ▸ w722621 p (h i j) (v224196 g k)
theorem Q.v122109 [DecidableEq a] (z : ℤ) (h : |z| ≤ 1) : Q R k (z • 1 : Matrix a a ℚ) := fun i j => by
  rw [Matrix.smul_apply, one_apply]
  split_ifs
  exacts [by simpa using v458770 g h, by simpa using v458770 g (z := 0) (by simp)]
theorem w942729 [Fintype b] (n : Fintype.card b ≤ R) {u v : b → ℚ} (p : ∀ i, w123946 (w857491^[k] R) (u i)) (r : ∀ i, w123946 (w857491^[k] R) (v i)) :
    w123946 (w857491^[k + 8] R) (∑ i, u i * v i) :=
  v858917 4 (k + 4) R ▸ w430289 (n.trans (w180749 _ R)) fun i _ => v858917 4 k R ▸ w722621 (p i) (r i) (v224196 g k)
theorem Q.mul [Fintype b] (n : Fintype.card b ≤ R) {C : Matrix b c ℚ} (h : Q R k M) (h' : Q R k C) : Q R (k + 8) (M * C) :=
  fun i j => w942729 g n (h i) (h' · j)
section
variable [Fintype a] [DecidableEq a] (n : Fintype.card a ≤ R) {M : Matrix a a ℚ} (h : Q R k M)
include n h
theorem Q.det : w123946 (w857491^[k + 12] R) M.det := by
  rw [det_apply', v858917 4 (k + 8)]
  refine w430289 ?_ fun σ _ => ?_
  · rw [Finset.card_univ, Fintype.card_perm]
    exact (Nat.factorial_le (n.trans (Nat.le_add_right R 2))).trans ((Nat.factorial_le_pow _).trans (w761155 (by omega : 1 ≤ k + 8) R))
  · rw [v858917 4 (k + 4)]
    exact w722621 (v458770 g (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; rfl)) (v858917 4 k R ▸ w924825 (n.trans (w180749 k R)) fun i _ => h _ i) (v224196 g _)
theorem Q.v308409 : Q R (k + 16) M⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv']
  refine Q.smul g (w128281 (h.det g n)) fun x y => adjugate_apply M x y ▸ Q.det g n fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using v458770 g (z := 1) le_rfl, by simpa using v458770 g (z := 0) (by simp), h u v]
end
section
variable {n : ℕ} {L : w148367 n} (s : v721114 L R)
include s
theorem w400407 (i j l) : w123946 (w857491^[k] R) (L.c i j l : ℚ) :=
  w511838 ((s.2 i j l).trans (Nat.cast_le.2 (w180749 k R))) (one_le_two.trans (v224196 g k))
theorem w274802 {v : w295602 n ℚ} (h : ∀ i, w123946 (w857491^[k] R) (v i)) : Q R (k + 8) (ad L ℚ v) := fun x y => by
  simpa [ad, Matrix.sum_apply] using w942729 g ((Fintype.card_fin n).trans_le s.1) h fun i => w400407 g s i x y
theorem w043351 : Q R 12 (w825663 L ℚ) := fun i j => by
  have c := (Fintype.card_fin n).trans_le s.1
  have := w430289 (s := Finset.univ) (c.trans (w180749 _ R)) fun x _ => w942729 (k := 0) g c (w400407 g s i x) (w400407 g s j · x)
  rw [← v858917] at this
  simpa [w825663, trace, mul_apply] using this
end
variable {D H : w063846} {t : w427199 D.n ℚ} {φ ψ} {z : w295602 D.n ℝ}
omit g in
theorem w214864 (tt : t * t = 1) {x : w295602 D.n ℚ} : w729349 x ∈ w065886 D t ↔ ∀ i : Option (Fin D.n),
    (i.elim (t + (-1 : ℤ) • 1) fun i => ad D.L ℚ (((1 : ℤ) • 1 + t)ᵀ i)) *ᵥ x = 0 := by
  have o : w729349 (0 : w295602 D.n ℚ) = 0 := funext fun _ => Rat.cast_zero
  have e : ∀ u : w295602 D.n ℝ, w343542 (1 + t) *ᵥ u = ∑ i, u i • w729349 ((1 + t)ᵀ i) := fun u => funext fun j => by
    simp [mulVec, dotProduct, w343542, w729349, mul_comm, -transpose_add]
  rw [Option.forall, one_smul, neg_one_zsmul]
  refine and_congr (by rw [w506176, w238144.eq_iff, Option.elim, add_mulVec, neg_mulVec, one_mulVec, add_neg_eq_zero])
    ⟨fun h i => w238144 ((w412362 _ _).symm.trans ((h _ ?_).trans o.symm)), fun h u p => ?_⟩
  · simpa [e, Pi.single_apply, -transpose_add] using w383868 tt (Pi.single i 1)
  · have : ad D.L ℝ (w343542 (1 + t) *ᵥ u) *ᵥ w729349 x = 0 := by
      rw [e, w963047, sum_mulVec]
      exact Finset.sum_eq_zero fun i _ => by
        rw [w758509, smul_mulVec]; exact smul_eq_zero_of_right _ ((w412362 _ _).trans ((congrArg w729349 (h i)).trans o))
    rwa [w283705, w261683, add_mulVec, one_mulVec, p, ← two_smul ℝ u, w758509, smul_mulVec, smul_eq_zero_iff_right two_ne_zero] at this
theorem w846178 (w085240 : K.w061500) (w652651 : K.w047011) (tt : t * t = 1) (s : v721114 D.L R) (h : w599178 R t) (W : ℕ) : span ℝ (w381933 D t W) ≤ span ℝ (w381933 D t (A 7 R)) := by
  have h0 : Q R 0 t := h
  obtain ⟨M, m1, w066881⟩ : ∃ M : Option (Fin D.n) → w427199 D.n ℚ, (∀ i, w599178 (A 1 R) (M i)) ∧ ∀ x, w729349 x ∈ w065886 D t ↔ ∀ i, M i *ᵥ x = 0 :=
    ⟨_, Option.forall.2 ⟨(h0.add g (Q.v122109 g _ le_rfl)).v651521 g, fun i => (w274802 g s (((Q.v122109 g _ le_rfl).add g h0).v159054 i)).v651521 g⟩, fun _ => w214864 tt⟩
  have u : ∀ x : w295602 D.n ℚ, (∀ l ∈ Set.range fun (p : _ × _) j => (M p.1 p.2 j : ℂ), l ⬝ᵥ (fun i => (x i : ℂ)) = 0) ↔ w729349 x ∈ w065886 D t := fun x => by
    simp only [w066881, Set.forall_mem_range, Prod.forall, funext_iff, mulVec, dotProduct, Pi.zero_apply, ← Rat.cast_mul, ← Rat.cast_sum,
      Rat.cast_eq_zero]
  refine span_le.2 ?_
  rintro _ ⟨⟨v, rfl⟩, p, -⟩
  have := (w652651 _ (A 1 R) _ (w693945.w641148 g) (w693945.v381367 ((Fintype.card_fin _).trans_le s.1)) (Set.forall_mem_range.2 fun p j => w271716 (m1 p.1 p.2 j.1))).1
    (w684624 v) ((u _).2 p) fun i => Rat.den_intCast _
  refine (AddSubgroup.closure_le ((span ℝ (w381933 D t (A 7 R))).toAddSubgroup.comap ((Rat.castHom ℝ).toAddMonoidHom.compLeft _))).2
    ?_ this
  rintro x ⟨x1, w838305⟩
  refine subset_span ⟨⟨fun i => (x i).num, funext fun i => congrArg Rat.cast (Rat.coe_int_num_of_den_eq_one (w838305 i).1)⟩, (u x).1 x1, ?_⟩
  have a : ∀ i, |w729349 x i| ≤ A 2 R := fun i => show |(x i : ℝ)| ≤ _ by exact_mod_cast (w838305 i).2
  have b : ∀ i j, |w825663 D.L ℝ i j| ≤ (A 1 R + 1 : ℕ) := fun i j => by
    have := (w085240 _ _ (w271716 ((w043351 g s).v651521 g (by omega) i j))).1
    rw [Complex.norm_ratCast, ← Nat.cast_succ] at this
    rwa [← w219879]
  refine (neg_le_abs _).trans ((B.w398112.w582664 s.1 a fun i => B.w398112.w582664 s.1 (b i) a).trans ?_)
  exact_mod_cast w693945.up (w693945.v665522 g (w693945.v381367 le_rfl) (w693945.v665522 g (w693945.up le_rfl) (w693945.v665522 g (w693945.v381367 le_rfl) (w693945.v665522 (j := 2) g
    (w693945.ad g le_rfl (w693945.w220534 g (by decide))) le_rfl))))
theorem v073241 (w085240 : K.w061500) (w652651 : K.w047011) (Y : w915273 D H t φ ψ z q) (tt : t * t = 1) (s : v721114 D.L R) (s' : v721114 H.L R) (h : w599178 R t) (p : w599178 R φ) :
    (w123946 (A 1 R) q ∧ q.num.natAbs ≤ A 1 R ∧ q.den ≤ A 1 R ∧ ⌈q⌉₊ ≤ A 1 R ∧ ⌈q⁻¹⌉₊ ≤ A 1 R) ∧ w599178 (A 1 R) ψ ∧
      (w921278 (A 2 R) t ∧ w921278 (A 2 R) φ ∧ w921278 (A 2 R) (φ * ψ)) ∧ z ∈ span ℝ (w381933 D t (A 7 R)) := by
  have p0 : Q R 0 φ := p
  have c := (Fintype.card_fin _).trans_le s.1
  have c' := (Fintype.card_fin _).trans_le s'.1
  have d := w084195 (R := ℚ) H.mem
  have w456038 := p0.v159054.mono.mul g c (w043351 g s)
  have w475049 := Y.k ▸ w456038.mul g c p0.mono
  have e : ψ = (q • w825663 H.L ℚ)⁻¹ * (φᵀ * w825663 D.L ℚ) := by
    rw [← Y.p, nonsing_inv_mul_cancel_left _ _ (by rw [det_smul]; exact (mul_ne_zero (pow_ne_zero _ Y.q0.ne') d).isUnit)]
  have w303567 := e ▸ (w475049.v308409 g c').mul g c' w456038.mono
  have w824431 := ((w475049.mul g c' ((w043351 g s').v308409 g c')).v651521 g) ⟨0, w569026.w708367.w951349 Y.S.hom.1⟩ ⟨0, w569026.w708367.w951349 Y.S.hom.1⟩
  rw [smul_mul_assoc, mul_nonsing_inv _ d.isUnit, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at w824431
  have w353047 := (w085240 _ _ (w271716 w824431)).2.2.2.2.2.2 q rfl
  have f := fun {m n} {M : Matrix (Fin m) (Fin n) ℚ} (h : w599178 (A 1 R) M) => w569026.w708367.w278755 (den w085240 h) (w693945.w249014 g le_rfl)
  exact ⟨⟨w824431, by have := w353047.2; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this, w353047.1, v365686 w085240 w824431, v365686 w085240 (w128281 w824431)⟩, w303567.v651521 g,
    ⟨f (Q.v651521 (k := 0) g h), f (p0.v651521 g), f ((p0.mono.mul g c' w303567).v651521 g)⟩, Y.w846178.elim fun W => (w846178 g w085240 w652651 tt s h W ·)⟩
theorem w612393 (s₀ : v699051 D) (s : v721114 D.L R) (c : ∀ ω ∈ w137743 D, ω * t = t * ω) (d : w921278 (A 2 R) t) : ∃ c ≤ A 12 R, ∀ D' ι N X, w748115 D D' ι N X →
    ∃ t', t' * ι = ι * t ∧ (∀ ω ∈ w137743 D', ω * t' = t' * ω) ∧ w921278 ((N + 2) ^ c) t' :=
  (W.ext s₀ c s.2 d).imp fun _ h => ⟨h.1.trans (by
    have := s.1
    have := le_refl R
    have := le_refl (A 2 R)
    unfold w821038
    repeat' first | exact w693945.v381367 ‹_› | exact w693945.up ‹_› | exact w693945.w220534 g (by decide) | with_reducible first | apply w693945.ad g | apply w693945.v665522 g | apply w693945.w857491 g | apply w693945.w249014 g), h.2⟩

end w399838.W.v129527
