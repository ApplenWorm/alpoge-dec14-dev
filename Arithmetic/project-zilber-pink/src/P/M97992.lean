import P.M30844
import P.M90223
import P.M02019
import P.M47527

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w399838
open w060607 Matrix
variable {F : ℕ → ℕ} (g : w265480 F) {R : ℕ}
include g
theorem w265480.m768693 (R : ℕ) : R ≤ F R := (w693945.v381367 le_rfl).trans (g.le R)
theorem w265480.w636913 {j : ℕ} (h : j ≤ 9 := by decide) : A j R ≤ F R := (w693945.w743159 h).trans (g.le R)
theorem w265480.w382937 (j : ℕ) (h : j ≤ 99 := by decide) : F^[j] R ≤ w733626 F R := Function.monotone_iterate_of_id_le g.m768693 h R
theorem w265480.v157470 (b : w524132 R) : 65536 ≤ R ∧ R ≤ F R ∧ F R ≤ F (F R) ∧ F (F R) ≤ F (F (F R)) ∧ F (F (F R)) ≤ F (F (F (F R))) ∧
    F (F (F (F R))) ≤ F (F (F (F (F R)))) ∧ F (F (F (F (F R)))) ≤ F (F (F (F (F (F R))))) ∧
    F (F (F (F (F (F R))))) ≤ F (F (F (F (F (F (F R)))))) ∧ F (F (F (F (F (F (F R)))))) ≤ F (F (F (F (F (F (F (F R))))))) ∧
    F (F (F (F (F (F (F (F R))))))) ≤ w733626 F R :=
  ⟨b, g.m768693 _, g.m768693 _, g.m768693 _, g.m768693 _, g.m768693 _, g.m768693 _, g.m768693 _, g.m768693 _, g.w382937 8⟩
variable (R) {a c : ℕ}
theorem w265480.mul (x : a ≤ R := by omega) (y : c ≤ R := by omega) (b : 65536 ≤ R := by omega) : a * c ≤ F R := (w693945.v665522 (j := 0) b x y).trans g.w636913
theorem w265480.pow (x : a ≤ R := by omega) (y : c ≤ R := by omega) (b : 65536 ≤ R := by omega) : a ^ c ≤ F R := (w693945.w857491 (j := 0) b x y).trans g.w636913
theorem w265480.v236714 (x : a ≤ R := by omega) (b : 65536 ≤ R := by omega) : a.factorial ≤ F R := (w693945.w249014 (j := 0) b x).trans g.w636913
omit g
variable {R} {K : Type} [Field K] {x y : K} {n : Type} [Fintype n] [DecidableEq n]
theorem w123946.up (h : w123946 R x) {R' : ℕ} (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : w123946 R' x := w758391 h l
theorem M.w078504 (b : w524132 R) (h : w123946 R x) (k : w123946 R y) : w123946 (A 1 R) (x * y) := w758391 (w722621 h k (w399838.K.P.v224196 b)) (w461592 b)
theorem M.w502888 (b : w524132 R) (h : w123946 R x) (k : w123946 R y) : w123946 (A 1 R) (x + y) := w758391 (w467931 h k (w399838.K.P.v224196 b)) (w461592 b)
theorem M.w436009 (b : w524132 R) {c : ℤ} (h : |c| ≤ 1) : w123946 R (c : K) := w511838 (h.trans (by exact_mod_cast w399838.K.P.v224196 b)) (w399838.K.P.v224196 b)
theorem M.w576756 (b : w524132 R) (c : Fintype.card n ≤ R) {E : Matrix n n K} (h : ∀ i j, w123946 R (E i j)) : w123946 (A 3 R) E.det := by
  rw [det_apply']
  have w747348 := w693945.w641148 (j := 1) b
  refine w758391 (w430289 (R := A 2 R) (by rw [Finset.card_univ, Fintype.card_perm]; exact w693945.up (w693945.w249014 (j := 0) b c)) fun σ _ => ?_)
    ((w461592 (w693945.w641148 b)).trans w693945.w400815.le)
  exact w693945.w400815 (j := 1) (k := 1) ▸ M.w078504 w747348 (M.w436009 w747348 (by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]))
    (w758391 (w924825 c fun i _ => h _ _) (w461592 b))
include g
theorem w265480.w939312 (h : w123946 R x) (k : w123946 R y) (b : 65536 ≤ R := by omega) : w123946 (F R) (x * y) := w758391 (M.w078504 b h k) g.w636913
theorem w265480.w909664 (h : w123946 R x) (k : w123946 R y) (b : 65536 ≤ R := by omega) : w123946 (F R) (x / y) := div_eq_mul_inv x y ▸ g.w939312 h (w128281 k)
theorem w265480.w392811 (h : w123946 R x) (k : w123946 R y) (b : 65536 ≤ R := by omega) : w123946 (F R) (x - y) := by
  have := M.w502888 (w693945.w641148 (j := 1) b) (w758391 h (w693945.v381367 le_rfl)) (M.w078504 b (M.w436009 (c := -1) b (by simp)) k)
  rw [w693945.w400815] at this
  simpa [sub_eq_add_neg] using w758391 this g.w636913
theorem w265480.w433939 {E : Matrix n n K} (h : ∀ i j, w123946 R (E i j)) (c : Fintype.card n ≤ R) (b : 65536 ≤ R := by omega) : w123946 (F R) E.det :=
  w758391 (M.w576756 b c h) g.w636913
theorem w265480.w471523 {l m : Type} {E : Matrix l n K} {E' : Matrix n m K} (h : ∀ i j, w123946 R (E i j)) (k : ∀ i j, w123946 R (E' i j))
    (c : Fintype.card n ≤ R) (b : 65536 ≤ R := by omega) : ∀ i j, w123946 (F R) ((E * E') i j) := fun i j =>
  w758391 (w430289 (R := A 1 R) (w693945.v381367 c) fun _ _ => M.w078504 b (h _ _) (k _ _)) (((w461592 (w693945.w641148 b)).trans w693945.w400815.le).trans g.w636913)
theorem w265480.w543616 {E E' : Matrix n n K} (h : ∀ i j, w123946 R (E i j)) (e : E' * E = 1) (c : Fintype.card n ≤ R) (b : 65536 ≤ R := by omega) :
    ∀ i j, w123946 (F R) (E' i j) := fun i j => by
  rw [← inv_eq_left_inv e, inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', adjugate_apply, smul_eq_mul]
  refine w758391 (M.w078504 (w693945.w641148 b) (w128281 (M.w576756 b c h)) (M.w576756 b c fun s t => ?_)) (w693945.w400815.le.trans g.w636913)
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using M.w436009 (K := K) (c := 1) b (by simp), w031921 (w399838.K.P.v224196 b), h s t]
end w399838

namespace w399838.M
open w581521 w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.w243304 Matrix w060607
open w933418 (v921748 w940399 w277309 v083616 v159054 w015331 w605271)
variable {F : ℕ → ℕ} {S : w911996} {a b R R' N : ℕ} {c : ℂ}
theorem w718058 {q : ℚ} (h : w123946 R q) : w123946 R (q : ℂ) := w399838.K.P.w174985 (Rat.castHom ℂ) h
theorem w984196 {K : Type} [CommRing K] {q : ℤ} (h : w123946 R q) : w123946 R (q : K) := w399838.K.P.w174985 (Int.castRingHom K) h
theorem w039467 (h : w123946 R c) : IsAlgebraic ℚ c :=
  let ⟨P, p⟩ := h; IsAlgebraic.extendScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int ⟨P, p.1, p.2.2.2⟩
theorem w476998 (h : w123946 R c) : c ∈ w340002 := mem_algebraicClosure_iff.2 (w039467 h)
theorem w355405 (h : w123946 R c) (l : R ≤ b := by first | with_reducible exact le_rfl | omega) : c ∈ w976467 b := IntermediateField.subset_adjoin _ _ (w758391 h l)
theorem w838905 (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : w976467 a ≤ w976467 b := IntermediateField.adjoin.mono _ _ _ fun _ h => w758391 h l
instance w714010 (b : ℕ) : FiniteDimensional ℚ (w976467 b) :=
  have := (w399838.K.w669762.w230733 b).to_subtype; IntermediateField.finiteDimensional_adjoin fun _ h => (w039467 h).isIntegral
theorem w095633 {σ : ℂ ≃+* ℂ} (h : ∀ z, w123946 b z → σ z = z) : ∀ z ∈ w976467 b, σ z = z := fun _ k =>
  (IntermediateField.adjoin_le_iff (T := (σ.toRingHom.eqLocusField (.id ℂ)).toIntermediateField σ.toRingHom.toRatAlgHom.commutes)).2 h k
theorem w022247 {V p} (h : w565168 (w976467 b) V p) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : w565168 (w976467 a) V p := fun z k => h z (w838905 l k)
section
variable {P Q : ℕ → ValuationSubring ℂ → Prop} {ι : Sort _}
theorem w770691 (h : Ab a P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : Ab b Q :=
  fun p hp t V v => k p V hp v (h p hp (l.trans_lt t) V v)
theorem w527014 (h : Ab a P) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : Ab b P := w770691 h (fun _ _ _ _ => id) l
theorem w594107 (k : ∀ p V, P p V) : Ab b P := fun _ _ _ _ _ => k _ _
theorem w283471 (h : Ab a P) (k : Ab b Q) : Ab (max a b) fun p V => P p V ∧ Q p V :=
  fun p hp t V v => ⟨h p hp (max_lt_iff.1 t).1 V v, k p hp (max_lt_iff.1 t).2 V v⟩
theorem w858985 {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, Ab b (P i)) : Ab b fun p V => ∀ i, P i p V :=
  fun p hp t V v i => h i p hp t V v
theorem w695383 (h : Ab b P) : w274932 P := ⟨_, b.factorial_pos, fun p hp n => h p hp (not_le.1 (mt hp.dvd_factorial.2 n))⟩
theorem w736680 (h : Ab b P) : w912200 b fun p v => P p v.V := fun p hp t V v _ => h p hp t V v
theorem w378871 (h : Ab b P) : w053045 b fun p v => P p v.V := fun p hp t V v _ _ => h p hp t V v
theorem w523889 (N : ℕ) : Ab N fun p _ => N < p := fun _ _ t _ _ => t
theorem w401398 (h : 0 < N) : Ab N fun p _ => N.Coprime p := fun _ hp t _ _ => (Nat.coprime_of_lt_prime h.ne' t hp).symm
theorem w707148 (h : 0 < N) : Ab N fun p _ => ¬ p ∣ N := fun _ _ t _ _ => Nat.not_dvd_of_pos_of_lt h t
theorem w152416 (h : w123946 b c) : Ab b fun _ V => c ∈ V := (w399838.K.v783589.w085240 b c h).2.2.2.2.2.1
theorem w428288 (h : w123946 b c) (z : c ≠ 0) : Ab b fun _ V => V.valuation c = 1 := w770691 (w283471 (w152416 h) (w152416 (w128281 h))) fun _ V _ _ k =>
  (v974137.T.w626910 V k.1).2 fun l => ((v974137.T.v599491 V).1 l).elim z fun n => n k.2
theorem w336578 (g : w265480 F) (R n : ℕ) (h : 0 < N) (x : n ≤ R := by omega) (y : N ≤ R := by omega) (B : 65536 ≤ R := by omega) :
    Ab (F R) fun p _ => N ∈ w015331 n p := fun p _ t _ _ => ⟨h, fun l hl d => by
  have := Fact.mk hl
  have lR := (Nat.le_of_dvd h d).trans y
  refine Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hl.pos Nat.card_pos) (lt_of_le_of_lt ?_ t)
  have : Nat.card (GL (Fin n) (ZMod l)) ≤ (l ^ n) ^ n := (Nat.card_le_card_of_injective _ Units.val_injective).trans_eq (by
    simp [Matrix])
  exact (w693945.v665522 (j := 2) B (w693945.v381367 lR) (this.trans (w693945.w857491 B (w693945.w857491 (j := 0) B lR x) (w693945.v381367 x)))).trans g.w636913⟩
end
section
variable {P Q : ∀ p, v921748 p → Prop} {ι : Sort _}
theorem w423463 (h : w912200 a P) (k : ∀ p v, p.Prime → P p v → Q p v) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : w912200 b Q :=
  fun p hp t V v w => k p _ hp (h p hp (l.trans_lt t) V v w)
theorem w270510 (h : w912200 a P) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : w912200 b P := w423463 h (fun _ _ _ => id) l
theorem w675419 (h : w912200 a P) (k : w912200 b Q) : w912200 (max a b) fun p v => P p v ∧ Q p v :=
  fun p hp t V v w => ⟨h p hp (max_lt_iff.1 t).1 V v w, k p hp (max_lt_iff.1 t).2 V v w⟩
theorem w376479 {P : ι → ∀ p, v921748 p → Prop} (h : ∀ i, w912200 b (P i)) : w912200 b fun p v => ∀ i, P i p v := fun p hp t V v w i => h i p hp t V v w
theorem w575378 (h : w912200 b P) : w053045 b P := fun p hp t V v w _ => h p hp t V v w
theorem w809396 (h : w912200 b P) : w053045 b P := w575378 h
theorem w815837 (h : w912200 b P) {p} (hp : p.Prime) (v : v921748 p) (l : b < p := by omega) : P p v := h p hp l v.V v.lt v.lt
theorem w157990 (h : w053045 a P) (k : ∀ p v, p.Prime → P p v → Q p v) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : w053045 b Q :=
  w423463 h (fun p v hp x s => k p v hp (x (w022247 s l))) l
theorem w978375 (h : w053045 a P) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : w053045 b P := w157990 h (fun _ _ _ => id) l
theorem w204748 (h : w053045 a P) (k : ∀ p v, p.Prime → b < p → P p v → Q p v) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : w053045 b Q :=
  fun p hp t V v w s => k p _ hp t (w978375 h l p hp t V v w s)
theorem w531484 (h : w053045 a P) (k : w053045 b Q) : w053045 (max a b) fun p v => P p v ∧ Q p v :=
  fun p hp t V v w s => ⟨w978375 h (le_max_left a b) p hp t V v w s, w978375 k (le_max_right a b) p hp t V v w s⟩
theorem w748473 {P : ι → ∀ p, v921748 p → Prop} (h : ∀ i, w053045 b (P i)) : w053045 b fun p v => ∀ i, P i p v := fun p hp t V v w s i => h i p hp t V v w s
theorem w373280 (b : ℕ) : w053045 b fun p v => w565168 (w976467 b) v.V p := fun _ _ _ _ _ _ s => s
theorem w782594 (N : ℕ) : w912200 N fun p _ => N < p := w736680 (w523889 N)
theorem w550606 (N : ℕ) : w053045 N fun p _ => N < p := w378871 (w523889 N)
theorem w112969 : w912200 3 fun p _ => p ≠ 3 := fun _ _ t _ _ _ => t.ne'
theorem w330143 (h : 0 < N) : w912200 N fun p _ => N.Coprime p := w736680 (w401398 h)
theorem w098533 (h : 0 < N) : w053045 N fun p _ => ¬ p ∣ N := w378871 (w707148 h)
theorem w288929 (h : w123946 b c) : w912200 b fun _ v => c ∈ v.V := w736680 (w152416 h)
theorem w760419 (h : w123946 b c) (z : c ≠ 0) : w053045 b fun _ v => v.V.valuation c = 1 := w378871 (w428288 h z)
theorem w907868 {l m : Type} {E : Matrix l m ℂ} (h : ∀ i j, w123946 b (E i j)) : w912200 b fun _ v => w882884.w915899.v327689 v.V.toSubring E :=
  w376479 fun i => w376479 fun j => w288929 (h i j)
theorem w251995 (g : w265480 F) (R n : ℕ) (h : 0 < N) (x : n ≤ R := by omega) (y : N ≤ R := by omega) (B : 65536 ≤ R := by omega) :
    w053045 (F R) fun p _ => ∀ j, N ^ j ∈ w015331 n p :=
  w157990 (w378871 (w336578 g R n h)) fun _ _ _ k j => ⟨pow_pos h j, fun l t d => k.2 l t (t.dvd_of_dvd_pow d)⟩
theorem w453791.ex (w331580 : w453791 F) (h : w053045 a P) (R : ℕ) (l : a ≤ R := by omega) (B : 65536 ≤ R := by omega) :
    ∃ (r : ℕ) (w : v921748 r), r.Prime ∧ R < r ∧ r ≤ F R ∧ P r w :=
  let ⟨r, w, hr, x, y, s⟩ := (w331580 R B).2; ⟨r, w, hr, x, y, w978375 h l r hr x w.V w.lt w.lt s⟩
theorem w453791.v817048 (w331580 : w453791 F) (R : ℕ) (B : 65536 ≤ R := by omega) :
    w912200 (F R) fun p v => ∀ σ, w335949 v.V 1 σ ∨ (w565168 (w976467 R) v.V p ∧ w335949 v.V p σ) → ∀ a ∈ w976467 R, σ a = a := w423463 (w331580 R B).1 fun _ _ _ k => k.2
theorem w453791.w744206 (w331580 : w453791 F) (R : ℕ) (B : 65536 ≤ R := by omega) : w053045 (max R (F R)) fun _ v => ∀ c ∈ w976467 R, c ∈ v.V → c ∈ w882884.w915899.w254209 v :=
  w157990 (w531484 (w373280 R) (w575378 (w331580 R B).1)) fun p v hp k c h i =>
    let ⟨z, e⟩ := w167885.w803503.w351412 hp v.lt i (k.1 c h i)
    ⟨z, _, k.2.1 _ (sub_mem h (intCast_mem _ z)) e, by rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hp.ne_zero), add_sub_cancel]⟩
theorem w453791.w946110 (w331580 : w453791 F) (h : w123946 R c) (B : 65536 ≤ R := by omega) : w053045 (max R (F R)) fun _ v => c ∈ w882884.w915899.w254209 v :=
  w157990 (w531484 (w331580.w744206 R) (w575378 (w288929 h))) fun _ _ _ k => k.1 c (w355405 h) k.2
theorem w663470 (al : w588762 F S) {D : w063846} {C : D.v410370} (e : C = S.C D) (s : w224615 D R) :
    w912200 (F R) fun _ v => ∀ d α y, w940399 D D d α → w605271 v C y → w605271 v C (v159054 α y) := e ▸ w423463 (al D D R s s) fun _ _ _ k => k.2.1
end

variable {D D' : w063846} {T : w534253} {m : T.w558391} {o : w057085 T D} {C : D.v410370} {M r : ℕ} {y : w295602 D.n ℝ} {𝔱 : w508236 D.n} {x : T.X} {f : T.R}
theorem w587893 {n} {L : w148367 n} (h : v721114 L R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : v721114 L R' :=
  ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem w763140 {K α : Type} [Field K] [v405338 K α] {z : α} (h : w436018 K R z) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : w436018 K R' z := fun j => w758391 (h j) l
theorem w999189 {σ τ : Type} {α : Matrix σ τ ℚ} (h : w599178 R α) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : w599178 R' α := fun i j => w758391 (h i j) l
theorem w899648 (h : w224615 D R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : w224615 D R' := ⟨h.1.trans l, w587893 h.2.1 l, w763140 h.2.2 l⟩
theorem w725504 (h : v080436 M R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : v080436 M R' := ⟨h.1, h.2.1, h.2.2.trans l⟩
theorem w043570 (h : 65536 ≤ R := by omega) : v080436 3 R := ⟨three_pos, dvd_rfl, by omega⟩
theorem w097623 {n} {U : w508236 n} (h : w234091.w591806 U R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : w234091.w591806 U R' :=
  h.trans (Submodule.span_mono fun _ ⟨u, z, e, k⟩ => ⟨u, z, e, fun i => (k i).trans (Int.ofNat_le.2 l)⟩)
theorem w269095.up (h : w269095 D y 𝔱 R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : w269095 D y 𝔱 R' := ⟨w899648 h.1 l, h.2.1, w763140 h.2.2.1 l, w097623 h.2.2.2 l⟩
theorem w452652.up {ρ : v169275.w816339 D 𝔱} (h : w452652 ρ R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : w452652 ρ R' :=
  ⟨h.1, w097623 h.2.1 l, fun i => w763140 (h.2.2.1 i) l, w999189 h.2.2.2 l⟩
theorem w452652.w774495 {ρ : v169275.w816339 D 𝔱} (h : w452652 ρ R) (s : w224615 D R) : w269095 D D.y₀ 𝔱 R := ⟨s, h.1.1, s.2.2, h.2.1⟩
theorem w467740.up (h : w467740 m R f) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : w467740 m R' f := h.imp fun _ k => ⟨w172116 k.1 l, k.2⟩
theorem v785579.up (h : v785579 m R f) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : v785579 m R' f := h.imp fun _ k => ⟨k.1, k.2.1.trans l, fun i => (k.2.2.1 i).up l, k.2.2.2⟩
theorem v132643.up (h : v132643 m R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : v132643 m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, w399838.K.P.w377051 h.2.2.2.2.2 l⟩
theorem w618418.up (h : w618418 m R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : w618418 m R' := ⟨h.1.up l, fun I => (h.2 I).up l⟩
theorem w220291.up (h : w220291 m R x) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : w220291 m R' x := w763140 h l
theorem w413139.up {m' : T.w558391} {γ} (h : w413139 m R m' γ) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : w413139 m R' m' γ := fun j => (h j).up l
theorem w046264.up {T₀ : w534253} {m₀ : T₀.w558391} {L} (h : w046264 m R m₀ L) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : w046264 m R' m₀ L := ⟨h.1.trans l, fun a i => (h.2 a i).up l⟩
theorem w231743.up {α} {C : D'.v410370} (h : w231743 R o α C M m) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : w231743 R' o α C M m :=
  ⟨⟨w899648 h.sz.1 l, w899648 h.sz.2.1 l, w725504 h.sz.2.2.1 l, h.sz.2.2.2.1.up l, h.sz.2.2.2.2⟩, h.is,
    fun σ y y' u k => h.w083164 σ y y' u fun z t => k z (w838905 l t)⟩
theorem Z.up (h : Z S R o C M m) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : Z S R' o C M m := ⟨h.tow231743.up l, h.eq⟩
theorem Z.sd (h : Z S R o C M m) : w224615 D R := h.sz.1
theorem Z.v836415 (h : Z S R o C M m) : v080436 M R := h.sz.2.2.1
theorem Z.v388347 (h : Z S R o C M m) : w618418 m R := h.sz.2.2.2.1
theorem Z.w857745 (h : Z S R o C M m) : w231743 R o 1 (S.C D) M m := h.eq ▸ h.tow231743
theorem Z.w570199 (h : Z S R o C M m) : 0 < M ∧ 3 ∣ M ∧ Is o 1 C M m ∧ M ≤ R ∧ D.n ≤ R := ⟨h.v836415.1, h.v836415.2.1, h.is, h.v836415.2.2, h.sd.2.1.1⟩
theorem w470272.up (h : w470272 R C y 𝔱) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : w470272 R' C y 𝔱 := ⟨⟨w270510 h.1.1 l, w978375 h.1.2 l⟩, w978375 h.2 l⟩
theorem v699124.up (h : v699124 R y o m M r) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : v699124 R' y o m M r := w978375 h l
theorem w220291.v599770 (h : w220291 m R x) (i : m.κ) : w123946 R (T.ev x (m.z i)) := h (i, ())
theorem w220291.v376620 (h : ∀ i, w123946 R (T.ev x (m.z i))) : w220291 m R x := fun j => h j.1
theorem w220291.v343061 (h : w220291 m R x) : m.v542217 w340002 x := fun i => w476998 (h.v599770 i)
theorem w220291.w091031 (h : w220291 m R x) (l : R ≤ b := by first | with_reducible exact le_rfl | omega) : m.v542217 (w976467 b) x := fun i => w355405 (h.v599770 i) l
theorem w220291.v749107 (h : w220291 m R x) : Ab R fun _ V => m.w300491 V x := by
  obtain ⟨c, hc, n⟩ := ((m.w715738 _).1 ⟨x, rfl⟩).1
  refine fun p hp t V v => ⟨fun i => w152416 (h.v599770 i) p hp t V v, c, hc, ?_⟩
  simp only [w558391.v454453, Finsupp.prod, map_prod, map_pow]
  exact Finset.prod_eq_one fun i q => by rw [w428288 (h.v599770 i) (n i q) p hp t V v, one_pow]
theorem w415626.w731930 (w845117 : w415626 F S) (e : C = S.C D) (s : w224615 D R) (l : v080436 M R) : ∃ (T : w534253) (o : w057085 T D) (m : T.w558391), Z S (F R) o C M m :=
  let ⟨T, o, m, z, _⟩ := w845117 D M R s l; ⟨T, o, m, e ▸ z⟩
theorem w481760.at (w249014 : w481760 F S) (e : C = S.C D) (s : w224615 D R) (l : v080436 M R) (cm : D.w296332 y) (k : w436018 ℝ R y) (σ : ℂ ≃+* ℂ)
    (h : ∀ a ∈ w976467 (F R), σ a = a) : σ (C.ζ 3) = C.ζ 3 ∧ (∃ u, C.w180751 σ y y u) ∧ ∀ u, C.w180751 σ y y u → w217210 M (u M) 1 :=
  e ▸ w249014 D y M R s l cm k σ h
theorem w262743 {q : ℚ} (h : w123946 R q) : ((R.factorial : ℚ) * q).den = 1 := by
  obtain ⟨k, e⟩ := Nat.dvd_factorial q.den_pos ((w399838.K.v783589.w085240 R _ (w718058 h)).2.2.2.2.2.2 q rfl).1
  rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
theorem w453312 (g : w265480 F) {α d} (s : w224615 D R) (q : w599178 R α) (h : w940399 D D d α) : w940399 D D (F R).factorial α :=
  ⟨Nat.factorial_pos _, h.2.1, h.2.2.imp fun β k => ⟨k.1, k.2.1, k.2.2.1, fun i j => ⟨w262743 (w758391 (q i j) (g.m768693 R)),
    w262743 (g.w543616 q k.2.1 ((Fintype.card_fin _).trans_le s.2.1.1) s.1 j i)⟩⟩⟩

end w399838.M
