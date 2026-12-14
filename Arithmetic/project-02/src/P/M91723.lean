module
public import P.M04861

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

namespace w641021
variable {k : Type} [Field k] {t : ℕ}

def w487240 (i : Fin t) : Fin (t + t + 1) := (Fin.castAdd t i).succ

def w522378 (i : Fin t) : Fin (t + t + 1) := (Fin.natAdd t i).succ

theorem w327419 (l : Fin (t + t + 1)) : l = 0 ∨ (∃ i, l = w487240 i) ∨ ∃ i, l = w522378 i := by
  induction l using Fin.cases with
  | zero => exact Or.inl rfl
  | succ j =>
    induction j using Fin.addCases with
    | left i => exact Or.inr (Or.inl ⟨i, rfl⟩)
    | right i => exact Or.inr (Or.inr ⟨i, rfl⟩)

@[simp] theorem w884591 (i : Fin t) : w487240 i ≠ 0 := Fin.succ_ne_zero _
@[simp] theorem w048061 (i : Fin t) : w522378 i ≠ 0 := Fin.succ_ne_zero _

theorem w903803 {α : Type} {f g : Fin (t + t + 1) → α} (h0 : f 0 = g 0) (hu : ∀ i, f (w487240 i) = g (w487240 i))
    (w573381 : ∀ i, f (w522378 i) = g (w522378 i)) : f = g := by
  funext l
  rcases w327419 l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  exacts [h0, hu i, w573381 i]

def v812463 {L : Type} [Field L] (w : Fin t → Lˣ) : Fin (t + t + 1) → L :=
  Fin.cons 1 (Fin.append (fun i => (w i : L)) fun i => ((w i)⁻¹ : Lˣ))

section coords
variable {L : Type} [Field L] (w : Fin t → Lˣ)
@[simp] theorem w568914 : v812463 w 0 = 1 := rfl
@[simp] theorem w160277 (i : Fin t) : v812463 w (w487240 i) = w i := by
  simp [v812463, w487240]
@[simp] theorem w784097 (i : Fin t) : v812463 w (w522378 i) = ((w i : L))⁻¹ := by
  simp only [v812463, w522378, Fin.cons_succ, Fin.append_right, Units.val_inv_eq_inv_val]
end coords

def swap : Fin (t + t + 1) → Fin (t + t + 1) :=
  Fin.cons (0 : Fin (t + t + 1)) (Fin.append (fun i => w522378 i) fun i => w487240 i : Fin (t + t) → Fin (t + t + 1))

@[simp] theorem w542974 : swap (0 : Fin (t + t + 1)) = 0 := rfl
@[simp] theorem w095073 (i : Fin t) : swap (w487240 i) = w522378 i := by simp [swap, w487240]
@[simp] theorem w420839 (i : Fin t) : swap (w522378 i) = w487240 i := by
  simp only [swap, w522378, Fin.cons_succ, Fin.append_right]

variable (k t)

def equations : Fin t → MvPolynomial (Fin (t + t + 1)) k :=
  fun i => X (w487240 i) * X (w522378 i) - X 0 ^ 2

theorem w216728 : v178736 (equations k t) := fun _ =>
  ⟨2, ((isHomogeneous_X k _).mul (isHomogeneous_X k _)).sub ((isHomogeneous_X k _).pow 2)⟩

def w095827 (b : Fin (t + t + 1)) : Finset (Fin (t + t + 1)) := if b = 0 then ∅ else Finset.univ

def coeff (a : Fin t) (b l : Fin (t + t + 1)) : MvPolynomial (Fin (t + t + 1)) k :=
  if l = w487240 a then (if b = 0 then X (w522378 a) else X b) else if l = 0 then -X b else 0

variable {k t}

theorem w362697 {b : Fin (t + t + 1)} : w095827 t b = ∅ ↔ b = 0 := by
  unfold w095827
  split_ifs with h
  · simp [h]
  · exact ⟨fun h' => absurd h' Finset.univ_nonempty.ne_empty, fun h' => absurd h' h⟩

theorem w632485 {L : Type} [Field L] {x : Fin (t + t + 1) → L} : w728480 (w095827 t) x ↔ x 0 ≠ 0 := by
  refine ⟨fun ⟨o, ho, h⟩ => ?_, fun h => ⟨0, w362697.2 rfl, h⟩⟩
  rwa [w362697.1 ho] at h

section values
variable {L : Type} [Field L] [Algebra k L] {x : Fin (t + t + 1) → L}

theorem w669876 (i : Fin t) :
    aeval x (equations k t i) = x (w487240 i) * x (w522378 i) - x 0 ^ 2 := by
  simp [equations]

theorem w957478 (hx : ∀ i, aeval x (equations k t i) = 0) (h0 : x 0 ≠ 0) (l : Fin (t + t + 1)) : x l ≠ 0 := by
  rcases w327419 l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact h0
  · intro h
    have := hx i
    rw [w669876, h, zero_mul, zero_sub, neg_eq_zero] at this
    exact h0 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · intro h
    have := hx i
    rw [w669876, h, mul_zero, zero_sub, neg_eq_zero] at this
    exact h0 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem w504432 (hx : ∀ i, aeval x (equations k t i) = 0) (h0 : x 0 ≠ 0) (a : Fin t) (b : Fin (t + t + 1))
    (hb : x b ≠ 0) (y : Fin (t + t + 1) → L) :
    w398704 1 (coeff k t a b) (w095827 t b) b x y = y (w487240 a) / x (w487240 a) - y 0 / x 0 := by
  have hu := w957478 hx h0 (w487240 a)
  have he := hx a
  rw [w669876] at he
  have hu0 : (0 : Fin (t + t + 1)) ≠ w487240 a := (w884591 a).symm
  unfold w398704
  rw [Fintype.sum_eq_add (w487240 a) 0 (w884591 a) fun l hl => by simp [coeff, hl.1, hl.2]]
  by_cases w055743 : b = 0
  · subst w055743
    simp only [coeff, if_true, w095827, Finset.notMem_empty, if_false, hu0, aeval_X, map_neg]
    have w573381 : x (w522378 a) = x 0 ^ 2 / x (w487240 a) := by
      rw [eq_div_iff hu]
      linear_combination he
    rw [w573381]
    field_simp
    ring
  · simp only [coeff, w055743, hu0, if_true, if_false, w095827, Finset.mem_univ, aeval_X, map_neg]
    field_simp
    ring

end values

variable (k t) in
abbrev w382262 : w473788 (equations k t) where
  M := 1
  g := t
  c := coeff k t
  Λ := w095827 t
  homogeneous a b l := by
    unfold coeff
    split_ifs
    exacts [isHomogeneous_X k _, isHomogeneous_X k _, (isHomogeneous_X k _).neg, isHomogeneous_zero _ _ _]
  unit _ _ _ x hx hi _ _ l _ := w957478 hx (w632485.1 hi) l
  w049674 _ _ _ x hx hi a b hb := by
    have h0 := w632485.1 hi
    rw [w504432 hx h0 a b hb, div_self (w957478 hx h0 _), div_self h0, sub_self]
  glue _ _ _ x y hxy hi a b b' hb hb' := by
    have hx : ∀ i, aeval x (equations k t i) = 0 := fun i => (hxy.2 i).1
    have h0 := w632485.1 hi
    rw [w504432 hx h0 a b hb, w504432 hx h0 a b' hb']


section points
variable {L : Type} [Field L] [Algebra k L]

theorem w301749 (w : Fin t → Lˣ) (i : Fin t) : aeval (v812463 w) (equations k t i) = 0 := by
  simp [w669876]

theorem w009184 {x : Fin (t + t + 1) → L} (hx : ∀ i, aeval x (equations k t i) = 0) (h0 : x 0 = 1) :
    ∃ w : Fin t → Lˣ, x = v812463 w := by
  have w713276 := w957478 hx (by rw [h0]; exact one_ne_zero)
  refine ⟨fun i => Units.mk0 _ (w713276 (w487240 i)), w903803 (by simp [h0]) (fun i => by simp) fun i => ?_⟩
  have := hx i
  rw [w669876, h0, one_pow, sub_eq_zero] at this
  rw [w784097, Units.val_mk0]
  exact eq_inv_of_mul_eq_one_right this

theorem w888630 : Function.Injective (v812463 (t := t) (L := L)) := fun w w' h =>
  funext fun i => Units.ext (by simpa using congrFun h (w487240 i))

theorem w958242 {o : Fin (t + t + 1)} {x : Fin (t + t + 1) → L} :
    (w382262 k t).w402805 o x ↔ o = 0 ∧ x 0 = 1 ∧ ∀ i, aeval x (equations k t i) = 0 := by
  refine ⟨fun ⟨ho, h1, h2⟩ => ?_, ?_⟩
  · obtain rfl := w362697.1 ho
    exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨w362697.2 rfl, h1, h2⟩

variable (k) in
theorem w742929 (w : Fin t → Lˣ) : ∃ P : (w382262 k t).v294081 L, P.v753664 (v812463 w) :=
  w473788.v294081.w345183 (w216728 k t) (w301749 w) (w632485.2 (by simp))

variable (k) in
def tov294081 (w : Fin t → Lˣ) : (w382262 k t).v294081 L := (w742929 k w).choose

variable (k) in
theorem w636379 (w : Fin t → Lˣ) : (tov294081 k w).v753664 (v812463 w) := (w742929 k w).choose_spec

theorem w918933 {P : (w382262 k t).v294081 L} {w : Fin t → Lˣ} {x : Fin (t + t + 1) → L}
    (hw : P.v753664 (v812463 w)) (hx : P.v753664 x) (h0 : x 0 = 1) : x = v812463 w := by
  obtain ⟨c, -, rfl⟩ := hw.w317189 hx
  have hc : c = 1 := by simpa using h0
  simp [hc]

variable (k) in
theorem w339135 : Function.Bijective (tov294081 k (t := t) (L := L)) := by
  refine ⟨fun w w' h => ?_, fun P => ?_⟩
  · have h' : (tov294081 k w).v753664 (v812463 w') := by rw [h]; exact w636379 k w'
    exact (w888630 (w918933 (w636379                      k w) h' (by simp))).symm
  · obtain ⟨o, x, hx, hP⟩ := w473788.v294081.w940428 (w216728 k t) P
    obtain ⟨rfl, h0, he⟩ := w958242.1 hx
    obtain ⟨w, rfl⟩ := w009184 he h0
    exact ⟨w, (w636379 k w).ext hP⟩

variable (k L) in
def w594519 : (w382262 k t).v294081 L ≃ Additive (Fin t → Lˣ) :=
  (Equiv.ofBijective _ (w339135 k)).symm.trans Additive.ofMul

theorem w881362 (w : Fin t → Lˣ) : (w594519 k L).symm (.ofMul w) = tov294081 k w := rfl

theorem w922182 (P : (w382262 k t).v294081 L) : P.v753664 (v812463 (Additive.toMul (w594519 k L P))) := by
  have h := w636379 k (Additive.toMul (w594519 k L P))
  rwa [← w881362, ofMul_toMul, Equiv.symm_apply_apply] at h

theorem w476296 {P : (w382262 k t).v294081 L} {w : Fin t → Lˣ} :
    w594519 k L P = .ofMul w ↔ P.v753664 (v812463 w) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [h] using w922182 P
  · rw [Equiv.apply_eq_iff_eq_symm_apply, w881362]
    exact ((w636379 k w).ext h).symm

variable (k L) in
def w228231 : AddCommGroup ((w382262 k t).v294081 L) := (w594519 k L).addCommGroup

theorem w253109 (w w' : Fin t → Lˣ) : (fun l => v812463 w l * v812463 w' (swap l)) = v812463 (w / w') :=
  w903803 (by simp) (fun i => by simp [div_eq_mul_inv]) fun i => by simp [div_eq_mul_inv, mul_comm]

theorem w765397 (w : Fin t → Lˣ) (a : Fin t) (D : Derivation k L L) :
    (w382262 k t).v080867 a 0 (v812463 w) D = (w a : L)⁻¹ * D (w a) := by
  have hu0 : (0 : Fin (t + t + 1)) ≠ w487240 a := (w884591 a).symm
  show ∑ l, aeval (v812463 w) (coeff k t a 0 l) * D (v812463 w l) = _
  rw [Fintype.sum_eq_add (w487240 a) 0 (w884591 a) fun l hl => by simp [coeff, hl.1, hl.2]]
  simp [coeff, hu0]

theorem v687924 (D : Derivation k L L) {p q : L} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p / q)⁻¹ * D (p / q) = p⁻¹ * D p - q⁻¹ * D q := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

end points

variable (k t) in
def w615989 (_ : Fin 1) (l : Fin (t + t + 1)) : MvPolynomial (Fin (t + t + 1) ⊕ Fin (t + t + 1)) k :=
  X (Sum.inl l) * X (Sum.inr (swap l))

variable (k t) in
def w591621 : (w382262 k t).w606158 where
  group L _ _ := w228231 k L
  n := 1
  law := w615989 k t
  complete L _ _ P Q x y hP hQ := by
    refine ⟨0, 0, ?_⟩
    simp only [w615989, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, w542974]
    exact mul_ne_zero (w632485.1 hP.v283658) (w632485.1 hQ.v283658)
  sound L _ _ P Q x y hP hQ j _ _ := by
    obtain ⟨c, hc, rfl⟩ := (w922182 P).w317189 hP
    obtain ⟨d, hd, rfl⟩ := (w922182 Q).w317189 hQ
    have h : (fun l => aeval (Sum.elim (c • v812463 (Additive.toMul (w594519 k L P)))
        (d • v812463 (Additive.toMul (w594519 k L Q)))) (w615989 k t j l)) =
        (c * d) • v812463 (Additive.toMul (w594519 k L P) / Additive.toMul (w594519 k L Q)) := by
      rw [← w253109]
      funext l
      simp only [w615989, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h]
    exact (w636379 k _).smul (mul_ne_zero hc hd)
  invariant L _ _ P Q x y z o o' w696705 hP hQ hz hx hy w100591 a D := by
    obtain ⟨rfl, hx0, -⟩ := w958242.1 hx
    obtain ⟨rfl, hy0, -⟩ := w958242.1 hy
    obtain ⟨rfl, w333658, -⟩ := w958242.1 w100591
    have hR : ((w228231 k L).sub P Q).v753664
        (v812463 (Additive.toMul (w594519 k L P) / Additive.toMul (w594519 k L Q))) := w636379 k _
    rw [w918933 (w922182 P) hP hx0, w918933 (w922182 Q) hQ hy0,
      w918933 hR hz w333658]
    rw [w765397, w765397, w765397]
    simp only [Pi.div_apply, Units.val_div_eq_div_val]
    exact v687924 D (Units.ne_zero _) (Units.ne_zero _)

theorem w506932 : (w382262 k t).v862333 := by
  intro L _ _ o x hx D hD l
  obtain ⟨rfl, h0, he⟩ := w958242.1 hx
  obtain ⟨w, rfl⟩ := w009184 he h0
  have hu : ∀ i, D (w i : L) = 0 := fun i => by
    have h := hD i
    rw [w765397] at h
    simpa using h
  rcases w327419 l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp
  · simp [hu]
  · simp [Derivation.leibniz_inv, hu]

theorem w266970 : (w382262 k t).v556251 := by
  intro L _ _ o x hx a D D'
  obtain ⟨rfl, h0, he⟩ := w958242.1 hx
  obtain ⟨w, rfl⟩ := w009184 he h0
  simp only [w765397, Derivation.leibniz, Derivation.leibniz_inv, Derivation.commutator_apply, smul_eq_mul]
  ring

end w641021

open w641021 in
theorem w714654 (k : Type) [Field k] (t : ℕ) :
    ∃ G : (w382262 k t).w606158, (w382262 k t).v862333 ∧ (w382262 k t).v556251 ∧
      ∀ (L : Type) [Field L] [Algebra k L], ∃ e : G.v294081 L ≃+ Additive (Fin t → Lˣ),
        ∀ P w, e P = .ofMul w ↔ P.v753664 (v812463 w) := by
  refine ⟨w591621 k t, w506932, w266970, fun L _ _ => ⟨{ w594519 k L with map_add' := ?_ },
    fun P w => w476296⟩⟩
  intro P Q
  exact (w594519 k L).apply_symm_apply _

end w387988.w430892
