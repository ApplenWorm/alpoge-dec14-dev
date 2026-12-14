module
public import Q.M97701
public import Q.M56470
public import Q.M90070

@[expose] public section

noncomputable section
namespace w548559
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

namespace w647649

theorem w365507 {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (f : B →+* C) (g : A →+* B)
    (x : WittVector p A) : WittVector.map f (WittVector.map g x) = WittVector.map (f.comp g) x := by
  ext j; simp [WittVector.map_coeff]
theorem w381806 {A : Type*} [CommRing A] (f : A →+* A) (hf : ∀ x, f x = x) (x : WittVector p A) :
    WittVector.map f x = x := by
  ext j; simp [WittVector.map_coeff, hf]
theorem w568395 (i : Fin n) (P : MvPolynomial (V n) k) : (shift p k i P).coeff 0 = P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    show ((shift p k i) (algebraMap k _ c)).coeff 0 = algebraMap k _ c
    rw [AlgHom.commutes, Polynomial.algebraMap_apply, Polynomial.coeff_C_zero]
  | add P Q hP hQ => rw [map_add, Polynomial.coeff_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, Polynomial.mul_coeff_zero, hP]
    congr 1
    rw [show shift p k i (X v) = _ from w695311 _ v]
    split_ifs
    · rw [Polynomial.coeff_zero_eq_eval_zero, w613796.w020149]; simp [w317477]
    · simp [w317477, WittVector.map_coeff]
end w647649

theorem w976085 (z : Fin n → WittVector p k) (P : MvPolynomial (V n) k) :
    constantCoeff (trans z P) = ev k z P := by
  have hu : ∀ i, WittVector.map (constantCoeff : MvPolynomial (V n) k →+* k)
      (w317477 p k i) = 0 := by
    intro i; ext j; simp [w317477, WittVector.map_coeff]
  have hc : ∀ i, WittVector.map (constantCoeff : MvPolynomial (V n) k →+* k)
      (w220534 p k (MvPolynomial (V n) k) (z i)) = z i := by
    intro i
    rw [w548559.w220534, w647649.w365507]
    exact w647649.w381806 _ (fun x => by simp) _
  have key : (constantCoeff : MvPolynomial (V n) k →+* k).comp
      (trans z : MvPolynomial (V n) k →+* MvPolynomial (V n) k) =
      (ev k z : MvPolynomial (V n) k →+* k) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      show constantCoeff (trans z (C c)) = ev k z (C c)
      simp [MvPolynomial.algHom_C]
    · intro v
      show constantCoeff (trans z (X v)) = ev k z (X v)
      simp only [w548559.trans, w695311]
      rw [← WittVector.map_coeff (constantCoeff : MvPolynomial (V n) k →+* k), map_add, hu, hc,
        add_zero]
  exact DFunLike.congr_fun key P
theorem w986792 (z : Fin n → WittVector p k) : w469112 (fun i => shift p k i) (trans z) := by
  intro i P a
  show trans z ((shift p k i P).coeff a) = (shift p k i (trans z P)).coeff a
  have w167635 : ∀ i', WittVector.map
      ((Polynomial.mapAlgHom (trans z) :
          (MvPolynomial (V n) k)[X] →ₐ[k] (MvPolynomial (V n) k)[X]) :
        (MvPolynomial (V n) k)[X] →+* (MvPolynomial (V n) k)[X])
      (WittVector.map Polynomial.C (w317477 p k i') +
        if i' = i then WittVector.teichmuller p Polynomial.X else 0) =
      WittVector.map (shift p k i : MvPolynomial (V n) k →+* (MvPolynomial (V n) k)[X])
        (w220534 p k _ (z i') + w317477 p k i') := by
    intro i'
    have h1 : ((Polynomial.mapAlgHom (trans z) : (MvPolynomial (V n) k)[X] →ₐ[k]
        (MvPolynomial (V n) k)[X]) : (MvPolynomial (V n) k)[X] →+* (MvPolynomial (V n) k)[X]).comp
        Polynomial.C =
        Polynomial.C.comp (trans z : MvPolynomial (V n) k →+* MvPolynomial (V n) k) :=
      RingHom.ext fun x => by simp [Polynomial.coe_mapAlgHom]
    have h2 : (Polynomial.C : MvPolynomial (V n) k →+* (MvPolynomial (V n) k)[X]).comp
        (algebraMap k (MvPolynomial (V n) k)) = algebraMap k (MvPolynomial (V n) k)[X] :=
      RingHom.ext fun c => (Polynomial.algebraMap_apply c).symm
    have hT : WittVector.map (trans z : MvPolynomial (V n) k →+* MvPolynomial (V n) k)
        (w317477 p k i') = w220534 p k _ (z i') + w317477 p k i' := w732962 _ i'
    have hS : WittVector.map (shift p k i : MvPolynomial (V n) k →+* (MvPolynomial (V n) k)[X])
        (w317477 p k i') = WittVector.map Polynomial.C (w317477 p k i') +
          (if i' = i then WittVector.teichmuller p Polynomial.X else 0) := w732962 _ i'
    have hd : WittVector.map ((Polynomial.mapAlgHom (trans z) : (MvPolynomial (V n) k)[X] →ₐ[k]
        (MvPolynomial (V n) k)[X]) : (MvPolynomial (V n) k)[X] →+* (MvPolynomial (V n) k)[X])
        (if i' = i then WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
          else 0) =
        if i' = i then WittVector.teichmuller p Polynomial.X else 0 := by
      split_ifs
      · rw [WittVector.map_teichmuller]; simp [Polynomial.coe_mapAlgHom]
      · exact map_zero _
    rw [map_add, map_add, w285209, hS, hd, w647649.w365507, h1, ← w647649.w365507, hT, map_add,
      w548559.w220534, w548559.w220534, w647649.w365507, h2, add_assoc]
  have key : Polynomial.mapAlgHom (trans z) (shift p k i P) = shift p k i (trans z P) := by
    unfold w548559.shift w548559.trans
    rw [w968919, w968919]
    exact congrArg (fun Z => ev k Z P) (funext w167635)
  rw [← key, Polynomial.coe_mapAlgHom, Polynomial.coeff_map]
  rfl
theorem w965998 (z : Fin n → WittVector p k) : w279396 w184331 (trans z) := by
  rintro ⟨i, j⟩
  have hc : ∀ l, (w220534 p k (MvPolynomial (V n) k) (z i)).coeff l ∈
      supported k {u : V n | w184331 u < w184331 (i, j)} := by
    intro l; rw [w548559.w220534, WittVector.map_coeff]; exact Subalgebra.algebraMap_mem _ _
  have hu : ∀ l < j, (w317477 p k i).coeff l ∈ supported k {u : V n | w184331 u < w184331 (i, j)} := by
    intro l hl
    simp only [w317477, WittVector.coeff_mk]
    apply X_mem_supported.2
    show w184331 (i, l) < w184331 (i, j)
    have := i.pos
    simp only [w184331]; nlinarith
  have key := w625388 (supported k {u : V n | w184331 u < w184331 (i, j)}).toSubring j
    (fun l _ => hc l) hu
  have h := add_mem key (hc j)
  rw [sub_right_comm, sub_add_cancel] at h
  simpa [w548559.trans, w695311, w317477] using h
namespace w647649

theorem w132420 (i : Fin n) (v : V n) : shift p k i (X v) =
    (WittVector.map Polynomial.C (w317477 p k v.1) +
      if v.1 = i then WittVector.teichmuller p Polynomial.X else 0).coeff v.2 := by
  exact w695311 _ v
theorem w632906 (i : Fin n) (j : ℕ) :
    (WittVector.map Polynomial.C (w317477 p k i)).coeff j = Polynomial.C (X (i, j)) := by
  simp [w317477, WittVector.map_coeff]
theorem w311809 (s : Set (V n)) (l a : ℕ) :
    ((WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l).coeff a ∈
      supported k s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [WittVector.teichmuller_coeff_zero, Polynomial.coeff_X]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hl]; simp
private theorem v688780 {s : Set (V n)} {f : (MvPolynomial (V n) k)[X]} :
    f ∈ (Polynomial.mapRingHom (supported k s).toSubring.subtype).range ↔
      ∀ a, f.coeff a ∈ supported k s := by
  constructor
  · rintro ⟨g, rfl⟩ a
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    exact (g.coeff a).2
  · intro h
    obtain ⟨g, hg⟩ := (Polynomial.lifts_iff_coeff_lifts (f := (supported k s).toSubring.subtype)
      f).2 fun a => ⟨⟨_, h a⟩, rfl⟩
    exact ⟨g, hg⟩
theorem v928440 (i : Fin n) (v : V n) (a : ℕ) :
    (shift p k i (X v)).coeff a ∈ supported k {u | w184331 u ≤ w184331 v} := by
  have hx : ∀ l ≤ v.2, (WittVector.map Polynomial.C (w317477 p k v.1)).coeff l ∈
      (Polynomial.mapRingHom (supported k {u : V n | w184331 u ≤ w184331 v}).toSubring.subtype).range := by
    intro l hl
    rw [v688780, w632906]
    intro b
    rw [Polynomial.coeff_C]
    split_ifs
    · apply X_mem_supported.2
      show w184331 (v.1, l) ≤ w184331 v
      simp only [w184331]; gcongr
    · exact zero_mem _
  have hy : ∀ l, (if v.1 = i then
      WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X]) else 0).coeff l ∈
      (Polynomial.mapRingHom (supported k {u : V n | w184331 u ≤ w184331 v}).toSubring.subtype).range := by
    intro l; rw [v688780]; intro b
    split_ifs
    · exact w311809 _ l b
    · simp
  have h := add_mem (w625388 _ v.2 (fun l hl => hx l hl.le) (fun l _ => hy l))
    (add_mem (hx v.2 le_rfl) (hy v.2))
  rw [sub_sub, sub_add_cancel] at h
  rw [w132420]
  exact v688780.1 h a
end w647649

namespace w647649

def w011382 (σ : Type*) (w : σ → ℕ) : w560912 (MvPolynomial σ k)[X] where
  F x := { carrier := {G | ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x}
           zero_mem' := fun a c hc => by simp at hc
           add_mem' := fun {G H} hG hH a c hc => by
             classical
             rw [Polynomial.coeff_add] at hc
             rcases Finset.mem_union.mp (support_add hc) with h | h
             exacts [hG a c h, hH a c h]
           neg_mem' := fun {G} hG a c hc => hG a c (by simpa using hc) }
  one := by
    intro a c hc
    rw [Polynomial.coeff_one] at hc
    split_ifs at hc with h
    · subst h; rw [← C_1] at hc; rw [w204929.w431434 hc]; simp
    · simp at hc
  mul := by
    intro x y G H hG hH a c hc
    classical
    rw [Polynomial.coeff_mul] at hc
    obtain ⟨⟨b, d⟩, w700477, hc'⟩ := Finset.mem_biUnion.mp (support_sum hc)
    obtain ⟨c1, h1, c2, h2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hc')
    have hbd' : b + d = a := by simpa using w700477
    have e1 := hG b c1 h1
    have e2 := hH d c2 h2
    rw [← e1, ← e2, map_add, ← hbd']; push_cast; ring

theorem w286254 {σ : Type*} {w : σ → ℕ} {x : ℤ} {G : (MvPolynomial σ k)[X]} :
    G ∈ (w011382 σ w).F x ↔ ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x :=
  Iff.rfl
theorem hom (i : Fin n) (v : V n) (a : ℕ) :
    ∀ c ∈ ((shift p k i (X v)).coeff a).support, Finsupp.weight (w765952 p) c + a = w765952 p v := by
  intro c hc
  have hW : w265716 (w011382 (k := k) (V n) (w765952 p)) 1 v.2
      (WittVector.map Polynomial.C (w317477 p k v.1) +
        if v.1 = i then WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
        else 0) := by
    refine w265716.add ?_ ?_
    · intro j _
      rw [w632906, w286254]
      intro b c' hc'
      rw [Polynomial.coeff_C] at hc'
      split_ifs at hc' with hb
      · rw [w204929.w817471 hc', w204929.w043993, hb]; simp [w765952]
      · simp at hc'
    · split_ifs
      · refine w265716.w742607 ?_
        rw [w286254]; intro b c' hc'
        rw [Polynomial.coeff_X] at hc'
        split_ifs at hc' with hb
        · rw [← C_1] at hc'; rw [w204929.w431434 hc', ← hb]; simp
        · simp at hc'
      · exact w265716.v665726
  have h := w286254.1 (hW v.2 le_rfl) a c (by rw [w132420] at hc; exact hc)
  have h' : ((Finsupp.weight (w765952 p) c + a : ℕ) : ℤ) = ((w765952 p v : ℕ) : ℤ) := by
    rw [h]; simp [w765952]
  exact_mod_cast h'
def w107538 (i : Fin n) : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k) where
  toFun P := (shift p k i P).coeff 1
  map_add' P Q := by simp
  map_smul' c P := by simp
  map_one_eq_zero' := by simp [Polynomial.coeff_one]
  leibniz' P Q := by
    show (shift p k i (P * Q)).coeff 1 = P • (shift p k i Q).coeff 1 + Q • (shift p k i P).coeff 1
    rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [w568395, smul_eq_mul]
    ring

theorem w672132 (i : Fin n) (P : MvPolynomial (V n) k) :
    w107538 (p := p) i P = (shift p k i P).coeff 1 := rfl
end w647649

theorem w330366 [CharP k p] [PerfectRing k p] :
    w633124 (w765952 p) (w184331 (n := n)) (fun i => shift p k i) := by
  refine ⟨fun v => pow_pos (Fact.out : Nat.Prime p).pos _, ?_,
    w647649.w568395,
    w647649.hom, w647649.v928440, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [w184331] at h
    have ha := a.isLt
    have hc := c.isLt
    have w700477 : b = d := by
      rcases lt_trichotomy b d with w700477 | w700477 | w700477
      · exfalso; have : (b + 1) * n ≤ d * n := Nat.mul_le_mul_right _ w700477; nlinarith
      · exact w700477
      · exfalso; have : (d + 1) * n ≤ b * n := Nat.mul_le_mul_right _ w700477; nlinarith
    subst w700477
    exact Prod.ext (Fin.ext (Nat.add_left_cancel h)) rfl
  · intro F hF
    by_contra w264725
    push_neg at w264725
    refine w386705 (p := p) (fun v => ?_) hF
    refine w521432 v.1 (w647649.w107538 (p := p) v.1) ?_ ?_ ?_
      (by rw [w647649.w672132]; exact w264725 v.1) v.2
    · intro u hu
      simp [w647649.w672132, w647649.w132420, hu, w647649.w632906]
    · simp [w647649.w672132, w647649.w132420, w647649.w632906,
        WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero]
    · intro j hj
      have := w884104 (p := p) (w317477 p k v.1) j hj
      simpa [w647649.w672132, w647649.w132420, w317477] using this
end w548559
