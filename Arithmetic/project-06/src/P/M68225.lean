module
public import P.M34581

public section

noncomputable section
namespace w439130.V.w618655.w798481
open w351061 NumberField Height MvPolynomial Module w439130.V.w618655

namespace w134627

def w681076 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem w957814 {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    w681076 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem w379076 {σ : Type} (P Q : MvPolynomial σ ℤ) : w681076 (P + Q) ≤ w681076 P + w681076 Q := by
  classical
  rw [w957814 (P + Q) _ support_add, w957814 P (P.support ∪ Q.support)
    Finset.subset_union_left, w957814 Q (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem w117407 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w681076 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w681076 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w681076]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w379076 _ _).trans (Nat.add_le_add_left ih _)

theorem w608056 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : w681076 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, w681076]
  · simp [w681076, support_monomial, hc]

theorem w981166 {σ : Type} (P : MvPolynomial σ ℤ) : w681076 (-P) = w681076 P := by
  simp [w681076, support_neg]

theorem w775949 {σ : Type} (P : MvPolynomial σ ℤ) (a : σ →₀ ℕ) : (P.coeff a).natAbs ≤ w681076 P := by
  by_cases ha : a ∈ P.support
  · exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha
  · simp [notMem_support_iff.mp ha]

theorem w556769 {σ τ : Type} (e : σ → τ) (P : MvPolynomial σ ℤ) : w681076 (rename e P) ≤ w681076 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (w117407 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, w608056]

theorem w585398 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_tsub (fun _ _ _ => Nat.zero_le _) |>.trans'
    (Finset.sum_le_sum fun j _ => by simp)

theorem w871417 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    w681076 (pderiv i P) ≤ P.totalDegree * w681076 P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (w117407 _ _).trans ?_
  rw [w681076, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, w608056, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree P i))


theorem w903527 {σ τ : Type} {g : ℕ} (e : σ → τ) {P : MvPolynomial σ ℤ} (h : v992012 g P) :
    v992012 g (rename e P) :=
  ⟨(totalDegree_rename_le e P).trans h.1, (w556769 e P).trans h.2⟩

theorem w954167 {σ : Type} {g : ℕ} (i : σ) {P : MvPolynomial σ ℤ} (h : v992012 g P) :
    v992012 (3 * g) (pderiv i P) := by
  refine ⟨(w585398 P i).trans (h.1.trans (by omega)), (w871417 P i).trans ?_⟩
  calc P.totalDegree * w681076 P ≤ 2 ^ g * 2 ^ g :=
        Nat.mul_le_mul (h.1.trans Nat.lt_two_pow_self.le) h.2
    _ ≤ 2 ^ (3 * g) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem w480969 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) : v992012 g (-P) :=
  ⟨(totalDegree_neg P).le.trans h.1, (w981166 P).le.trans h.2⟩


theorem w797177 {n D : ℕ} (H : MvPolynomial (Fin n) ℤ) (hD : H.totalDegree ≤ D) :
    H.support.card ≤ (D + 1) ^ n := by
  classical
  let f : (Fin n →₀ ℕ) → Fin n → Fin (D + 1) := fun a i => ⟨min (a i) D, by omega⟩
  have hf : Set.InjOn f H.support := by
    intro a ha b hb hab
    have ha' i : a i ≤ D := ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree H i)).trans hD
    have hb' i : b i ≤ D := ((monomial_le_degreeOf i hb).trans (degreeOf_le_totalDegree H i)).trans hD
    ext i
    have := congrArg (fun u => (u i : ℕ)) hab
    simp only [f, min_eq_left (ha' i), min_eq_left (hb' i)] at this
    exact this
  calc H.support.card ≤ (Finset.univ : Finset (Fin n → Fin (D + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hf
    _ = (D + 1) ^ n := by simp

theorem w010845 {n D : ℕ} (H : MvPolynomial (Fin n) ℤ) (w795580 : H.totalDegree ≤ D)
    (hcoeff : ∀ a, (H.coeff a).natAbs ≤ D) : w681076 H ≤ (D + 1) ^ (n + 1) := by
  calc w681076 H ≤ H.support.card • D := Finset.sum_le_card_nsmul _ _ _ fun a _ => hcoeff a
    _ ≤ (D + 1) ^ n * (D + 1) := by rw [smul_eq_mul]; exact Nat.mul_le_mul (w797177 H w795580) (by omega)
    _ = (D + 1) ^ (n + 1) := (pow_succ _ _).symm

theorem w173930 {ι : Type} (β : ι → Unit) (m : ι →₀ ℕ) :
    Finsupp.weight (fun l => (Pi.single (β l) 1 : Unit → ℕ)) m = fun _ => Finsupp.weight 1 m := by
  funext u
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [Subsingleton.elim (β l) u]

theorem w004514 {ι : Type} (β : ι → Unit) (P : MvPolynomial ι ℤ) (k : Unit → ℕ) :
    P.IsWeightedHomogeneous (fun l => (Pi.single (β l) 1 : Unit → ℕ)) k ↔ P.IsHomogeneous (k ()) := by
  constructor
  · intro h m hm
    have := congrFun ((w173930 β m).symm.trans (h hm)) ()
    simpa using this
  · intro h m hm
    rw [w173930]
    funext u
    exact (h hm).trans (by rw [Subsingleton.elim u ()])

theorem w914967 {G : ℕ → ℕ} (hG : w767388 G) (x : ℕ) : (x + 2) ^ 2 ≤ G x :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 x)

theorem w453411 {G : ℕ → ℕ} (hG : w767388 G) (x : ℕ) : x ≤ G x :=
  le_trans (by nlinarith) (w914967 hG x)

theorem w390778 {G : ℕ → ℕ} (hG : w767388 G) (x : ℕ) : 2 ^ x ≤ G x :=
  (Nat.pow_le_pow_left (by omega) x).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 x))

theorem w220548 {G : ℕ → ℕ} (hG : w767388 G) {k m : ℕ} (h : k ≤ m) (b : ℕ) : G^[k] b ≤ G^[m] b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun x => w453411 hG x) j _

theorem w230112 {G : ℕ → ℕ} (hG : w767388 G) (g d : ℕ) :
    2 * G (2 ^ g + d) + 2 * G (3 * g) * d ≤ G^[99] (g + d) := by
  set b := g + d with hb
  set y := G (G b) with hy
  have h1 : 2 ^ g + d ≤ G b := by
    have h2g : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    have hd : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    calc 2 ^ g + d ≤ 2 ^ g * (d + 1) := by nlinarith
      _ ≤ 2 ^ g * 2 ^ d := Nat.mul_le_mul_left _ hd
      _ = 2 ^ b := by rw [hb, pow_add]
      _ ≤ G b := w390778 hG b
  have h2 : 3 * g ≤ G b := le_trans (by nlinarith) (w914967 hG b)
  have hy1 : G (2 ^ g + d) ≤ y := hG.1 h1
  have hy2 : G (3 * g) ≤ y := hG.1 h2
  have hyb : 2 * b + 2 ≤ y :=
    (le_trans (by nlinarith) (w914967 hG b)).trans (w453411 hG (G b))
  have hdb : d ≤ b := by omega
  calc 2 * G (2 ^ g + d) + 2 * G (3 * g) * d ≤ 2 * y + 2 * y * b := by gcongr
    _ = y * (2 * b + 2) := by ring
    _ ≤ y * y := Nat.mul_le_mul_left _ hyb
    _ ≤ G y := le_trans (by nlinarith) (w914967 hG y)
    _ = G^[3] b := rfl
    _ ≤ G^[99] b := w220548 hG (by norm_num) b

theorem w986450 {G : ℕ → ℕ} (hG : w767388 G) {g n : ℕ} (hn : n + 1 ≤ g) :
    G (2 ^ g) ≤ G^[99] g ∧ (G (2 ^ g) + 1) ^ (n + 1) ≤ 2 ^ G^[99] g := by
  set z := G (G g) with hz
  have hD : G (2 ^ g) ≤ z := hG.1 (w390778 hG g)
  have w101753 : g ≤ z := (w453411 hG g).trans (w453411 hG (G g))
  have hz3 : z * z ≤ G^[99] g :=
    calc z * z ≤ G z := le_trans (by nlinarith) (w914967 hG z)
      _ = G^[3] g := rfl
      _ ≤ G^[99] g := w220548 hG (by norm_num) g
  refine ⟨hD.trans (le_trans (by nlinarith) hz3), ?_⟩
  calc (G (2 ^ g) + 1) ^ (n + 1) ≤ (2 ^ G (2 ^ g)) ^ g :=
        (Nat.pow_le_pow_left Nat.lt_two_pow_self _).trans
          (Nat.pow_le_pow_right (Nat.one_le_two_pow) hn)
    _ = 2 ^ (G (2 ^ g) * g) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ G^[99] g := Nat.pow_le_pow_right (by norm_num) ((Nat.mul_le_mul hD w101753).trans hz3)

def v761929 {F : Type} [Field F] {n : ℕ} (w : Fin n → F) (s : Fin n) : Fin n ⊕ Unit → F :=
  Sum.elim (fun t => if s = t then 1 else 0) fun _ => w s

def w046266 {n : ℕ} (j : Fin n) (t : Fin n) : Fin n ⊕ Unit := if t = j then .inr () else .inl t

theorem w432209 {F : Type} [Field F] {n : ℕ} (w : Fin n → F) (j : Fin n) :
    (Matrix.of fun s t => v761929 w s (w046266 j t)).det = w j := by
  have : (Matrix.of fun s t => v761929 w s (w046266 j t)) = (1 : Matrix (Fin n) (Fin n) F).updateCol j w := by
    ext s t
    by_cases ht : t = j
    · subst ht; simp [v761929, w046266]
    · simp [v761929, w046266, ht, Matrix.one_apply]
  rw [this, ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

theorem w402217 {F : Type} [Field F] {n : ℕ} (w : Fin n → F) :
    (Matrix.of fun s t => v761929 w s (.inl t)).det = 1 := by
  have : (Matrix.of fun s t => v761929 w s (.inl t)) = 1 := by
    ext s t; simp [v761929, Matrix.one_apply]
  rw [this, Matrix.det_one]

end w134627

open w134627 in
theorem w422456 : w803928 := by
  intro G G' hL w092569 w214339 g n N Φ hN hhom w700477 w523213 F _ _ x hx hx0
  have hG := hL.1
  have hΦ : Φ ≠ 0 := by
    rintro rfl
    exact one_ne_zero (congrFun (w523213 (fun _ => 1) (by simp)) none)
  have w762611 : N ≤ g := (hhom.totalDegree hΦ).symm.le.trans w700477.1
  have hg2 : g < 2 ^ g := Nat.lt_two_pow_self
  let e : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (.inr ()) .inl
  have he : Function.Injective e := by
    rintro (_ | a) (_ | b) h <;> simp_all [e]
  let x' : Fin n ⊕ Unit → F := Sum.elim (x ∘ some) fun _ => x none
  have hxe : x' ∘ e = x := by funext o; cases o <;> rfl
  have w197245 : ∀ i, aeval x' (pderiv (e i) (rename e Φ)) = aeval x (pderiv i Φ) := by
    intro i; rw [pderiv_rename he, aeval_rename, hxe]
  set c := aeval x (pderiv none Φ) with hc
  let w : Fin n → F := fun s => -aeval x (pderiv (some s) Φ) / c
  let β : Fin n ⊕ Unit → Unit := fun _ => ()
  have w740289 : w313156.v721114 β (2 ^ g) (rename e Φ) :=
    ⟨⟨fun _ => N, (w004514 β _ _).2 (hhom.rename_isHomogeneous)⟩,
      (totalDegree_rename_le e Φ).trans (w700477.1.trans hg2.le),
      fun α => (w775949 _ α).trans ((w556769 e Φ).trans w700477.2)⟩
  have hcard : Fintype.card (Fin n ⊕ Unit) ≤ 2 ^ g := by simp; omega
  have w579418 : ∀ i : Unit, aeval x' ((fun _ => rename e Φ) i : MvPolynomial (Fin n ⊕ Unit) ℤ) = 0 := by
    intro _; rw [aeval_rename, hxe, hx]
  have w557112 : (Matrix.of fun i j : Unit => aeval x' (pderiv (.inr j) ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ))).det ≠ 0 := by
    rw [Matrix.det_unique]; exact (w197245 none).trans_ne hx0
  have hv1 : ∀ s t, v761929 w s (.inl t) = if s = t then 1 else 0 := fun _ _ => rfl
  have w291978 : ∀ s (i : Unit), ∑ l, v761929 w s l * aeval x' (pderiv l ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ)) = 0 := by
    intro s _
    rw [Fintype.sum_sum_type]
    simp only [v761929, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
    change aeval x' (pderiv (e (some s)) (rename e Φ)) + w s * aeval x' (pderiv (e none) (rename e Φ)) = 0
    rw [w197245, w197245, ← hc]
    simp only [w]
    field_simp
    ring
  rcases w214339 (2 ^ g) (Fin n) Unit Unit β (fun _ => rename e Φ) hcard (fun _ => w740289) F x' (v761929 w)
    w579418 w557112 hv1 w291978 with ⟨H, w152520, ⟨⟨k, hk⟩, w795580, hcoeff⟩, w708344⟩ | hP
  · left
    obtain ⟨h1, h2⟩ := w986450 hG (g := g) (n := n) (by omega)
    refine ⟨H, k (), w152520, (w004514 _ H k).1 hk,
      ⟨w795580.trans (h1.trans (hL.2 g)), ?_⟩, w708344⟩
    calc w681076 H ≤ (G (2 ^ g) + 1) ^ (n + 1) := w010845 H w795580 hcoeff
      _ ≤ 2 ^ G^[99] g := h2
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) (hL.2 g)
  · right
    have w831488 : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
      have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
      linarith [Real.log_nonneg this]
    let φ : Fin n ⊕ Unit → {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} :=
      Sum.elim (fun j => ⟨w046266 j, rfl⟩) fun _ => ⟨Sum.inl, rfl⟩
    let f : Fin n ⊕ Unit → MvPolynomial (Fin n ⊕ Unit) ℤ :=
      Sum.elim (fun j => pderiv (.inl j) (rename e Φ)) fun u => -pderiv (.inr u) (rename e Φ)
    have hfP : (fun k => aeval x' (f k)) = (-c) • ((fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
        (Matrix.of fun s t => v761929 w s (I.1 t)).det) ∘ φ) := by
      funext k
      rcases k with j | u
      · change aeval x' (pderiv (e (some j)) (rename e Φ)) = -c * (Matrix.of fun s t => v761929 w s (w046266 j t)).det
        rw [w197245, w432209]
        simp only [w]
        field_simp
      · change aeval x' (-pderiv (e none) (rename e Φ)) = -c * (Matrix.of fun s t => v761929 w s (.inl t)).det
        rw [map_neg, w197245, w402217, ← hc, mul_one]
    have w318921 : Fintype.card (Fin n ⊕ Unit) + Fintype.card (Fin n ⊕ Unit) + (N - 1) ≤ 3 * g := by simp; omega
    have hf : ∀ k, (f k).IsHomogeneous (N - 1) ∧ v992012 (3 * g) (f k) := by
      rintro (j | u)
      · exact ⟨(hhom.rename_isHomogeneous).pderiv, w954167 _ (w903527 e w700477)⟩
      · exact ⟨(hhom.rename_isHomogeneous).pderiv.neg, w480969 (w954167 _ (w903527 e w700477))⟩
    have hnz : ∀ y : Fin n ⊕ Unit → AlgebraicClosure ℚ, (∀ k, aeval y (f k) = 0) → y = 0 := by
      intro y hy
      have hz : ∀ i, aeval (y ∘ e) (pderiv i Φ) = 0 := by
        intro i
        rw [← aeval_rename, ← pderiv_rename he]
        rcases i with _ | j
        · simpa [f, e] using hy (.inr ())
        · exact hy (.inl j)
      have h0 := w523213 _ hz
      funext k
      rcases k with j | u
      · exact congrFun h0 (some j)
      · exact congrFun h0 none
    have w694793 := w092569 (3 * g) (N - 1) (Fin n ⊕ Unit) (Fin n ⊕ Unit) f w318921 hf hnz F x'
    rw [hfP, logHeight_smul_eq_logHeight _ (neg_ne_zero.2 hx0)] at w694793
    have w610328 := logHeight_comp_le φ fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
      (Matrix.of fun s t => v761929 w s (I.1 t)).det
    have w150941 : ∀ b, w313156.w485692 β x' b ≤ logHeight x' := fun b => logHeight_comp_le Subtype.val x'
    have w703883 : ∑ s : Fin n, w313156.w485692 β x' (β (.inl s)) ≤ n * logHeight x' :=
      calc _ ≤ ∑ _s : Fin n, logHeight x' := Finset.sum_le_sum fun s _ => w150941 _
        _ = n * logHeight x' := by simp
    have w182475 : ∑ b : Unit, w313156.w485692 β x' b ≤ logHeight x' := by simpa using w150941 ()
    have hh : 0 ≤ logHeight x' := logHeight_nonneg _
    have hε0 : (0 : ℝ) ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) := by positivity
    have hε : 1 / (((2 ^ g : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
      have : (1 : ℝ) ≤ ((2 ^ g : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have w812624 : 1 / (((2 ^ g : ℕ) : ℝ) + 1) * ∑ b : Unit, w313156.w485692 β x' b ≤ logHeight x' / 2 :=
      calc _ ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) * logHeight x' := mul_le_mul_of_nonneg_left w182475 hε0
        _ ≤ 1 / 2 * logHeight x' := mul_le_mul_of_nonneg_right hε hh
        _ = logHeight x' / 2 := by ring
    have w815254 : (n : ℝ) * logHeight x' + logHeight x' ≤ ((N - 1 : ℕ) : ℝ) * logHeight x' := by
      have : (n : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N - 1)
      nlinarith
    have w083233 := (w230112 hG g (finrank ℚ F)).trans (hL.2 (g + finrank ℚ F))
    have w688553 : 2 * (G (2 ^ g + finrank ℚ F) : ℝ) + 2 * (G (3 * g) : ℝ) * (finrank ℚ F : ℝ) ≤
        (G' (g + finrank ℚ F) : ℝ) := by exact_mod_cast w083233
    have hx' : logHeight x ≤ logHeight x' := hxe ▸ logHeight_comp_le e x'
    simp only [w300917] at hP ⊢
    have w137697 : logHeight x' ≤ 2 * (G (2 ^ g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) +
        2 * (G (3 * g) : ℝ) * (finrank ℚ F : ℝ) := by
      linarith
    have hB : 0 ≤ (G (3 * g) : ℝ) * (finrank ℚ F : ℝ) := by positivity
    nlinarith

end w439130.V.w618655.w798481
