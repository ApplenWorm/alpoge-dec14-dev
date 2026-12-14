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
  ext j; simp

theorem w381806 {A : Type*} [CommRing A] (f : A →+* A) (hf : ∀ x, f x = x) (x : WittVector p A) :
    WittVector.map f x = x := by
  ext j; simp [hf]

theorem w568395 (i : Fin n) (P : MvPolynomial (V n) k) : (shift p k i P).coeff 0 = P := by
  let φ : (MvPolynomial (V n) k)[X] →ₐ[k] MvPolynomial (V n) k :=
    (Polynomial.aeval (0 : MvPolynomial (V n) k)).restrictScalars k
  have h := w968919 φ (fun i' => WittVector.map Polynomial.C (w317477 p k i') +
    if i' = i then WittVector.teichmuller p Polynomial.X else 0) P
  have e : (fun i' => WittVector.map (φ : _ →+* _) (WittVector.map Polynomial.C (w317477 p k i') +
      if i' = i then WittVector.teichmuller p Polynomial.X else 0)) = w317477 p k := by
    funext i'
    rw [map_add, w365507, w381806]
    · split_ifs <;> simp [φ, WittVector.map_teichmuller]
    · intro x; simp [φ]
  rw [e, w323136] at h
  rw [Polynomial.coeff_zero_eq_eval_zero]
  refine Eq.trans ?_ h
  simp only [φ, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval]; rfl

end w647649

theorem w976085 (z : Fin n → WittVector p k) (P : MvPolynomial (V n) k) :
    constantCoeff (trans z P) = ev k z P := by
  let ψ : MvPolynomial (V n) k →ₐ[k] k := MvPolynomial.aeval (R := k) (fun _ : V n => (0 : k))
  have h := w968919 ψ (fun i => w220534 p k _ (z i) + w317477 p k i) P
  have e : (fun i => WittVector.map (ψ : MvPolynomial (V n) k →+* k)
      (w220534 p k _ (z i) + w317477 p k i)) = z := by
    funext i
    rw [map_add, w285209]
    have : WittVector.map (ψ : MvPolynomial (V n) k →+* k) (w317477 p k i) = 0 := by
      ext j; simp [w317477, ψ]
    rw [this, add_zero]
    exact w647649.w381806 _ (fun x => rfl) _
  rw [e] at h
  rw [← h, trans]
  simp [ψ]

theorem w986792 (z : Fin n → WittVector p k) : w469112 (fun i => shift p k i) (trans z) := by
  intro i P a
  have key : Polynomial.mapAlgHom (trans z) (shift p k i P) = shift p k i (trans z P) := by
    conv_lhs => rw [shift, w968919]
    conv_rhs => rw [trans, w968919]
    refine congrArg (fun z => ev k z P) ?_
    funext i'
    have h1 : WittVector.map ((Polynomial.mapAlgHom (trans z) : _ →ₐ[k] _) : _ →+* _)
        (WittVector.map Polynomial.C (w317477 p k i')) =
        WittVector.map Polynomial.C (w220534 p k _ (z i') + w317477 p k i') := by
      rw [w647649.w365507, ← w732962 (k := k) (fun i => w220534 p k _ (z i) + w317477 p k i) i',
        w647649.w365507]
      exact congrArg (fun f => WittVector.map f _) (RingHom.ext fun x => by simp; rfl)
    have h2 : WittVector.map ((shift p k i : _ →ₐ[k] _) : _ →+* _) (w317477 p k i') =
        WittVector.map Polynomial.C (w317477 p k i') +
          if i' = i then WittVector.teichmuller p Polynomial.X else 0 := by
      rw [shift, w732962]
    have h3 : WittVector.map Polynomial.C (w220534 p k (MvPolynomial (V n) k) (z i')) =
        w220534 p k (MvPolynomial (V n) k)[X] (z i') := by
      rw [w220534, w220534, w647649.w365507]; congr 1
    rw [map_add, map_add, h1, w285209, h2, map_add, h3]
    split_ifs
    · rw [WittVector.map_teichmuller]; simp; ring
    · simp
  have := congrArg (fun G => G.coeff a) key
  simpa [Polynomial.coeff_map] using this

theorem w965998 (z : Fin n → WittVector p k) : w279396 w184331 (trans z) := by
  rintro ⟨i, j⟩
  let A := (supported k {u : V n | w184331 u < w184331 ((i, j) : V n)}).toSubring
  have hlt : ∀ l < j, w184331 ((i, l) : V n) < w184331 ((i, j) : V n) := by
    intro l hl; have := i.isLt; simp only [w184331]; nlinarith
  have hc : ∀ l, (w220534 p k (MvPolynomial (V n) k) (z i)).coeff l ∈ A := fun l => by
    simp only [w220534, WittVector.map_coeff]; exact Subalgebra.algebraMap_mem _ _
  have hu : ∀ l < j, (w317477 p k i).coeff l ∈ A := fun l hl => by
    simp only [w317477, WittVector.coeff_mk]; exact (X_mem_supported).2 (hlt l hl)
  have w120650 := w625388 A j (fun l _ => hc l) hu
  have e : trans z (X ((i, j) : V n)) = (w220534 p k _ (z i) + w317477 p k i).coeff j := by
    simp [trans, w695311]
  rw [e]
  have hX : (w317477 p k i).coeff j = X (i, j) := by simp [w317477]
  have e2 : (w220534 p k _ (z i) + w317477 p k i).coeff j - X (i, j) =
      ((w220534 p k _ (z i) + w317477 p k i).coeff j - (w220534 p k _ (z i)).coeff j - (w317477 p k i).coeff j) +
        (w220534 p k _ (z i)).coeff j := by rw [hX]; ring
  rw [e2]; exact A.add_mem w120650 (hc j)

namespace w647649

theorem w132420 (i : Fin n) (v : V n) : shift p k i (X v) =
    (WittVector.map Polynomial.C (w317477 p k v.1) +
      if v.1 = i then WittVector.teichmuller p Polynomial.X else 0).coeff v.2 := by
  simp [shift, w695311]

theorem w632906 (i : Fin n) (j : ℕ) :
    (WittVector.map Polynomial.C (w317477 p k i)).coeff j = Polynomial.C (X (i, j)) := by
  simp [w317477]

theorem w311809 (s : Set (V n)) (l a : ℕ) :
    ((WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l).coeff a ∈
      supported k s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [WittVector.teichmuller_coeff_zero, Polynomial.coeff_X]
    split_ifs
    exacts [Subalgebra.one_mem _, Subalgebra.zero_mem _]
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hl]; simp

theorem v928440 (i : Fin n) (v : V n) (a : ℕ) :
    (shift p k i (X v)).coeff a ∈ supported k {u | w184331 u ≤ w184331 v} := by
  obtain ⟨i', j⟩ := v
  rw [w132420]
  by_cases h : i' = i
  · subst h
    simp only [if_true]
    let s : Set (V n) := {u | w184331 u < w184331 ((i', j) : V n)}
    let B := Polynomial.liftsRing ((supported k s).toSubring.subtype)
    have w108594 : ∀ G : (MvPolynomial (V n) k)[X], (∀ a, G.coeff a ∈ supported k s) → G ∈ B := by
      intro G hG
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts]
      intro a; exact ⟨⟨_, hG a⟩, rfl⟩
    have w140936 : ∀ G ∈ B, ∀ a, G.coeff a ∈ supported k s := by
      intro G hG a
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts] at hG
      obtain ⟨⟨x, hx⟩, e⟩ := hG a
      rw [← e]; exact hx
    have hlt : ∀ l < j, w184331 ((i', l) : V n) < w184331 ((i', j) : V n) := by
      intro l hl; have := i'.isLt; simp only [w184331]; nlinarith
    have ha : ∀ l < j, (WittVector.map Polynomial.C (w317477 p k i')).coeff l ∈ B := by
      intro l hl; apply w108594; intro a
      rw [w632906, Polynomial.coeff_C]
      split_ifs
      exacts [(X_mem_supported).2 (hlt l hl), Subalgebra.zero_mem _]
    have hb : ∀ l < j, (WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l ∈ B :=
      fun l _ => w108594 _ fun a => w311809 s l a
    have w120650 := w140936 _ (w625388 B j ha hb) a
    have hmono : supported k s ≤ supported k {u | w184331 u ≤ w184331 ((i', j) : V n)} :=
      supported_mono fun u (hu : w184331 u < _) => show w184331 u ≤ _ from le_of_lt hu
    set x := WittVector.map Polynomial.C (w317477 p k i')
    set y := WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
    have e : (x + y).coeff j = ((x + y).coeff j - x.coeff j - y.coeff j) + x.coeff j + y.coeff j := by
      ring
    rw [e, Polynomial.coeff_add, Polynomial.coeff_add]
    refine Subalgebra.add_mem _ (Subalgebra.add_mem _ (hmono (by simpa using w120650)) ?_)
      (w311809 _ j a)
    rw [w632906, Polynomial.coeff_C]
    split_ifs
    exacts [(X_mem_supported).2 (show w184331 _ ≤ w184331 _ from le_rfl), Subalgebra.zero_mem _]
  · simp only [h, if_false, add_zero, w632906, Polynomial.coeff_C]
    split_ifs
    exacts [(X_mem_supported).2 (show w184331 _ ≤ w184331 _ from le_rfl), Subalgebra.zero_mem _]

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
  let Φ := w011382 (k := k) (V n) (w765952 p)
  have hx : w265716 Φ 1 v.2 (WittVector.map Polynomial.C (w317477 p k v.1)) := by
    intro j _
    rw [w632906, w286254]
    intro a c hc
    rw [Polynomial.coeff_C] at hc
    split_ifs at hc with h
    · subst h; rw [w204929.w817471 hc, w204929.w043993]; simp [w765952]
    · simp at hc
  have hy : w265716 Φ 1 v.2 (if v.1 = i then WittVector.teichmuller p
      (Polynomial.X : (MvPolynomial (V n) k)[X]) else 0) := by
    split_ifs
    · apply w265716.w742607
      rw [w286254]
      intro a c hc
      rw [Polynomial.coeff_X] at hc
      split_ifs at hc with h
      · subst h; rw [← C_1] at hc; rw [w204929.w431434 hc]; simp
      · simp at hc
    · exact w265716.v665726
  have := (hx.add hy) v.2 le_rfl
  rw [← w132420, w286254] at this
  intro c hc
  have h := this a c hc
  simp only [one_mul] at h
  exact_mod_cast h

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
    w633124 (w765952 p) (w184331 (n := n)) (fun i => shift p k i) where
  w030100 v := pow_pos (Fact.out : p.Prime).pos _
  w165958 := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    change a * n + i = b * n + j at h
    have hi := i.isLt; have hj := j.isLt
    have h1 : a = b := by
      have : (a * n + i) / n = (b * n + j) / n := congrArg (· / n) h
      rwa [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add,
        Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add] at this
    subst h1
    have : (i : ℕ) = j := by omega
    exact Prod.ext (Fin.ext this) rfl
  zero i P := w647649.w568395 i P
  hom i v a := w647649.hom i v a
  supp i v a := w647649.v928440 i v a
  ker F hF := by
    by_contra w264725
    push Not at w264725
    apply w386705 (p := p) _ hF
    rintro ⟨i, j⟩
    refine w521432 i (w647649.w107538 (p := p) i) ?_ ?_ ?_ (w264725 i) j
    · intro v w573381
      rw [w647649.w672132, w647649.w132420]
      simp [w573381]
    · rw [w647649.w672132, w647649.w132420]
      simp [WittVector.add_coeff_zero]
    · intro j hj
      have h := w884104 (w317477 p k i) j hj
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [w647649.w672132, w647649.w132420]
      simp [w317477]

end w548559
