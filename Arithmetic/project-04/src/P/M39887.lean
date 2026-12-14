module
public import P.M17682
public import P.M39986
public import P.M67256

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w458571
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {A : Type} [CommRing A]

def v958399 (l : ι) (k : ℕ) (h : k < dep l) : v973332 dep := ⟨(l, k), h⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w588342 (l : ι) {k : ℕ} (h : k < dep l) : (w317477 p dep A l).coeff k = X (v958399 l k h) := dite_eq_left h

omit [Fintype ι] [DecidableEq ι] in
theorem w330876 {α : Type} (s : Finset α) {T : α → v129527 A dep} (h : ∀ i ∈ s, w190906 p (T i)) :
    w190906 p (∏ i ∈ s, T i) where
  zero := by
    rw [map_prod]
    exact Finset.prod_eq_one fun i hi => (h i hi).zero
  add S _ _ x y := by
    simp only [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => (h i hi).add S x y

omit [Fact p.Prime] in
theorem w621345 {n : ℕ} {ξ η : WittVector p A} (h : ∀ k < n, ξ.coeff k = η.coeff k) (ν : A) :
    w360443 c n ξ ν = w360443 c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

omit [Fintype ι] [DecidableEq ι] in
theorem w129107 (hp : (p : A) = 0) (l : ι) (i : ℕ) {k : ℕ} (hk : k < dep l) :
    (w300491.v254319 (fun _ => i) (w317477 p dep A) l).coeff k = X (v958399 l k hk) ^ p ^ i := by
  have hp' : (p : v129527 A dep) = 0 := by rw [← map_natCast (C : A →+* v129527 A dep), hp, map_zero]
  rw [w300491.v254319, w615741 hp', w588342 l hk]

omit [Fintype ι] [DecidableEq ι] in
theorem w340274 {S : Type} [CommRing S] [Algebra A S] (φ : v129527 A dep →ₐ[A] S) (l : ι) (i : ℕ) (ν : A) :
    φ (v236714 p dep c l i ν) = w360443 c (dep l)
      (WittVector.map (φ : v129527 A dep →+* S) (w300491.v254319 (fun _ => i) (w317477 p dep A) l)) (algebraMap A S ν) := by
  have := w401133 c (dep l) (φ : v129527 A dep →+* S) (w300491.v254319 (fun _ => i) (w317477 p dep A) l) (C ν)
  rw [RingHom.coe_coe, MvPolynomial.algHom_C] at this
  exact this

omit [Fintype ι] [DecidableEq ι] in
theorem w299789 (hp : (p : A) = 0) (z : ι → ℤ) (l : ι) (i : ℕ) (ν : A) :
    ev A dep (w664217 p A z) (v236714 p dep c l i ν) = w360443 c (dep l) (z l : WittVector p A) ν := by
  rw [w340274]
  refine w621345 (fun k hk => ?_) ν
  rw [WittVector.map_coeff, w129107 hp l i hk, RingHom.coe_coe, map_pow, w695311,
    ← w615741 hp]
  exact congrArg (·.coeff k) (w545170 (p := p) (S := A) (z l) i)

theorem w679714 {σ : Type} [DecidableEq σ] (v : σ) (e : ℕ) (Q : MvPolynomial σ A) :
    (aeval (fun u => if u = v then (Polynomial.X : Polynomial A) else 0) Q).coeff e =
      Q.coeff (Finsupp.single v e) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' h h' => simp [h, h']
  | monomial a r =>
    rw [aeval_monomial, coeff_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
    by_cases ha : ∃ u, u ≠ v ∧ a u ≠ 0
    · obtain ⟨u, hu, hau⟩ := ha
      have hz : (a.prod fun i k => (if i = v then (Polynomial.X : Polynomial A) else 0) ^ k) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hau) (by simp [hu, hau])
      rw [hz, ite_eq_right, Polynomial.coeff_zero, mul_zero]
      rintro rfl
      exact hau (Finsupp.single_eq_of_ne hu)
    · have hs : a = Finsupp.single v (a v) := by
        ext u
        by_cases hu : u = v
        · simp [hu]
        · rw [Finsupp.single_eq_of_ne hu]
          by_contra h
          exact ha ⟨u, hu, h⟩
      rw [hs, Finsupp.prod_single_index (by simp), ite_eq_left rfl, Polynomial.coeff_X_pow]
      simp [(Finsupp.single_injective v).eq_iff, eq_comm]

omit [Fintype ι] in
theorem w451731 (hc : w653020 p c) (hp : (p : A) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) (ν : A) :
    (v236714 p dep c l i ν).coeff (Finsupp.single (v958399 l 0 hl) (p ^ i)) = ν := by
  rw [← w679714, w340274, w609277 hc.zero hl]
  · rw [WittVector.map_coeff, w129107 hp l i hl, RingHom.coe_coe, map_pow (aeval _), aeval_X, ite_eq_left rfl,
      Polynomial.finsetSum_coeff, Finset.sum_eq_single 1]
    · simp [hc.one]
    · intro s _ hs
      have : p ^ i ≠ p ^ i * s := fun e => hs (Nat.eq_of_mul_eq_mul_left
        (Nat.pos_of_ne_zero (w549482 (p := p) i)) (e.symm.trans (mul_one _).symm))
      rw [Polynomial.algebraMap_eq, mul_pow, ← pow_mul, ← map_pow, ← map_pow, Polynomial.coeff_natCast_mul,
        Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_right this, zero_mul, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.one_lt_pow hl.ne' (Fact.out : p.Prime).one_lt)) h
  · intro k hk
    rw [WittVector.map_coeff]
    by_cases hk' : k < dep l
    · have : v958399 l k hk' ≠ v958399 l 0 hl := fun e => hk (congrArg (·.1.2) e)
      rw [w129107 hp l i hk', RingHom.coe_coe, map_pow, aeval_X, ite_eq_right this, zero_pow (w549482 i)]
    · have hp' : (p : v129527 A dep) = 0 := by rw [← map_natCast (C : A →+* v129527 A dep), hp, map_zero]
      have h0 : (w317477 p dep A l).coeff k =   0 := dite_eq_right hk'
      rw [w300491.v254319, w615741              hp', h0, zero_pow (w549482 i), map_zero]

omit [Fact p.Prime] [Fintype ι] in
theorem w466836 (I J : v174850 dep) : w731930 p (I + J) = w731930 p I + w731930 p J := funext fun _ => map_add _ _ _

omit [Fact p.Prime] [Fintype ι] in
theorem w279171 : w731930 p (0 : v174850 dep) = 0 := funext fun _ => map_zero _

omit [Fact p.Prime] [Fintype ι] in
theorem w122871 (v : v973332 dep) (e : ℕ) : w731930 p (Finsupp.single v e) = Pi.single v.1.1 (p ^ v.1.2 * e) := by
  funext l
  simp only [w731930, Finsupp.weight_single, Pi.single_apply, smul_eq_mul, eq_comm (a := l)]
  split_ifs <;> simp [mul_comm]

omit [Fact p.Prime] [Fintype ι] in
theorem w713386 {l : ι} (hl : 0 < dep l) (e : ℕ) : w731930 p (Finsupp.single (v958399 l 0 hl) e) = Pi.single l e := by
  simpa [v958399] using w122871 (p := p) (v958399 l 0 hl) e

omit [Fintype ι] in
theorem w493572 {I : v174850 dep} (hI : I ≠ 0) : w731930 p I ≠ 0 := by
  obtain ⟨v, w573381⟩ := Finsupp.ne_iff.1 hI
  intro h
  rw [← Finsupp.single_add_erase v I, w466836, w122871] at h
  have := congrFun h v.1.1
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, add_eq_zero, mul_eq_zero] at this
  exact this.1.elim (w549482 _) w573381

section w582376
variable {K W : Type} [CommRing K] [Algebra K A] [AddCommMonoid W] {F : w889322 K A W} {R R' : (ι → ℕ) → W → Prop}

omit [Fact p.Prime] [Fintype ι] in
theorem w015320 (hR : w038336 R) : w038336 fun I : v174850 dep => R (w731930 p I) :=
  ⟨by rw [w279171]; exact hR.zero, fun a b w w' h h' => by rw [w466836]; exact hR.add _ _ _ _ h h'⟩

theorem w732362 (hp : (p : A) = 0) (hR : w038336 R) {l : ι} {i : ℕ} {ν : A}
    (hν : ν ∈ F.G (R (Pi.single l (p ^ i)))) : F.v897839 (fun I => R (w731930 p I)) (v236714 p dep c l i ν) := by
  intro I
  by_cases hI : (v236714 p dep c l i ν).coeff I = 0
  · rw [hI]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := w922275 c hp l i ν I hI
  have := F.w510676 (F.v027533 hR hν s) z
  rwa [← Pi.single_smul, smul_eq_mul, mul_comm s, ← hs, ← hz] at this

theorem w857549 (hc : w653020 p c) (hp : (p : A) = 0) (hR : w038336 R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w')) {l l' : ι} (hl : 0 < dep l)
    (i : ℕ) {i' : ℕ} {ν : A} (hν : ν ∈ F.G (R (Pi.single l' (p ^ i')))) :
    (v236714 p dep c l' i' ν).coeff (Finsupp.single (v958399 l 0 hl) (p ^ i)) - (if l' = l ∧ i' = i then ν else 0) ∈
      F.G (R' (Pi.single l (p ^ i))) := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [w451731 hc hp, sub_self]
    exact zero_mem _
  rw [sub_zero]
  by_cases hI : (v236714 p dep c l' i' ν).coeff (Finsupp.single (v958399 l 0 hl) (p ^ i)) = 0
  · rw [hI]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := w922275 c hp l' i' ν _ hI
  rw [w713386] at hs
  have hll : l' = l := by
    by_contra w713276
    have := congrFun hs l
    rw [Pi.single_eq_same, Pi.single_eq_of_ne' w713276] at this
    exact w549482 i this
  subst hll
  have hi : p ^ i = p ^ i' * s := by simpa using congrFun hs l'
  have w713276 : ∀ n : ℕ, n ≠ 0 → (Pi.single l' n : ι → ℕ) ≠ 0 := fun n hn e => hn (by simpa using congrFun e l')
  obtain _ | _ | s := s
  · exact absurd hi (w549482 i)
  · refine absurd ⟨rfl, ?_⟩ h
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le (by simpa using hi)).symm
  · rw [hz, hi, pow_succ, mul_add, mul_one, Pi.single_add]
    refine F.w510676 (F.mul (fun w w' => hR' _ _ w w' (w713276 _ ?_) (w713276 _ (w549482 _))) ?_ hν) z
    · exact mul_ne_zero (w549482 _) s.succ_ne_zero
    · have := F.v027533 hR hν (s + 1)
      rwa [← Pi.single_smul, smul_eq_mul, mul_comm] at this

theorem w595270 (hc : w653020 p c) (hp : (p : A) = 0) (hR : w038336 R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w')) {α : Type} (s : Finset α)
    {L : α → ι} {e : α → ℕ} {ν : α → A} (hν : ∀ a ∈ s, ν a ∈ F.G (R (Pi.single (L a) (p ^ e a))))
    (hn : ∀ a ∈ s, ν a ^ p ^ dep (L a) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) :
    (∏ a ∈ s, v236714 p dep c (L a) (e a) (ν a)).coeff (Finsupp.single (v958399 l 0 hl) (p ^ i)) -
      ∑ a ∈ s, (if L a = l ∧ e a = i then ν a else 0) ∈ F.G (R' (Pi.single l (p ^ i))) := by
  have h1 := w889322.v897839.w259142 (P' := fun I => R' (w731930 p I)) (w015320 hR)
    (fun I J w w' hI w513829 h h' => by rw [w466836]; exact hR' _ _ _ _ (w493572 hI) (w493572 w513829) h h') s
    (fun a ha => w732362 (c := c) hp hR (hν a ha)) (fun a ha => (w103947 hc hp _ _ (hn a ha)).zero)
    (I := Finsupp.single (v958399 l 0 hl) (p ^ i)) (by simpa using w549482 (p := p) i)
  have h2 := Submodule.sum_mem _ fun a (ha : a ∈ s) => w857549 hc hp hR hR' hl i (hν a ha)
  rw [w713386] at h1
  rw [Finset.sum_sub_distrib] at h2
  simpa using add_mem h1 h2
end w582376

end w357961.w560388.w846893.w458571
