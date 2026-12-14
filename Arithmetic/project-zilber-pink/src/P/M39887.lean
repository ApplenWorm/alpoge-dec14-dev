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
theorem w588342 (l : ι) {k : ℕ} (h : k < dep l) : (w317477 p dep A l).coeff k = X (v958399 l k h) := by
  simp [w317477, v958399, h]

omit [Fintype ι] [DecidableEq ι] in
theorem w330876 {α : Type} (s : Finset α) {T : α → v129527 A dep} (h : ∀ i ∈ s, w190906 p (T i)) :
    w190906 p (∏ i ∈ s, T i) := by
  refine ⟨by rw [map_prod]; exact Finset.prod_eq_one fun i hi => (h i hi).zero, fun S _ _ x y => ?_⟩
  rw [map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi => (h i hi).add S x y

omit [Fact p.Prime] in
theorem w621345 {n : ℕ} {ξ η : WittVector p A} (h : ∀ k < n, ξ.coeff k = η.coeff k) (ν : A) :
    w360443 c n ξ ν = w360443 c n η ν := by
  unfold w360443; exact Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]

omit [Fintype ι] [DecidableEq ι] in
private theorem w086776 (hp : (p : A) = 0) : (p : v129527 A dep) = 0 := by
  simpa only [map_natCast, map_zero] using congrArg (C : A →+* v129527 A dep) hp

omit [Fintype ι] [DecidableEq ι] in
theorem w129107 (hp : (p : A) = 0) (l : ι) (i : ℕ) {k : ℕ} (hk : k < dep l) :
    (w300491.v254319 (fun _ => i) (w317477 p dep A) l).coeff k = X (v958399 l k hk) ^ p ^ i := by
  simp only [w300491.v254319]; rw [w615741 (w086776 hp), w588342 l hk]

omit [Fintype ι] [DecidableEq ι] in
theorem w340274 {S : Type} [CommRing S] [Algebra A S] (φ : v129527 A dep →ₐ[A] S) (l : ι) (i : ℕ)
    (ν : A) : φ (v236714 p dep c l i ν) = w360443 c (dep l)
      (WittVector.map (φ : v129527 A dep →+* S) (w300491.v254319 (fun _ => i) (w317477 p dep A) l))
      (algebraMap A S ν) := by
  unfold v236714; rw [← algHom_C φ ν]; exact w401133 c (dep l) (φ : v129527 A dep →+* S) _ (C ν)

omit [Fintype ι] [DecidableEq ι] in
theorem w299789 (hp : (p : A) = 0) (z : ι → ℤ) (l : ι) (i : ℕ) (ν : A) :
    ev A dep (w664217 p A z) (v236714 p dep c l i ν) = w360443 c (dep l) (z l : WittVector p A) ν := by
  rw [w340274, Algebra.algebraMap_self, RingHom.id_apply]
  refine w621345 (fun k hk => ?_) ν
  have hz := congrArg (·.coeff k) (w545170 (p := p) (S := A) (z l) i)
  simp only [w615741 hp] at hz
  rwa [WittVector.map_coeff, w129107 hp l i hk, RingHom.coe_coe, map_pow, w695311]

theorem w679714 {σ : Type} [DecidableEq σ] (v : σ) (e : ℕ) (Q : MvPolynomial σ A) :
    (aeval (fun u => if u = v then (Polynomial.X : Polynomial A) else 0) Q).coeff e =
      Q.coeff (Finsupp.single v e) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' h h' => simp [h, h']
  | monomial a r =>
    rw [aeval_monomial, coeff_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
    by_cases ha : ∀ u, u ≠ v → a u = 0
    · obtain ⟨n, rfl⟩ : ∃ n, a = Finsupp.single v n := ⟨a v, Finsupp.ext fun u => if hu : u = v
        then by rw [hu, Finsupp.single_eq_same] else by rw [ha u hu, Finsupp.single_eq_of_ne hu]⟩
      rw [Finsupp.prod_single_index (by simp), if_pos rfl, Polynomial.coeff_X_pow]
      simp only [(Finsupp.single_injective v).eq_iff, eq_comm (a := e)]; split_ifs <;> simp
    push_neg at ha; obtain ⟨u, hu, hau⟩ := ha
    have h0 : (a.prod fun w k => (if w = v then (Polynomial.X : Polynomial A) else 0) ^ k) = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hau)
        (by beta_reduce; rw [if_neg hu, zero_pow hau])
    rw [h0, Polynomial.coeff_zero, mul_zero,
      if_neg fun h => hau (by rw [h, Finsupp.single_eq_of_ne hu])]

omit [Fintype ι] in
theorem w451731 (hc : w653020 p c) (hp : (p : A) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ)
    (ν : A) : (v236714 p dep c l i ν).coeff (Finsupp.single (v958399 l 0 hl) (p ^ i)) = ν := by
  rw [← w679714, w340274, w609277 hc.zero hl]
  · rw [WittVector.map_coeff, w129107 hp l i hl, RingHom.coe_coe, map_pow (aeval _),
      aeval_X, if_pos rfl, pow_zero, pow_one, Polynomial.algebraMap_eq, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single 1]
    · rw [hc.one, Nat.cast_one, one_mul, pow_one, mul_comm, Polynomial.coeff_C_mul_X_pow,
        if_pos rfl]
    · refine fun s _ hs => ?_
      rw [mul_pow, ← pow_mul, ← Polynomial.C_pow, mul_comm (Polynomial.X ^ (p ^ i * s)),
        Polynomial.coeff_natCast_mul, Polynomial.coeff_C_mul_X_pow, if_neg fun h => hs ?_, mul_zero]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (w549482 i))
        (h.symm.trans (mul_one _).symm)
    · simp [Nat.one_lt_pow hl.ne' (Fact.out : p.Prime).one_lt]
  intro k hk; rw [WittVector.map_coeff]
  rcases lt_or_ge k (dep l) with hk' | hk'
  · rw [w129107 hp l i hk', RingHom.coe_coe, map_pow (aeval _), aeval_X,
      if_neg fun e => hk (congrArg (fun v : v973332 dep => v.1.2) e), zero_pow (w549482 i)]
  have h0 : (w317477 p dep A l).coeff k = 0 := by simp [w317477, not_lt.2 hk']
  simp only [w300491.v254319]
  rw [w615741 (w086776 hp), h0, zero_pow (w549482 i), map_zero]

omit [Fact p.Prime] [Fintype ι] in
theorem w466836 (I J : v174850 dep) : w731930 p (I + J) = w731930 p I + w731930 p J := funext fun l => by simp [w731930]

omit [Fact p.Prime] [Fintype ι] in
theorem w279171 : w731930 p (0 : v174850 dep) = 0 := funext fun l => by simp [w731930]

omit [Fact p.Prime] [Fintype ι] in
theorem w122871 (v : v973332 dep) (e : ℕ) :
    w731930 p (Finsupp.single v e) = Pi.single v.1.1 (p ^ v.1.2 * e) := by
  ext l; rw [w731930, Finsupp.weight_single, smul_eq_mul]
  by_cases h : v.1.1 = l
  · subst h; rw [if_pos rfl, Pi.single_eq_same, mul_comm]
  · rw [if_neg h, mul_zero, Pi.single_eq_of_ne' h]

omit [Fact p.Prime] [Fintype ι] in
theorem w713386 {l : ι} (hl : 0 < dep l) (e : ℕ) :
    w731930 p (Finsupp.single (v958399 l 0 hl) e) = Pi.single l e := by
  rw [w122871]; exact congrArg (Pi.single l) (by simp [v958399])

omit [Fintype ι] in
theorem w493572 {I : v174850 dep} (hI : I ≠ 0) : w731930 p I ≠ 0 := by
  obtain ⟨v, w573381⟩ := Finsupp.support_nonempty_iff.2 hI; intro h
  have key := congrFun (w466836 (p := p) (Finsupp.single v (I v)) (I.erase v)) v.1.1
  rw [Finsupp.single_add_erase, h, w122871, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at key
  exact Finsupp.mem_support_iff.1 w573381
    ((mul_eq_zero.1 (add_eq_zero.1 key.symm).1).resolve_left (w549482 _))

omit [Fintype ι] in
private theorem w992855 {l : ι} {n : ℕ} (hn : n ≠ 0) : (Pi.single l n : ι → ℕ) ≠ 0 :=
  fun e => hn (by simpa using congrFun e l)

section w582376
variable {K W : Type} [CommRing K] [Algebra K A] [AddCommMonoid W] {F : w889322 K A W}
  {R R' : (ι → ℕ) → W → Prop}

omit [Fact p.Prime] [Fintype ι] in
theorem w015320 (hR : w038336 R) : w038336 fun I : v174850 dep => R (w731930 p I) :=
  ⟨by simpa only [w279171] using hR.zero,
    fun a b w w' h h' => by simpa only [w466836] using hR.add _ _ _ _ h h'⟩

theorem w732362 (hp : (p : A) = 0) (hR : w038336 R) {l : ι} {i : ℕ} {ν : A}
    (hν : ν ∈ F.G (R (Pi.single l (p ^ i)))) :
    F.v897839 (fun I => R (w731930 p I)) (v236714 p dep c l i ν) := by
  intro I
  by_cases h0 : (v236714 p dep c l i ν).coeff I = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := w922275 c hp l i ν I h0; show _ ∈ F.G (R (w731930 p I))
  rw [hz, hs, mul_comm (p ^ i), ← smul_eq_mul s, Pi.single_smul]
  exact F.w510676 (F.v027533 hR hν s) z

theorem w857549 (hc : w653020 p c) (hp : (p : A) = 0) (hR : w038336 R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w'))
    {l l' : ι} (hl : 0 < dep l) (i : ℕ) {i' : ℕ} {ν : A}
    (hν : ν ∈ F.G (R (Pi.single l' (p ^ i')))) :
    (v236714 p dep c l' i' ν).coeff (Finsupp.single (v958399 l 0 hl) (p ^ i)) -
      (if l' = l ∧ i' = i then ν else 0) ∈ F.G (R' (Pi.single l (p ^ i))) := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rw [w451731 hc hp, sub_self]; exact zero_mem _
  rw [sub_zero]
  by_cases h0 : (v236714 p dep c l' i' ν).coeff (Finsupp.single (v958399 l 0 hl) (p ^ i)) = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := w922275 c hp l' i' ν _ h0; rw [w713386] at hs
  have hll : l' = l := by
    by_contra w713276; have h1 := congrFun hs l
    rw [Pi.single_eq_same, Pi.single_eq_of_ne' w713276] at h1; exact w549482 i h1
  subst hll
  have hi : p ^ i = p ^ i' * s := by
    have h1 := congrFun hs l'; rwa [Pi.single_eq_same, Pi.single_eq_same] at h1
  rw [hz]; rcases s with _ | _ | t
  · exact absurd (hi.trans (mul_zero _)) (w549482 i)
  · exact (h ⟨rfl, (Nat.pow_right_injective (Fact.out : p.Prime).two_le
      (hi.trans (mul_one _))).symm⟩).elim
  have w462571 : ν ^ (t + 1) ∈ F.G (R (Pi.single l' (p ^ i' * (t + 1)))) := by
    have h1 := F.v027533 hR hν (t + 1); rwa [← Pi.single_smul, smul_eq_mul, mul_comm] at h1
  rw [hi, mul_add, mul_one, Pi.single_add, pow_succ]
  exact F.w510676 (F.mul (fun w w' => hR' _ _ w w' (w992855 (mul_ne_zero
    (w549482 _) t.succ_ne_zero)) (w992855 (w549482 _))) w462571 hν) z

theorem w595270 (hc : w653020 p c) (hp : (p : A) = 0) (hR : w038336 R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w'))
    {α : Type} (s : Finset α) {L : α → ι} {e : α → ℕ} {ν : α → A}
    (hν : ∀ a ∈ s, ν a ∈ F.G (R (Pi.single (L a) (p ^ e a))))
    (hn : ∀ a ∈ s, ν a ^ p ^ dep (L a) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) :
    (∏ a ∈ s, v236714 p dep c (L a) (e a) (ν a)).coeff (Finsupp.single (v958399 l 0 hl) (p ^ i)) -
      ∑ a ∈ s, (if L a = l ∧ e a = i then ν a else 0) ∈ F.G (R' (Pi.single l (p ^ i))) := by
  have w745081 := Submodule.sum_mem _ fun a (ha : a ∈ s) => w857549 hc hp hR hR' hl i (hν a ha)
  rw [Finset.sum_sub_distrib] at w745081
  have w728137 := w889322.v897839.w259142 (P' := fun I => R' (w731930 p I)) (w015320 hR)
    (fun _ _ _ _ hI w513829 => by rw [w466836]; exact hR' _ _ _ _ (w493572 hI) (w493572 w513829))
    s (fun a ha => w732362 (c := c) hp hR (hν a ha))
    (fun a ha => (w103947 hc hp _ _ (hn a ha)).zero)
    (I := Finsupp.single (v958399 l 0 hl) (p ^ i)) (Finsupp.single_ne_zero.2 (w549482 i))
  rw [w713386] at w728137
  convert add_mem w728137 w745081 using 1; ring
end w582376

end w357961.w560388.w846893.w458571
