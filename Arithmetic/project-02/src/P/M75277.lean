module
public import P.M93135
import P.M35996
import P.M88644

@[expose] public section

namespace w439130.w250134.w618655
open MvPolynomial w439130.V.w618655

private theorem w008162 {μ R : Type} [CommRing R] (x : Option μ → R)
    (q : MvPolynomial (Option μ) ℤ) :
    aeval x q = w157710 (x ∘ some) (x none) (optionEquivLeft ℤ μ q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [w157710, optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_C]
  | add p q hp hq => simp only [map_add, hp, hq, w157710, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, w157710, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem w445437 {μ R K : Type} [CommRing R] [CommRing K] (π : R →+* K)
    (x : Option μ → R) (q : MvPolynomial (Option μ) ℤ) :
    π (aeval x q) =
      ((optionEquivLeft ℤ μ q).map (π.comp (aeval (x ∘ some)).toRingHom)).eval (π (x none)) := by
  rw [w008162, w157710, Polynomial.hom_eval₂, Polynomial.eval_map]

private theorem w792996 {τ R : Type} [CommRing R] (w : τ → R) (x : R)
    (ν : Polynomial (MvPolynomial τ ℤ)) :
    w157710 w x ν = ∑ k ∈ Finset.range (ν.natDegree + 1), aeval w (ν.coeff k) * x ^ k :=
  Polynomial.eval₂_eq_sum_range _ _

private theorem w040490 {τ R : Type} [CommRing R] {w : τ → R} {x : R}
    {ν : Polynomial (MvPolynomial τ ℤ)} (h : w157710 w x ν ≠ 0) :
    ∃ k, aeval w (ν.coeff k) ≠ 0 := by
  by_contra! h'
  exact h (by simp [w792996, h'])

open Polynomial in
private theorem w493400 {K : Type} [Field K] [IsAlgClosed K] {ν P q r c : K[X]}
    (hν : ν ≠ 0) (hr : r ≠ 0) (w795580 : r.natDegree < ν.natDegree)
    (h : c * P ^ ν.natDegree = q * ν + r) : ∃ a, ν.eval a = 0 ∧ P.eval a ≠ 0 := by
  classical
  by_contra! w264725
  have hdvd : ν ∣ P ^ ν.natDegree := by
    rcases eq_or_ne P 0 with hP | hP
    · rw [hP, zero_pow (by omega)]
      exact dvd_zero _
    conv_lhs =>
      rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := ν) IsAlgClosed.card_roots_eq_natDegree]
    rw [(isUnit_C.mpr (leadingCoeff_ne_zero.mpr hν).isUnit).mul_left_dvd,
      Multiset.prod_X_sub_C_dvd_iff_le_roots (pow_ne_zero _ hP), roots_pow, Multiset.le_iff_count]
    intro a
    rcases Nat.eq_zero_or_pos (ν.roots.count a) with h0 | hpos
    · simp [h0]
    have w432456 : P.eval a = 0 := w264725 a (Multiset.count_pos.mp hpos |> (mem_roots hν).mp)
    have : 1 ≤ P.roots.count a := Multiset.count_pos.mpr ((mem_roots hP).mpr w432456)
    calc ν.roots.count a ≤ ν.roots.card := Multiset.count_le_card _ _
      _ = ν.natDegree := IsAlgClosed.card_roots_eq_natDegree
      _ ≤ (ν.natDegree • P.roots).count a := by rw [Multiset.count_nsmul]; nlinarith
  have w956047 : ν ∣ r := by
    rw [show r = c * P ^ ν.natDegree - q * ν by rw [h]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hdvd c) (dvd_mul_left ν q)
  exact hr (eq_zero_of_dvd_of_natDegree_lt w956047 w795580)

section w991617
variable {σ : Type}

private theorem w586498 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

private theorem w069882 {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : w596923 g q) : w596923 g' q :=
  ⟨hq.1.trans h, fun k => w586498 h (hq.2 k)⟩

private theorem w231464 (g : ℕ) : v992012 g (0 : MvPolynomial σ ℤ) :=
  (w951798 σ σ g g 0 0).2.1

private theorem w002415 (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  simpa using (w951798 σ σ g g 0 0).2.2.2.1 1 (Nat.one_le_two_pow)

private theorem w480969 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) : v992012 g (-P) :=
  (w951798 σ σ g g P P).2.2.2.2.1 hP

private theorem w248387 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P)
    (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) :=
  (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem w266155 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (k : ℕ) :
    v992012 (k * g) (P ^ k) :=
  (w951798 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem w903527 {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P)
    (f : σ → τ) : v992012 g (rename f P) :=
  (w951798 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem w383737 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, v992012 g (f i)) :
    v992012 (g + s.card) (∑ i ∈ s, f i) ∧ v992012 (s.card * g) (∏ i ∈ s, f i) :=
  (w951798 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf

private theorem w670129 {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : v992012 g R) : w596923 g (optionEquivLeft ℤ σ R) :=
  (w951798 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR

private theorem w272489 {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : w596923 g q) : v992012 (2 * g + 1) ((optionEquivLeft ℤ σ).symm q) :=
  (w951798 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by simpa using hq)

private theorem w008342 {g : ℕ} {ν : Polynomial (MvPolynomial σ ℤ)}
    (hν : w596923 g ν) : w596923 (g + g) (Polynomial.derivative ν) := by
  refine ⟨(Polynomial.natDegree_derivative_le ν).trans (by have := hν.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ g
  · have hc : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
    rw [hc]
    exact w248387 (hν.2 _) ((w951798 σ σ g g 0 0).2.2.2.1 _
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hν.1; omega), zero_mul]
    exact w231464 _

end w991617

section w618290
variable {μ F : Type} [Field F]

private def w506926 (b : ℕ) (S : Set (MvPolynomial (Option μ) ℤ)) (D : MvPolynomial (Option μ) ℤ)
    (t : Option μ → F) : Prop :=
  ∃ (S' : Set (MvPolynomial μ ℤ)) (D' : MvPolynomial μ ℤ), w292010 b S' ∧ v992012 b D' ∧
    w922406 S' (t ∘ some) ∧ aeval (t ∘ some) D' ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
      [IsAlgClosed K] [CharP K p] (y : μ → WittVector p K), w090242 S' D' y →
        ∃ x, w090242 S D x ∧ x ∘ some = y

private theorem w506926.mono {b b' : ℕ} {S : Set (MvPolynomial (Option μ) ℤ)}
    {D : MvPolynomial (Option μ) ℤ} {t : Option μ → F} (h : b ≤ b') :
    w506926 b S D t → w506926 b' S D t := by
  rintro ⟨S', D', hS', hD', w220781⟩
  exact ⟨S', D', fun q hq => w586498 h (hS' q hq), w586498 h hD', w220781⟩

private theorem w158893 {g : ℕ} {S : Set (MvPolynomial (Option μ) ℤ)}
    {D : MvPolynomial (Option μ) ℤ} {t : Option μ → F} (hS : w292010 g S) (hD : v992012 g D)
    (w378312 : aeval t D ≠ 0)
    (w559697 : ∀ q ∈ S, ∀ k, aeval (t ∘ some) ((optionEquivLeft ℤ μ q).coeff k) = 0) :
    w506926 g S D t := by
  obtain ⟨k₀, hk₀⟩ := w040490 (w := t ∘ some) (x := t none)
    (ν := optionEquivLeft ℤ μ D) (by rwa [← w008162])
  refine ⟨{c | ∃ q ∈ S, ∃ k, c = (optionEquivLeft ℤ μ q).coeff k},
    (optionEquivLeft ℤ μ D).coeff k₀, ?_, (w670129 hD).2 k₀, ?_, hk₀, ?_⟩
  · rintro _ ⟨q, hq, k, rfl⟩
    exact (w670129 (hS q hq)).2 k
  · rintro _ ⟨q, hq, k, rfl⟩
    exact w559697 q hq k
  intro p _ K _ _ _ y ⟨hy0, w492350⟩
  set φ : MvPolynomial μ ℤ →+* K := WittVector.constantCoeff.comp (aeval y).toRingHom
  have hP : (optionEquivLeft ℤ μ D).map φ ≠ 0 := fun h0 => w492350 <| by
    have h1 := congrArg (Polynomial.coeff · k₀) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    rw [← WittVector.constantCoeff_apply]
    exact h1
  obtain ⟨a, ha⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card _ hP
    (Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_mk K))
  refine ⟨fun o => o.elim (WittVector.teichmuller p a) y, ⟨fun q hq => ?_, ?_⟩, rfl⟩
  · rw [w008162, w792996]
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left (hy0 _ ⟨q, hq, k, rfl⟩) _
  · rw [← WittVector.constantCoeff_apply, w445437]
    convert ha using 2 <;> rfl

end w618290

private theorem w154901 {μ F : Type} [Field F] {G : ℕ → ℕ} (hG : w767388 G)
    (w437969 : v253241 G) {g : ℕ} {t : Option μ → F} {ν : Polynomial (MvPolynomial μ ℤ)}
    (hν : w596923 (G g) ν) (w795580 : 0 < ν.natDegree) (hlc : aeval (t ∘ some) ν.leadingCoeff ≠ 0)
    {f : MvPolynomial (Option μ) ℤ} (hf : v992012 g f) (hft : aeval t f = 0) :
    ∃ (E : MvPolynomial (Option μ) ℤ) (L : Set (MvPolynomial μ ℤ)), v992012 (G^[5] g) E ∧
      w292010 (G^[2] g) L ∧ w922406 L (t ∘ some) ∧ aeval t E ≠ 0 ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] (x : Option μ → R), w922406 L (x ∘ some) →
        w157710 (x ∘ some) (x none) ν = 0 → aeval x E ≠ 0 → aeval x f = 0 := by
  classical
  obtain ⟨hlt, -, -, hmono, w424931, -⟩ := w174552 G hG
  have hle : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j h => hmono i j g g h le_rfl
  set e : Option μ → Unit ⊕ μ := fun o => o.elim (Sum.inl ()) Sum.inr
  set h : Polynomial (MvPolynomial (Unit ⊕ μ) ℤ) := Polynomial.X - Polynomial.C (rename e f)
  have hh : w596923 (G g) h := by
    refine ⟨(Polynomial.natDegree_X_sub_C_le _).trans (by have := hlt g; omega), fun k => ?_⟩
    rcases k with _ | _ | k
    · simpa [h] using w480969 (w903527 (w586498 (hlt g).le hf) e)
    · simpa [h] using w002415 (G g)
    · simpa [h, Polynomial.coeff_X, Polynomial.coeff_C] using w231464 (G g)
  obtain ⟨χ, n, hχ, w607483, w432456⟩ := w437969 μ Unit (G g) (fun _ => ν) h
    (by simp only [Fintype.card_unit]; have := hlt g; omega) (fun _ => ⟨hν, w795580⟩) hh
    (Polynomial.monic_X_sub_C _)
  have hex : ∃ r, aeval (t ∘ some) (χ.coeff r) ≠ 0 := ⟨χ.natDegree, by simp [w607483, hlc]⟩
  obtain ⟨r, hr, w800715⟩ : ∃ r, aeval (t ∘ some) (χ.coeff r) ≠ 0 ∧
      ∀ k < r, aeval (t ∘ some) (χ.coeff k) = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.mp (Nat.find_min hex hk)⟩
  have w547085 : r ≤ χ.natDegree :=
    Polynomial.le_natDegree_of_ne_zero fun h0 => hr (by rw [h0, map_zero])
  obtain ⟨m, hm⟩ : ∃ m, χ.natDegree + 1 = r + m := ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
  set E := ∑ k ∈ Finset.range m, rename some (χ.coeff (r + k)) * f ^ k
  have w606282 : ∀ (R : Type) [CommRing R] (x : Option μ → R), aeval x E =
      ∑ k ∈ Finset.range m, aeval (x ∘ some) (χ.coeff (r + k)) * aeval x f ^ k := by
    intro R _ x
    simp [E, aeval_rename]
  refine ⟨E, χ.coeff '' Set.Iio r, ?_, fun _ ⟨k, _, hk⟩ => hk ▸ hχ.2 k,
    fun _ ⟨k, hk, hk'⟩ => hk' ▸ w800715 k hk, ?_, ?_⟩
  · have w376265 : χ.natDegree ≤ G^[2] g := hχ.1
    have w220495 : ∀ k ∈ Finset.range m,
        v992012 (G^[4] g) (rename some (χ.coeff (r + k)) * f ^ k) := by
      intro k hk
      have hk' : k ≤ G^[2] g := by have := Finset.mem_range.mp hk; omega
      refine w586498 ?_ (w248387 (w903527 (hχ.2 _) some) (w266155 hf k))
      exact (w424931 3 g _ _ (hle 2 3 (by omega)) (w424931 2 g k g hk' (hle 0 2 (by omega))).2.1).1
    refine w586498 ?_ (w383737 _ _ w220495).1
    have h23 : G^[2] g < G^[3] g := by
      rw [Function.iterate_succ_apply' G 2]
      exact hlt _
    have w341115 := hle 3 4 (by omega)
    exact (w424931 4 g _ _ le_rfl (by rw [Finset.card_range]; omega)).1
  · rw [w606282]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simpa [hft] using hr
  · intro R _ _ x hL w221587 hE
    have hx : Sum.elim (fun _ : Unit => x none) (x ∘ some) ∘ e = x :=
      funext fun o => by cases o <;> rfl
    have h0 := w432456 R (x ∘ some) (fun _ => x none) (aeval x f) (fun _ => w221587)
      (by simp [w157710, h, aeval_rename, hx])
    have hsplit : w157710 (x ∘ some) (aeval x f) χ = ∑ k ∈ Finset.range r,
        aeval (x ∘ some) (χ.coeff k) * aeval x f ^ k + aeval x f ^ r * aeval x E := by
      rw [w792996, hm, Finset.sum_range_add, w606282, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
    rw [hsplit, Finset.sum_eq_zero fun k hk => by
      rw [hL _ ⟨k, Finset.mem_range.mp hk, rfl⟩, zero_mul], zero_add] at h0
    by_contra w713276
    exact mul_ne_zero (pow_ne_zero _ w713276) hE h0

theorem w933426 : w882396 := by
  intro w645379 G G' w922230 w883164 w437969 w912555 w614938 μ _ F _ _ g S D t hcard hS hD w579418 w378312
  obtain ⟨hG, hG'⟩ := w922230
  obtain ⟨hlt, -, -, hmono, w424931, -⟩ := w174552 G hG
  have hle : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j h => hmono i j g g h le_rfl
  have hsucc : ∀ i, G^[i] g < G^[i + 1] g := fun i => by
    rw [Function.iterate_succ_apply']
    exact hlt _
  suffices hP : w506926 (G^[99] g) S D t from hP.mono (hG' g)
  by_cases w559697 : ∀ q ∈ S, ∀ k, aeval (t ∘ some) ((optionEquivLeft ℤ μ q).coeff k) = 0
  · exact (w158893 hS hD w378312 w559697).mono (hle 0 99 (by omega))
  push Not at w559697
  obtain ⟨q, hq, k, hk⟩ := w559697
  obtain ⟨ν, hν, w795580, hlc, w068953, w585416⟩ := w912555 μ F g (t ∘ some) (t none)
    ⟨optionEquivLeft ℤ μ q, w670129 (hS q hq), ⟨k, hk⟩,
      by rw [← w008162]; exact w579418 q hq⟩
  have w629422 : ∀ f, ∃ (E : MvPolynomial (Option μ) ℤ) (L : Set (MvPolynomial μ ℤ)), f ∈ S →
      v992012 (G^[5] g) E ∧ w292010 (G^[2] g) L ∧ w922406 L (t ∘ some) ∧ aeval t E ≠ 0 ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] (x : Option μ → R), w922406 L (x ∘ some) →
        w157710 (x ∘ some) (x none) ν = 0 → aeval x E ≠ 0 → aeval x f = 0 := fun f => by
    by_cases hf : f ∈ S
    · obtain ⟨E, L, hE⟩ := w154901 hG w437969 hν w795580 hlc (hS f hf) (w579418 f hf)
      exact ⟨E, L, fun _ => hE⟩
    · exact ⟨0, ∅, fun h => (hf h).elim⟩
  choose E L w974015 using w629422
  classical
  obtain ⟨s, hscard, w866345⟩ := w614938 (Option μ) g (by omega)
  set s' := s.filter (· ∈ S)
  set w090496 := D * (optionEquivLeft ℤ μ).symm (Polynomial.derivative ν) * ∏ f ∈ s', E f
  have w739702 : v992012 (G^[8] g) w090496 := by
    have w728137 := (w383737 s' E fun f hf => (w974015 f (Finset.mem_filter.mp hf).2).1).2
    refine w586498 ?_ (w248387 (w248387 hD
      (w272489 (w008342 hν))) w728137)
    have h2 : G g + G g ≤ G^[2] g := (w424931 1 g (G g) (G g) le_rfl le_rfl).1
    have h3 : G g + G g + (G g + G g) ≤ G^[3] g := (w424931 2 g _ _ h2 h2).1
    have w341115 : G^[3] g < G^[4] g := hsucc 3
    have w439582 : s'.card ≤ G^[5] g :=
      (Finset.card_filter_le _ _).trans (hscard.trans (hle 1 5 (by omega)))
    have w911673 : s'.card * G^[5] g ≤ G^[6] g := (w424931 5 g _ _ w439582 le_rfl).2.1
    have h7 : g + (2 * (G g + G g) + 1) ≤ G^[7] g :=
      (w424931 6 g g _ (hle 0 6 (by omega)) (by have := hle 4 6 (by omega); omega)).1
    exact (w424931 7 g _ _ h7 (w911673.trans (hle 6 7 (by omega)))).1
  obtain ⟨qq, rem, w157548, w812484, w035530⟩ :=
    w883164 μ (G^[9] g) ν (optionEquivLeft ℤ μ (w090496 ^ ν.natDegree))
    (w069882 (hle 1 9 (by omega)) hν)
    (w670129 (w586498
      (w424931 8 g _ _ (hν.1.trans (hle 1 8 (by omega))) le_rfl).2.1 (w266155 w739702 _))) w795580
  have w703504 : aeval t w090496 ≠ 0 := by
    simp only [w090496, map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero w378312 ?_)
      (Finset.prod_ne_zero_iff.mpr fun f hf => (w974015 f (Finset.mem_filter.mp hf).2).2.2.2.1)
    rw [w008162, AlgEquiv.apply_symm_apply]
    exact w585416
  have w127956 : w157710 (t ∘ some) (t none) rem ≠ 0 := by
    have h1 := congrArg (w157710 (t ∘ some) (t none)) w157548
    have h2 := (w008162 t (w090496 ^ ν.natDegree)).symm
    simp only [w157710, Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_C] at h1 h2 w068953
    rw [w068953, mul_zero, zero_add, h2] at h1
    rw [w157710, ← h1]
    exact mul_ne_zero (pow_ne_zero _ hlc) (by rw [map_pow]; exact pow_ne_zero _ w703504)
  obtain ⟨j, hj⟩ := w040490 w127956
  refine ⟨{c | ∃ f ∈ S, c ∈ L f}, ν.leadingCoeff * rem.coeff j, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨f, hf, hc⟩
    exact w586498 (hle 2 99 (by omega)) ((w974015 f hf).2.1 _ hc)
  · refine w586498 ?_ (w248387 (hν.2 _) (w035530.2 j))
    have w754179 : G (G^[9] g) = G^[10] g := (Function.iterate_succ_apply' G 9 g).symm
    rw [w754179]
    exact ((w424931 10 g _ _ (hle 1 10 (by omega)) le_rfl).1).trans (hle 11 99 (by omega))
  · rintro _ ⟨f, hf, hc⟩
    exact (w974015 f hf).2.2.1 _ hc
  · rw [map_mul]
    exact mul_ne_zero hlc hj
  intro p _ K _ _ _ y ⟨hy0, w492350⟩
  set ψ : MvPolynomial μ ℤ →+* WittVector p K := (aeval y).toRingHom
  set φ : MvPolynomial μ ℤ →+* K := WittVector.constantCoeff.comp ψ
  have hφ : φ ν.leadingCoeff * φ (rem.coeff j) ≠ 0 := by
    rw [← map_mul, RingHom.comp_apply, WittVector.constantCoeff_apply]
    exact w492350
  have w149176 := left_ne_zero_of_mul hφ
  have w198421 : (ν.map φ).natDegree = ν.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ w149176
  have w428092 := congrArg (Polynomial.map φ) w157548
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C,
    map_pow] at w428092
  rw [← w198421] at w428092
  obtain ⟨a, ha0, w745873⟩ := w493400
    (fun h0 => by rw [h0, Polynomial.natDegree_zero] at w198421; omega)
    (fun h0 => right_ne_zero_of_mul hφ (by simpa using congrArg (Polynomial.coeff · j) h0))
    ((Polynomial.natDegree_map_le).trans_lt (w198421 ▸ w812484)) w428092
  simp only [w090496, map_mul, map_prod, AlgEquiv.apply_symm_apply, Polynomial.map_mul,
    Polynomial.map_prod, Polynomial.eval_mul, Polynomial.eval_prod, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff] at w745873
  obtain ⟨⟨w200276, w896873⟩, w931121⟩ := w745873
  have w850196 : ψ ν.leadingCoeff ≠ 0 := fun h0 => w149176 (by rw [RingHom.comp_apply, h0, map_zero])
  obtain ⟨z, hz, hza⟩ := w645379 p K (ν.map ψ) a
    (by rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ψ w850196,
      ← WittVector.constantCoeff_apply]; exact w149176)
    (by rw [Polynomial.eval₂_map]; rwa [Polynomial.eval_map] at ha0)
    (by rw [Polynomial.derivative_map, Polynomial.eval₂_map]; rwa [Polynomial.eval_map] at w896873)
  have w653930 : WittVector.constantCoeff z = a := by rw [WittVector.constantCoeff_apply, hza]
  have w517532 : w157710 y z ν = 0 := by rw [← hz, Polynomial.eval_map]; rfl
  refine ⟨fun o => o.elim z y, ⟨fun f hf => ?_, ?_⟩, rfl⟩
  · have w596599 : f ∈ s' := Finset.mem_filter.mpr ⟨w866345 f (hS f hf), hf⟩
    refine (w974015 f hf).2.2.2.2 (WittVector p K) _ (fun c hc => hy0 c ⟨f, hf, hc⟩) w517532
      fun h0 => w931121 f w596599 ?_
    have h1 := w445437 WittVector.constantCoeff (fun o => o.elim z y) (E f)
    rw [h0, map_zero] at h1
    exact w653930 ▸ h1.symm
  · rw [← WittVector.constantCoeff_apply, w445437]
    exact w653930 ▸ w200276

end w439130.w250134.w618655
