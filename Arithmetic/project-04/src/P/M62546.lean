module
public import P.M39924
public import P.M49128
public import P.M09818
public import P.M02613
public import P.M22354
public import P.M10997
import all P.M52701
import all P.M27732

@[expose] public section

namespace w387988.v622112


open Polynomial UpperHalfPlane
open scoped MatrixGroups
open ModularForm (w038153 w747391)
open Function.Periodic (qParam qParam_ne_zero)

def w440014 (p : ℕ) [Fact p.Prime] (E : Subfield ℂ) (hE : ∀ x ∈ w012249 p, x ∈ E) :
    w012249 p →+* E where
  toFun x := ⟨x.1, hE x.1 x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

section w516774

attribute [local instance] ModularForm.instHasAntidiagonalProdNat_p

variable {p : ℕ} [Fact p.Prime]

private lemma w987454 (x : w012249 p) : algebraMap (w012249 p) ℂ x = x := rfl

private lemma w978683 {a : ℕ} {c : ℕ → ℕ → w012249 p}
    {f : ℍ → ℍ → ℂ} (h : w038153 p a a c f) (B : ℕ) :
    w038153 p (a + B) (a + B)
      (fun i j => if B ≤ i ∧ B ≤ j then c (i - B) (j - B) else 0) f := by
  intro τ σ
  have hg : Function.Injective fun q : ℕ × ℕ => (q.1 + B, q.2 + B) := fun x y hxy => by
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (by omega) (by omega)
  rw [← hg.hasSum_iff]
  · convert (h τ σ).mul_left (qParam p τ ^ B * qParam p σ ^ B) using 1
    · funext q
      simp only [Function.comp, le_add_iff_nonneg_left, zero_le, and_self, ite_true,
        Nat.add_sub_cancel, pow_add]
      ring
    · ring
  · rintro ⟨i, j⟩ hq
    have : ¬ (B ≤ i ∧ B ≤ j) := fun hij => hq ⟨(i - B, j - B), by simp only [Prod.mk.injEq]; omega⟩
    simp [this]

private lemma w346317 (x : w012249 p) :
    w038153 p 0 0 (fun m n => if m = 0 ∧ n = 0 then x else 0) fun _ _ => (x : ℂ) := by
  intro τ σ
  convert hasSum_ite_eq ((0, 0) : ℕ × ℕ) (x : ℂ) using 1
  · funext q
    obtain ⟨m, n⟩ := q
    by_cases h : m = 0 ∧ n = 0
    · obtain ⟨rfl, rfl⟩ := h
      simp [w987454]
    · simp [h, Prod.ext_iff]
  · simp

private def w111937 (σ : w012249 p ≃+* w012249 p) :
    Set ((ℍ → ℍ → ℂ) × (ℍ → ℍ → ℂ)) :=
  {x | ∃ (a : ℕ) (c : ℕ → ℕ → w012249 p), w038153 p a a c x.1 ∧
    w038153 p a a (fun m n => σ (c m n)) x.2}

variable (σ : w012249 p ≃+* w012249 p)

private lemma w280680 {x : (ℍ → ℍ → ℂ) × (ℍ → ℍ → ℂ)} {a : ℕ} {c : ℕ → ℕ → w012249 p}
    (h₁ : w038153 p a a c x.1)
    (h₂ : w038153 p a a (fun m n => σ (c m n)) x.2) (B : ℕ) :
    ∃ c' : ℕ → ℕ → w012249 p, w038153 p (a + B) (a + B) c' x.1 ∧
      w038153 p (a + B) (a + B) (fun m n => σ (c' m n)) x.2 := by
  refine ⟨_, w978683 h₁ B, ?_⟩
  convert w978683 h₂ B using 1
  funext i j
  split_ifs <;> simp

private lemma w095831 (x : w012249 p) :
    ((fun _ _ => (x : ℂ)), (fun _ _ => (σ x : ℂ))) ∈ w111937 σ := by
  refine ⟨0, _, w346317 x, ?_⟩
  convert w346317 (σ x) using 1
  funext m n
  split_ifs <;> simp

private def w821628 : Subring ((ℍ → ℍ → ℂ) × (ℍ → ℍ → ℂ)) where
  carrier := w111937 σ
  mul_mem' := by
    rintro x y ⟨a, c, hx₁, hx₂⟩ ⟨b, d, hy₁, hy₂⟩
    refine ⟨a + b, fun m n => ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (m, n),
      c q.1.1 q.1.2 * d q.2.1 q.2.2, fun τ σ' => ?_, fun τ σ' => ?_⟩
    · convert ModularForm.w107815 (hx₁ τ σ') (hy₁ τ σ') using 1
      · funext q
        simp only [map_sum, map_mul]
      · simp only [Prod.fst_mul, Pi.mul_apply]
        ring
    · convert ModularForm.w107815 (hx₂ τ σ') (hy₂ τ σ') using 1
      · funext q
        simp only [map_sum, map_mul]
      · simp only [Prod.snd_mul, Pi.mul_apply]
        ring
  one_mem' := by
    convert w095831 σ 1 using 1
    ext <;> simp
  add_mem' := by
    rintro x y ⟨a, c, hx₁, hx₂⟩ ⟨b, d, hy₁, hy₂⟩
    obtain ⟨c', hc₁, hc₂⟩ := w280680 σ hx₁ hx₂ b
    obtain ⟨d', hd₁, hd₂⟩ := w280680 σ hy₁ hy₂ a
    rw [Nat.add_comm b a] at hd₁ hd₂
    refine ⟨a + b, fun m n => c' m n + d' m n, fun τ σ' => ?_, fun τ σ' => ?_⟩
    · simpa [add_mul, mul_add] using (hc₁ τ σ').add (hd₁ τ σ')
    · simpa [add_mul, mul_add] using (hc₂ τ σ').add (hd₂ τ σ')
  zero_mem' := by
    convert w095831 σ 0 using 1
    ext <;> simp
  neg_mem' := by
    rintro x ⟨a, c, hx₁, hx₂⟩
    refine ⟨a, fun m n => -c m n, fun τ σ' => ?_, fun τ σ' => ?_⟩
    · simpa [neg_mul, mul_neg] using (hx₁ τ σ').neg
    · simpa [neg_mul, mul_neg] using (hx₂ τ σ').neg

private lemma w027240 {x y : (ℍ → ℍ → ℂ) × (ℍ → ℍ → ℂ)} (hx : x ∈ w111937 σ)
    (hy : y ∈ w111937 σ) (h : x.1 = y.1) : x.2 = y.2 := by
  obtain ⟨a, c, hx₁, hx₂⟩ := hx
  obtain ⟨b, d, hy₁, hy₂⟩ := hy
  obtain ⟨c', hc₁, hc₂⟩ := w280680 σ hx₁ hx₂ b
  obtain ⟨d', hd₁, hd₂⟩ := w280680 σ hy₁ hy₂ a
  rw [Nat.add_comm b a] at hd₁ hd₂
  rw [h] at hc₁
  have e : c' = d' := funext₂ fun m n => Subtype.ext (sub_eq_zero.1
    (ModularForm.w213986 (Fact.out : p.Prime).pos
      (d := fun m n => (c' m n : ℂ) - d' m n)
      (fun τ σ' => by
        have h' := (hc₁ τ σ').sub (hd₁ τ σ')
        rw [sub_self] at h'
        convert h' using 1
        funext q
        simp only [w987454]
        ring) m n))
  subst e
  funext τ σ'
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (qParam_ne_zero _))
    (pow_ne_zero _ (qParam_ne_zero _))) ((hc₂ τ σ').unique (hd₂ τ σ'))

end w516774

section w206550

variable {p : ℕ} [Fact p.Prime]

private lemma w891532 {r n A : ℕ} (hn : 0 < n)
    {M : Fin r → Fin r → w012249 p} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p}
    (hb : ∀ i, w899367 p A (b i) fun k => β i k) {F : ℍ → ℍ → ℂ}
    (hF : ∀ τ₁ τ₂, n * F τ₁ τ₂ = ∑ i, ∑ i', (M i i' : ℂ) * b i τ₁ * b i' τ₂)
    {g : ℕ → ℕ → w012249 p}
    (hg : ∀ k l, ∑ i, ∑ i', M i i' * β i k * β i' l = n * g k l) :
    w038153 p A A g F := by
  intro τ₁ τ₂
  have w917417 : ∀ i i', HasSum (fun q : ℕ × ℕ => (M i i' : ℂ) * β i q.1 * β i' q.2 *
      qParam p τ₁ ^ q.1 * qParam p τ₂ ^ q.2)
      ((M i i' : ℂ) * (qParam p τ₁ ^ A * qParam p τ₂ ^ A * (b i τ₁ * b i' τ₂))) := fun i i' => by
    convert (ModularForm.w038153.v058612 (N := p) (c := β i) (d := β i')
      (fun τ => (hb i).2 τ) (fun τ => (hb i').2 τ) τ₁ τ₂).mul_left (M i i' : ℂ) using 1
    funext q
    simp only [w987454, Subring.coe_mul]
    ring
  have hsum := hasSum_sum (s := Finset.univ) fun i _ =>
    hasSum_sum (s := Finset.univ) fun i' _ => w917417 i i'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [← hasSum_mul_left_iff hn']
  convert hsum using 1
  · funext q
    have hq := congrArg ((↑) : w012249 p → ℂ) (hg q.1 q.2)
    push_cast at hq
    rw [w987454, ← mul_assoc, ← mul_assoc, ← hq]
    simp only [Finset.sum_mul]
  · rw [mul_left_comm, hF]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

private lemma w858028 {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R)
    (σ : w012249 p ≃+* w012249 p) (u : Equiv.Perm (Fin r))
    (hu : ∀ i k, σ (β i k) = β (u i) k) {ψ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det = t)
    (hψ' : ∀ τ₁ τ₂, n * R ψ' τ₁ τ₂ = ∑ i, ∑ i', (σ (m ψ i i') : ℂ) * b (u i) τ₁ * b (u i') τ₂) :
    (R ψ, R ψ') ∈ w111937 σ := by
  obtain ⟨_, G, -, hG⟩ := hR.w013419 ψ ∅ hψ (by simp)
  have hg : ∀ k l, ∑ i, ∑ i', m ψ i i' * β i k * β i' l =
      n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) G := fun k l => by
    have e₀ : (Finsupp.single 0 k + Finsupp.single 1 l : Fin 2 →₀ ℕ) 0 = k := by simp
    have e₁ : (Finsupp.single 0 k + Finsupp.single 1 l : Fin 2 →₀ ℕ) 1 = l := by simp
    have h := hG (Finsupp.single 0 k + Finsupp.single 1 l)
    rwa [e₀, e₁, Finset.prod_empty, mul_one] at h
  refine ⟨A, _, w891532 hR.pos.2 hR.expansion
    (fun τ₁ τ₂ => hR.tensor ψ τ₁ τ₂ hψ) hg,
    w891532 (M := fun i i' => σ (m ψ i i')) (b := fun i => b (u i))
      (β := fun i k => β (u i) k) hR.pos.2 (fun i => hR.expansion (u i)) hψ' fun k l => ?_⟩
  have h := congrArg σ (hg k l)
  simpa only [map_sum, map_mul, map_natCast, hu] using h

private lemma w569556 :
    ∃ e : ℕ → ℤ, w747391 p p (fun k => ((e k : ℤ) : w012249 p)) w949631 := by
  obtain ⟨c, -, -, hc⟩ := w543800
  have hp := (Fact.out : p.Prime).pos
  refine ⟨fun k => if p ∣ k then c (k / p) else 0, fun τ => ?_⟩
  have hg : Function.Injective fun k : ℕ => p * k := fun x y h => Nat.eq_of_mul_eq_mul_left hp h
  rw [← hg.hasSum_iff]
  · convert hc τ using 1
    · funext k
      rw [Function.comp_apply, ModularForm.w815437 hp]
      simp [Nat.mul_div_cancel_left _ hp, pow_mul]
    · rw [ModularForm.w815437 hp, pow_one]
  · rintro k hk
    have : ¬ p ∣ k := fun ⟨l, hl⟩ => hk ⟨l, hl.symm⟩
    simp [this]

private lemma w501717 (σ : w012249 p ≃+* w012249 p) :
    ((fun z₁ _ => w949631 z₁), (fun z₁ _ => w949631 z₁)) ∈ w111937 σ ∧
      ((fun _ z₂ => w949631 z₂), (fun _ z₂ => w949631 z₂)) ∈ w111937 σ := by
  obtain ⟨e, he⟩ := w569556 (p := p)
  have h1 : w747391 p p
      (fun k => (((if k = p then 1 else 0 : ℤ)) : w012249 p)) fun _ => 1 := by
    intro τ
    convert hasSum_ite_eq p (qParam p τ ^ p) using 1
    · funext k
      split_ifs with h <;> simp [h, w987454]
    · ring
  have h₁ : w038153 p p p (fun m n => ((e m : ℤ) : w012249 p) *
      ((if n = p then 1 else 0 : ℤ) : w012249 p)) fun z₁ _ => w949631 z₁ := by
    convert ModularForm.w038153.v058612 he h1 using 1
    funext τ σ'
    rw [mul_one]
  have h₂ : w038153 p p p (fun m n => ((if m = p then 1 else 0 : ℤ) :
      w012249 p) * ((e n : ℤ) : w012249 p)) fun _ z₂ => w949631 z₂ := by
    convert ModularForm.w038153.v058612 h1 he using 1
    funext τ σ'
    rw [one_mul]
  exact ⟨⟨p, _, h₁, by simpa only [map_mul, map_intCast] using h₁⟩,
    ⟨p, _, h₂, by simpa only [map_mul, map_intCast] using h₂⟩⟩

private lemma w882148 (σ : w012249 p ≃+* w012249 p)
    (P : MvPolynomial (Fin 2) (w012249 p)) :
    ((fun z₁ z₂ => MvPolynomial.eval₂ (w012249 p).subtype ![w949631 z₁, w949631 z₂] P),
      (fun z₁ z₂ => MvPolynomial.eval₂ ((w012249 p).subtype.comp σ.toRingHom)
        ![w949631 z₁, w949631 z₂] P)) ∈ w821628 σ := by
  obtain ⟨hj₁, hj₂⟩ := w501717 σ
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂_C]
    exact w095831 σ a
  | add P Q hP hQ =>
    simp only [MvPolynomial.eval₂_add]
    exact add_mem hP hQ
  | mul_X P i hP =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    fin_cases i
    · exact mul_mem hP hj₁
    · exact mul_mem hP hj₂

private lemma w575585 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (s : Multiset R) (k : ℕ) : f (s.esymm k) = (s.map f).esymm k := by
  simp [Multiset.esymm, map_multiset_sum, map_multiset_prod, Multiset.powersetCard_map,
    Multiset.map_map]

private lemma w363626 {t : ZMod p} (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ)
    (σ : w012249 p ≃+* w012249 p)
    (φ : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p))
    (hφ : ∀ ψ, ψ.det = t → (R ψ, R (φ ψ)) ∈ w111937 σ) (k : ℕ)
    (P : MvPolynomial (Fin 2) (w012249 p))
    (hP : ∀ z₁ z₂ : ℍ, ((Finset.univ.filter fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) =>
      ψ.det = t).val.map fun ψ => R ψ z₁ z₂).esymm k =
        MvPolynomial.eval₂ (w012249 p).subtype ![w949631 z₁, w949631 z₂] P) (z₁ z₂ : ℍ) :
    MvPolynomial.eval₂ ((w012249 p).subtype.comp σ.toRingHom) ![w949631 z₁, w949631 z₂] P =
      ((Finset.univ.filter fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) =>
        ψ.det = t).val.map fun ψ => R (φ ψ) z₁ z₂).esymm k := by
  set S := Finset.univ.filter fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t
  set x := (S.val.map fun ψ => (R ψ, R (φ ψ))).esymm k with hx
  have hmem : x ∈ w821628 σ := by
    refine Subring.multiset_sum_mem _ _ fun y hy => ?_
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hy
    refine Subring.multiset_prod_mem _ _ fun z hz => ?_
    obtain ⟨ψ, hψ, rfl⟩ :=
      Multiset.mem_map.1 (Multiset.mem_of_le (Multiset.mem_powersetCard.1 hs).1 hz)
    exact hφ ψ (Finset.mem_filter.1 (Finset.mem_def.2 hψ)).2
  have w000881 : ∀ (w₁ w₂ : ℍ) (π : ((ℍ → ℍ → ℂ) × (ℍ → ℍ → ℂ)) →+* (ℍ → ℍ → ℂ)),
      π x w₁ w₂ = (S.val.map fun ψ => π (R ψ, R (φ ψ)) w₁ w₂).esymm k := fun w₁ w₂ π => by
    have := w575585 (((Pi.evalRingHom (fun _ : ℍ => ℂ) w₂).comp
      (Pi.evalRingHom (fun _ : ℍ => ℍ → ℂ) w₁)).comp π) (S.val.map fun ψ => (R ψ, R (φ ψ))) k
    rw [Multiset.map_map] at this
    exact this
  have h1 : x.1 = fun z₁ z₂ => MvPolynomial.eval₂ (w012249 p).subtype ![w949631 z₁, w949631 z₂] P := by
    funext w₁ w₂
    rw [← hP]
    exact w000881 w₁ w₂ (RingHom.fst _ _)
  have h2 := congrFun (congrFun (w027240 σ hmem (w882148 σ P) h1) z₁) z₂
  exact h2.symm.trans (w000881 z₁ z₂ (RingHom.snd _ _))

end w206550

theorem w076961.w501029 {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R) :
    ∃ Q : Polynomial (MvPolynomial (Fin 2) (w012249 p)), Q.Monic ∧
      (∀ i, (Q.coeff i).degreeOf 0 ≤ (Q.natDegree - i) * A / p ∧
        (Q.coeff i).degreeOf 1 ≤ (Q.natDegree - i) * A / p) ∧
      ∀ σ : w012249 p ≃+* w012249 p,
        ∃ φ : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p),
          (∀ ψ, ψ.det = t → (φ ψ).det = t) ∧ (σ = RingEquiv.refl _ → ∀ ψ, φ ψ = ψ) ∧
          ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom ((w012249 p).subtype.comp σ.toRingHom)
              ![w949631 z₁, w949631 z₂]) =
            ∏ ψ ∈ Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t),
              (X - C (R (φ ψ) z₁ z₂)) := by
  classical
  set S := Finset.univ.filter fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t with hS
  set d := S.card with hd
  choose P hP₀ hP₁ hP using hR.w297851 w755307
  set c : Fin d → MvPolynomial (Fin 2) (w012249 p) :=
    fun i => MvPolynomial.C ((-1) ^ (d - (i : ℕ))) * P (d - (i : ℕ)) with hc
  set Q : Polynomial (MvPolynomial (Fin 2) (w012249 p)) :=
    X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ) with hQ
  have w795580 : (∑ i : Fin d, C (c i) * X ^ (i : ℕ)).degree < (d : WithBot ℕ) :=
    degree_sum_fin_lt c
  have w544475 : Q.Monic := monic_X_pow_add w795580
  have w308868 : Q.natDegree = d := by
    rw [hQ, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hcoeff : ∀ k, Q.coeff k = if k = d then 1 else if hk : k < d then c ⟨k, hk⟩ else 0 := by
    intro k
    rw [hQ, coeff_add, coeff_X_pow, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    by_cases hk : k < d
    · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun i _ hi => ite_eq_right fun h => hi (Fin.ext h.symm))
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_right hk.ne, ite_eq_right hk.ne, dite_eq_left hk, ite_eq_left rfl,
        zero_add]
    · rw [Finset.sum_eq_zero fun (i : Fin d) _ => ite_eq_right fun (h : k = (i : ℕ)) => hk (h ▸ i.2),
        dite_eq_right hk, add_zero]
  have key : ∀ σ : w012249 p ≃+* w012249 p,
      ∀ φ : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p),
      (∀ ψ, ψ.det = t → (R ψ, R (φ ψ)) ∈ w111937 σ) → ∀ z₁ z₂ : ℍ,
        Q.map (MvPolynomial.eval₂Hom ((w012249 p).subtype.comp σ.toRingHom)
          ![w949631 z₁, w949631 z₂]) = ∏ ψ ∈ S, (X - C (R (φ ψ) z₁ z₂)) := by
    intro σ φ hφ z₁ z₂
    have hcard : Multiset.card (S.val.map fun ψ => R (φ ψ) z₁ z₂) = d := by simp [hd]
    rw [Finset.prod_eq_multiset_prod, show (S.val.map fun ψ => X - C (R (φ ψ) z₁ z₂)) =
      (S.val.map fun ψ => R (φ ψ) z₁ z₂).map (fun u => X - C u) by rw [Multiset.map_map]; rfl]
    ext k
    rw [coeff_map, hcoeff]
    by_cases hk : k ≤ d
    · rw [Multiset.prod_X_sub_C_coeff _ (hcard ▸ hk), hcard]
      rcases hk.lt_or_eq with hk | hk
      · rw [ite_eq_right hk.ne, dite_eq_left hk, hc, map_mul, MvPolynomial.eval₂Hom_C,
          MvPolynomial.coe_eval₂Hom, w363626 R σ φ hφ _ _ (hP _) z₁ z₂]
        simp
        rfl
      · simp [hk, Multiset.esymm, Multiset.powersetCard_zero_left]
    · rw [ite_eq_right (by omega), dite_eq_right (by omega), map_zero, coeff_eq_zero_of_natDegree_lt]
      rw [natDegree_multiset_prod_X_sub_C_eq_card, hcard]
      omega
  refine ⟨Q, w544475, fun i => ?_, fun σ => ?_⟩
  · rw [w308868, hcoeff]
    split_ifs with h1 h2
    · constructor <;> (rw [← MvPolynomial.C_1, MvPolynomial.degreeOf_C]; exact Nat.zero_le _)
    · exact ⟨(MvPolynomial.degreeOf_C_mul_le _ _ _).trans (hP₀ _),
        (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (hP₁ _)⟩
    · simp [MvPolynomial.degreeOf_zero]
  by_cases hσ : σ = RingEquiv.refl _
  · subst hσ
    exact ⟨id, fun ψ h => h, fun _ ψ => rfl, key _ id fun ψ hψ => w858028 hR _
      (Equiv.refl _) (fun i k => rfl) hψ fun τ₁ τ₂ => hR.tensor ψ τ₁ τ₂ hψ⟩
  · obtain ⟨u, hu, w895881⟩ := hR.twist σ
    choose! φ w152618 hφ using w895881
    exact ⟨φ, w152618, fun h => absurd h hσ, key σ φ fun ψ hψ =>
      w858028 hR σ u hu hψ (hφ ψ hψ)⟩

end w387988.v622112
