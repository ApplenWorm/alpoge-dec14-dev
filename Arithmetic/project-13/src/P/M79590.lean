import P.M90908
import P.M72643

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084

section Weight

variable {φ S : Type} [CommRing S] (u : φ → ℕ)

private theorem w771634 {p q : MvPolynomial φ S} {y : ℕ} (hp : w548576 u p y)
    (hq : w548576 u q y) :
    w548576 u (p + q) y := by
  classical
  intro b hb
  rcases Finset.mem_union.1 (MvPolynomial.support_add hb) with h | h
  exacts [hp b h, hq b h]

private theorem w207439 {p q : MvPolynomial φ S} {y y' : ℕ} (hp : w548576 u p y)
    (hq : w548576 u q y') :
    w548576 u (p * q) (y + y') := by
  classical
  intro b hb
  obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hb)
  rw [map_add]
  exact add_le_add (hp c hc) (hq d hd)

private theorem w347121 {p : MvPolynomial φ S} {y y' : ℕ} (hp : w548576 u p y) (h : y ≤ y') :
    w548576 u p y' :=
  fun b hb => (hp b hb).trans h

private theorem w134440 (c : S) : w548576 u (C c : MvPolynomial φ S) 0 := by
  classical
  intro b hb
  rw [C_apply] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

private theorem w422395 {p : MvPolynomial φ S} {y : ℕ} (hp : w548576 u p y) (n : ℕ) :
    w548576 u (p ^ n) (n * y) := by
  induction n with
  | zero => simpa using w134440 u (1 : S)
  | succ n ih => simpa [pow_succ, add_mul] using w207439 u ih hp

private theorem w271030 (v : φ) : w548576 u (X v : MvPolynomial φ S) (u v) := by
  classical
  intro b hb
  have hX : (X v : MvPolynomial φ S) = monomial (Finsupp.single v 1) 1 := rfl
  rw [hX] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem w443431 {ι : Type} (s : Finset ι) (p : ι → MvPolynomial φ S) {y : ℕ}
    (hp : ∀ i ∈ s, w548576 u (p i) y) : w548576 u (∑ i ∈ s, p i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => intro b hb; simp at hb
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact w771634 u (hp i (Finset.mem_insert_self _ _))
        (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))

private theorem w660575 (v : φ) (w573381 : 0 < u v) {q : MvPolynomial φ S}
    (hq : w548576 u (q - X v) (u v - 1)) (a : ℕ) : w548576 u (q ^ a - X v ^ a) (a * u v - 1) := by
  obtain ⟨w', hw'⟩ : ∃ w', u v = w' + 1 := ⟨u v - 1, by omega⟩
  have hq' : q = (q - X v) + X v := by ring
  rw [hq', add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_right]
  refine w443431 u _ _ fun m hm => ?_
  have hm : m + 1 ≤ a := Finset.mem_range.1 hm
  obtain ⟨k, rfl⟩ : ∃ k, a = m + 1 + k := ⟨a - (m + 1), by omega⟩
  have h1 := w207439 u (w207439 u (w422395 u hq (m + 1))
      (w422395 u (w271030 u v) (m + 1 + k - (m + 1))))
    (by simpa using w134440 u ((m + 1 + k).choose (m + 1) : S))
  refine w347121 u (by simpa using h1) ?_
  rw [hw']
  simp only [Nat.add_sub_cancel]
  apply Nat.le_sub_of_add_le
  nlinarith

end Weight

section Abstract

variable {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]

private theorem w352789 (T : Submodule R A) (F : ℕ → Submodule R A) (g : ℕ) (hg : 0 < g)
    (hmul : ∀ y y', F y * F y' ≤ F (y + y')) (hmono : ∀ {y y'}, y ≤ y' → F y ≤ F y')
    (hT : ∀ n, T ^ n ≤ F (n * g)) (n : ℕ) :
    (T ⊔ F (g - 1)) ^ (n + 1) ≤ T ^ (n + 1) ⊔ F ((n + 1) * g - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n + 1 + 1) * g = (n + 1) * g + g := by rw [add_mul, one_mul]
    have w137398 : T ≤ F g := by simpa using hT 1
    have hgn : g ≤ (n + 1) * g := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans (Submodule.mul_le.2 fun x hx y hy => ?_)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, ht, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    have e1 : p * t ∈ T ^ (n + 1 + 1) := by rw [pow_succ]; exact Submodule.mul_mem_mul hp ht
    have e2 : p * c ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul (hT _ hp) hc))
    have w694113 : q * t ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq (w137398 ht)))
    have w033666 : q * c ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq hc))
    rw [mul_add (p + q) t c, add_mul p q t, add_mul p q c]
    exact add_mem (add_mem (Submodule.mem_sup_left e1) (Submodule.mem_sup_right w694113))
      (add_mem (Submodule.mem_sup_right e2) (Submodule.mem_sup_right w033666))

end Abstract

section Ring

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]

private def w807687 (w575776 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (MvPolynomial.mapAlgHom Polynomial.CAlgHom).comp w575776

private def w556628 (w575776 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    Polynomial (MvPolynomial φ L) →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  Polynomial.eval₂AlgHom (w807687 w575776) (C Polynomial.X) fun _ => Commute.all _ _

private def w506371 (w575776 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₗ[K] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (LinearMap.mulLeft K (C Polynomial.X)).comp ((w807687 w575776).restrictScalars K).toLinearMap

private def w833281 (w575776 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L))
    (U : Submodule K (MvPolynomial φ L)) :
    Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) :=
  Submodule.span _ (U.map (w506371 w575776) : Set (MvPolynomial φ (Polynomial (MvPolynomial φ L))))

variable (w575776 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L))

private theorem w353022 (q : MvPolynomial φ L) : w807687 w575776 q =
    MvPolynomial.map Polynomial.C (w575776 q) := rfl

private theorem w556817 (q : MvPolynomial φ L) : w556628 w575776 (Polynomial.C q) =
    w807687 w575776 q := by
  simp [w556628]

private theorem w086331 (q : MvPolynomial φ L) :
    w556628 w575776 (Polynomial.monomial 1 q) = C Polynomial.X * w807687 w575776 q := by
  simp [w556628, mul_comm]

private theorem w602776 {U : Submodule K (MvPolynomial φ L)} {q : MvPolynomial φ L} (hq : q ∈ U) :
    C Polynomial.X * w807687 w575776 q ∈ w833281 w575776 U :=
  Submodule.subset_span ⟨q, hq, rfl⟩

private theorem w080109 {U : Submodule K (MvPolynomial φ L)} (hU : U.FG) : (w833281 w575776 U).FG := by
  obtain ⟨S, hS⟩ := hU.map (w506371 w575776)
  refine ⟨S, ?_⟩
  rw [w833281, ← hS, Submodule.span_span_of_tower K]

variable (w : φ → ℕ) (g : ℕ)

private theorem w108727 {U : Submodule K (MvPolynomial φ L)}
    (hU : Ideal.span (U : Set (MvPolynomial φ L)) = ⊤) :
    ∃ y, (C Polynomial.X : MvPolynomial φ (Polynomial (MvPolynomial φ L))) ∈ w048531 w g
        (w833281 w575776 U) y := by
  classical
  have hbound : ∀ q : MvPolynomial φ (MvPolynomial φ L), ∃ y, w548576 w q y :=
    fun q => ⟨q.support.sup (weight w), fun b hb => Finset.le_sup hb⟩
  let J : Ideal (MvPolynomial φ L) :=
    { carrier := {q | ∃ y, C Polynomial.X * w807687 w575776 q ∈ w048531 w g (w833281 w575776 U) y}
      add_mem' := by
        rintro q q' ⟨y, hy⟩ ⟨y', hy'⟩
        refine ⟨y + y', ?_⟩
        rw [map_add, mul_add]
        exact add_mem (w781955 _ _ _ (Nat.le_add_right _ _) hy)
          (w781955 _ _ _ (Nat.le_add_left _ _) hy')
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c q ⟨y, hy⟩
        obtain ⟨y', hy'⟩ := hbound (w575776 c)
        refine ⟨y' + y, ?_⟩
        have e : C Polynomial.X * w807687 w575776 (c • q) =
            w807687 w575776 c * (C Polynomial.X * w807687 w575776 q) := by
          rw [smul_eq_mul, map_mul]; ring
        rw [e]
        exact w475428 _ _ _ _ _
            (Submodule.mul_mem_mul (w418502 _ _ _ hy') hy) }
  have w171588 : Ideal.span (U : Set (MvPolynomial φ L)) ≤ J := by
    refine Ideal.span_le.2 fun q hq => ?_
    exact ⟨g, w938092 _ _ _ (w602776 w575776 hq)⟩
  obtain ⟨y, hy⟩ : (1 : MvPolynomial φ L) ∈ J := w171588 (hU ▸ Submodule.mem_top)
  exact ⟨y, by simpa using hy⟩

end Ring

section Relation

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]
  (w575776 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w : φ → ℕ) (g : ℕ)
  {U : Submodule K (MvPolynomial φ L)} (a : φ → ℕ)

private theorem w027558 (v : φ) : w556628 w575776 (Polynomial.C (X v ^ a v)) =
    X v ^ a v + MvPolynomial.map Polynomial.C (w575776 (X v) ^ a v - X v ^ a v) := by
  rw [w556817, w353022]
  simp only [map_pow, map_sub, MvPolynomial.map_X]
  ring

private theorem w310707 (w046396 : ∀ v, a v * w v = g)
    (hlead : ∀ v, w548576 w (w575776 (X v) - X v) (w v - 1)) :
    w472967 U a ≤ ((w048531 w g (w833281 w575776 U) g).restrictScalars K).comap
        ((w556628 w575776).restrictScalars K).toLinearMap := by
  refine sup_le (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 fun x hx => ?_)
  · rintro _ ⟨v, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
        AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars']
    rw [w556817, w353022, map_pow]
    refine w418502 _ _ _ ?_
    have hw : w548576 w (w575776 (X v)) (w v) := by
      have := w771634 w (w347121 _ (hlead v) (Nat.sub_le _ _)) (w271030 w v)
      simpa using this
    have := w422395 w hw (a v)
    rwa [w046396 v] at this
  · simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars', LinearMap.coe_restrictScalars]
    rw [w086331]
    exact w938092 _ _ _ (w602776 w575776 hx)

private theorem w263909 (w046396 : ∀ v, a v * w v = g)
    (hlead : ∀ v, w548576 w (w575776 (X v) - X v) (w v - 1))
    (n : ℕ) : Submodule.span L (w472967 U a : Set (Polynomial (MvPolynomial φ L))) ^ n ≤
      ((w048531 w g (w833281 w575776 U) (n * g)).restrictScalars L).comap
          (w556628 w575776).toLinearMap := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
        map_one, zero_mul]
    simpa using w418502 w g (w833281 w575776 U) (w134440 w (1 : MvPolynomial φ L))
  | succ n ih =>
    rw [pow_succ, Submodule.mul_le]
    intro x hx y hy
    have hy' : w556628 w575776 y ∈ w048531 w g (w833281 w575776 U) g :=
      (Submodule.span_le (p := ((w048531 w g (w833281 w575776 U) g).restrictScalars L).comap
          (w556628 w575776).toLinearMap)).2
        (fun z hz => by
          have := w310707 w575776 w g a w046396 hlead hz
          simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
              AlgHom.toLinearMap_apply,
            AlgHom.coe_restrictScalars'] at this ⊢
          exact this) hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
        map_mul]
    rw [add_mul, one_mul]
    exact w475428 _ _ _ _ _ (Submodule.mul_mem_mul (ih hx) hy')

end Relation

section Power

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]
  (w575776 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w : φ → ℕ) (g : ℕ)
  {U : Submodule K (MvPolynomial φ L)} (a : φ → ℕ)

private theorem w018506 (hg : 0 < g) (w046396 : ∀ v, a v * w v = g)
    (hlead : ∀ v, w548576 w (w575776 (X v) - X v) (w v - 1)) (v : φ) :
    w548576 w (w575776 (X v) ^ a v - X v ^ a v) (g - 1) := by
  have hw : 0 < w v := Nat.pos_of_ne_zero fun h => by
    have := w046396 v; rw [h, mul_zero] at this; omega
  have := w660575 w v hw (hlead v) (a v)
  rwa [w046396 v] at this

private theorem w273171 (hg : 0 < g) (w046396 : ∀ v, a v * w v = g)
    (hlead : ∀ v, w548576 w (w575776 (X v) - X v) (w v - 1)) (f₀ : MvPolynomial φ L)
    (h : φ → MvPolynomial φ L) (s : ℕ)
    (hs : Submodule.span L (w472967 U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (w472967 U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (w472967 U a : Set (Polynomial (MvPolynomial φ L))) ^ j)
    (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L))))
    (hI0 : C Polynomial.X * w807687 w575776 f₀ ∈ I)
    (w704681 : ∀ v, X v ^ a v + C Polynomial.X * w807687 w575776 (h v) ∈ I) :
    Submodule.span L (w472967 U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ w048531 w g (w833281 w575776 U)
          ((s + 1) * g - 1)).restrictScalars L).comap
        (w556628 w575776).toLinearMap := by
  have hV : Submodule.span L (insert (Polynomial.monomial 1 f₀)
      (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ w048531 w g (w833281 w575776 U)
          (g - 1)).restrictScalars L).comap (w556628 w575776).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨v, rfl⟩)
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
          AlgHom.toLinearMap_apply]
      rw [w086331]
      exact Submodule.mem_sup_left hI0
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
          AlgHom.toLinearMap_apply]
      rw [map_add, w027558, w086331]
      rw [show X v ^ a v + MvPolynomial.map Polynomial.C (w575776 (X v) ^ a v - X v ^ a v) +
          C Polynomial.X * w807687 w575776 (h v) = (X v ^ a v + C Polynomial.X * w807687 w575776 (h v)) +
          MvPolynomial.map Polynomial.C (w575776 (X v) ^ a v - X v ^ a v) by ring]
      exact Submodule.add_mem_sup (w704681 v)
        (w418502 _ _ _ (w018506 w575776 w g a hg w046396 hlead v))
  refine hs.trans (sup_le ?_ (iSup₂_le fun j hj => ?_))
  · rw [Submodule.mul_le]
    intro x hx y hy
    have hx' := hV hx
    have hy' := w263909 w575776 w g a w046396 hlead s hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem,
        AlgHom.toLinearMap_apply] at hx' hy' ⊢
    rw [map_mul]
    obtain ⟨i, hi, e, he, w278394⟩ := Submodule.mem_sup.1 hx'
    rw [← w278394, add_mul i e]
    refine Submodule.add_mem_sup (I.mul_mem_right _ hi) ?_
    refine w781955 _ _ _ ?_
        (w475428 _ _ _ _ _ (Submodule.mul_mem_mul he hy'))
    rw [add_mul s 1 g, one_mul]
    omega
  · intro x hx
    have := w263909 w575776 w g a w046396 hlead j hx
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem,
        AlgHom.toLinearMap_apply] at this ⊢
    refine Submodule.mem_sup_right (w781955 _ _ _ ?_ this)
    have := Nat.mul_le_mul_right g hj
    rw [add_mul s 1 g, one_mul]
    omega

private theorem w836072 (hg : 0 < g) (w046396 : ∀ v, a v * w v = g)
    (hlead : ∀ v, w548576 w (w575776 (X v) - X v) (w v - 1)) (f₀ : MvPolynomial φ L)
    (h : φ → MvPolynomial φ L) (s : ℕ)
    (hs : Submodule.span L (w472967 U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (w472967 U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (w472967 U a : Set (Polynomial (MvPolynomial φ L))) ^ j)
    (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L))))
    (hI0 : C Polynomial.X * w807687 w575776 f₀ ∈ I)
    (w704681 : ∀ v, X v ^ a v + C Polynomial.X * w807687 w575776 (h v) ∈ I) :
    (Submodule.span (MvPolynomial φ L) (Set.range fun v =>
        (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ w833281 w575776 U) ^ (s + 1) ≤
      I.restrictScalars (MvPolynomial φ L) ⊔ w048531 w g (w833281 w575776 U)
          ((s + 1) * g - 1) := by
  let T : Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) :=
      Submodule.span _
    ((Submodule.span L (w472967 U a : Set (Polynomial (MvPolynomial φ L)))).map
        (w556628 w575776).toLinearMap : Set _)
  have w467158 : ∀ y ∈ Submodule.span L (w472967 U a : Set (Polynomial (MvPolynomial φ L))),
      w556628 w575776 y ∈ T :=
    fun y hy => Submodule.subset_span (Submodule.mem_map_of_mem hy)
  have w313674 : ∀ n, T ^ n ≤ w048531 w g (w833281 w575776 U) (n * g) := by
    intro n
    refine (Submodule.span_pow _ _).le.trans
        ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact w263909 w575776 w g a w046396 hlead n hy
  have w857782 : Submodule.span (MvPolynomial φ L) (Set.range fun v =>
      (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ w833281 w575776 U ≤
      T ⊔ w048531 w g (w833281 w575776 U) (g - 1) := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, rfl⟩
      have hY : (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L))) =
          w556628 w575776 (Polynomial.C (X v ^ a v)) -
          MvPolynomial.map Polynomial.C (w575776 (X v) ^ a v - X v ^ a v) := by
        rw [w027558]; ring
      simp only [SetLike.mem_coe]
      rw [hY]
      exact Submodule.sub_mem_sup (w467158 _ (Submodule.subset_span (Submodule.mem_sup_left
        (Submodule.subset_span ⟨v, rfl⟩))))
        (w418502 _ _ _ (w018506 w575776 w g a hg w046396 hlead v))
    · rintro _ ⟨q, hq, rfl⟩
      refine Submodule.mem_sup_left ?_
      have e : w506371 (K := K) w575776 q = w556628 w575776 (Polynomial.monomial 1 q) := by
        rw [w086331]; rfl
      rw [e]
      exact w467158 _ (Submodule.subset_span (Submodule.mem_sup_right (Submodule.mem_map_of_mem hq)))
  have w828013 : T ^ (s + 1) ≤ I.restrictScalars (MvPolynomial φ L) ⊔ w048531 w g (w833281 w575776 U)
      ((s + 1) * g - 1) := by
    refine (Submodule.span_pow _ _).le.trans
        ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact w273171 w575776 w g a hg w046396 hlead f₀ h s hs I hI0 w704681 hy
  calc _ ≤ (T ⊔ w048531 w g (w833281 w575776 U) (g - 1)) ^ (s + 1) := pow_le_pow_left' w857782 _
    _ ≤ T ^ (s + 1) ⊔ w048531 w g (w833281 w575776 U) ((s + 1) * g - 1) :=
      w352789 T _ g hg (w475428 _ _ _) (w781955 _ _ _) w313674 s
    _ ≤ _ := sup_le w828013 le_sup_right

end Power

theorem w604025 : w181083 := by
  intro w578199 hnorm σ φ K _ _ _ _ w f τ U a γ g w184031
  classical
  have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le _) w184031.lt
  have ha : ∀ v, a v ≠ 0 := fun v h => by have := w184031.box v; rw [h, zero_mul] at this; omega
  obtain ⟨f₁, hf₁, h₁, s, hh₁, hs⟩ := w444247 (K := K)
      (L := w951984 f K) w578199 hnorm
    (U.map (w395565 f).toLinearMap) (w184031.fg.map _) a ha
  obtain ⟨f₀, hf₀, rfl⟩ := Submodule.mem_map.1 hf₁
  choose h hh w805536 using fun v => Submodule.mem_map.1 (hh₁ v)
  simp only [AlgHom.toLinearMap_apply] at hs w805536
  have hlift : ∀ Q, w613272 f (w356441 τ Q) =
      C Polynomial.X * w807687 (w217164 f τ) (w395565 f Q) := by
    intro Q
    rw [w353022, w036728 f τ w184031.shift.base]
    simp only [w613272, w356441, map_mul, MvPolynomial.map_C, Polynomial.coe_mapRingHom,
        Polynomial.map_X,
      MvPolynomial.map_map]
    rw [show (Polynomial.mapRingHom (w395565 f (K := K)).toRingHom).comp Polynomial.C =
        Polynomial.C.comp (w395565 f (K := K)).toRingHom from RingHom.ext fun x =>
            Polynomial.map_C _]
  have hlead : ∀ v, w548576 (w ∘ f) (w217164 f τ (X v) - X v) ((w ∘ f) v - 1) := by
    intro v β hβ
    have h1 : w217164 f τ (X v) - X v =
        MvPolynomial.map (w395565 f (K := K)).toRingHom (τ (X (f v)) - X v) := by
      simp [w217164, map_sub]
    rw [h1] at hβ
    have := w184031.shift.lead v β (MvPolynomial.support_map_subset _ _ hβ)
    simp only [Function.comp_apply]
    omega
  have w477261 : Ideal.span ((U.map (w395565 f).toLinearMap :
      Submodule K (MvPolynomial φ (w951984 f K))) :
      Set (MvPolynomial φ (w951984 f K))) = ⊤ := by
    obtain ⟨R, hR, w221876, hRs⟩ := w184031.w537560
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (w542162 f w221876 hRs)
    rw [Submodule.map_coe, AlgHom.coe_toLinearMap, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ hR
  let G : Set (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    insert (w356441 τ f₀) (Set.range fun v => X v ^ a v + w356441 τ (h v))
  have hI0 : C Polynomial.X * w807687 (w217164 f τ) (w395565 f f₀) ∈ Ideal.span
      (w613272 f '' G) := by
    rw [← hlift]
    exact Ideal.subset_span ⟨_, Set.mem_insert _ _, rfl⟩
  have w704681 : ∀ v, X v ^ a v + C Polynomial.X * w807687 (w217164 f τ) (h₁ v) ∈ Ideal.span
      (w613272 f '' G) := by
    intro v
    rw [← w805536 v, ← hlift]
    have e : w613272 f (X v ^ a v + w356441 τ (h v)) =
        X v ^ a v + w613272 f (w356441 τ (h v)) := by
      simp [w613272]
    rw [← e]
    exact Ideal.subset_span ⟨_, Set.mem_insert_of_mem _ ⟨v, rfl⟩, rfl⟩
  obtain ⟨p, hp, hpI⟩ := w063794 (w ∘ f) g _ a s _ hg w184031.box
    (w080109 (w217164 f τ) (w184031.fg.map _))
    (w836072 (w217164 f τ) (w ∘ f) g a hg w184031.box hlead _ h₁ s hs _ hI0 w704681)
    (w108727 (w217164 f τ) (w ∘ f) g w477261)
  obtain ⟨M, w646646, hMs, hMI⟩ := w008660 f G p hp hpI
  exact ⟨f₀, hf₀, h, M, hh, w646646, hMs, hMI⟩

end w439130.w846084
