module
public import P.M17216

@[expose] public section

noncomputable section
namespace w387988.w430892
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace w436414

abbrev w146929 (ρ : ι → MvPolynomial (Fin (r + 1)) k) (b : Fin (r + 1)) (R : Type) [CommRing R]
    [Algebra k R] : Type :=
  {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0}

private theorem w921451 {t : ℕ} {R : Type} [CommRing R] (ε : Option (Fin t × Bool)) :
    w989286 (1 : Fin t → Rˣ) ε = 1 := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [w989286]

section Universal
variable {T : w424533 ρ} {t : ℕ} {E : w436414 T t} (hT : ∀ j, T.w449565 j)
  (σ : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R], w146929 ρ b R → E.w300491 R)
  (hσ : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (x : w146929 ρ b R),
    T.w588642 (E.proj (σ b R x)) b x.1)
  (w428092 : ∀ (b : Fin (r + 1)) (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (x : w146929 ρ b R) (y : w146929 ρ b S), (∀ l, y.1 l = f (x.1 l)) →
    E.map f (σ b R x) = σ b S y)

include hT in
private theorem w036706 {b c : Fin (r + 1)} {R : Type} [CommRing R] [Algebra k R] {x : Fin (r + 1) → R}
    (hx : x b = 1 ∧ ∀ i, aeval x (ρ i) = 0) {u : R} (hu : u * x c = 1) :
    (fun l => u * x l) c = 1 ∧ ∀ i, aeval (fun l => u * x l) (ρ i) = 0 := by
  obtain ⟨P, hP⟩ := T.w360555 (hT b) hx.1 hx.2
  exact T.w400288 (T.smul (hT c) hP hu)

include hT in
private theorem w960936 (b c : Fin (r + 1)) :
    ∃ (V : Type) (_ : CommRing V) (_ : Algebra k V) (x : w146929 ρ b V) (y : w146929 ρ c V),
      (∀ l, x.1 l = x.1 c * y.1 l) ∧
      (∀ v : V, ∃ (p : MvPolynomial (Fin (r + 1)) k) (n : ℕ), aeval x.1 p = x.1 c ^ n * v) ∧
      ∀ (R : Type) [CommRing R] [Algebra k R] (x' : w146929 ρ b R) (y' : w146929 ρ c R),
        (∀ l, x'.1 l = x'.1 c * y'.1 l) → ∃ ψ : V →ₐ[k] R, ∀ l, ψ (x.1 l) = x'.1 l ∧ ψ (y.1 l) = y'.1 l := by
  classical
  let J : Ideal (MvPolynomial (Fin (r + 1)) k) := Ideal.span (insert (X b - 1) (Set.range ρ))
  let A := MvPolynomial (Fin (r + 1)) k ⧸ J
  let g : A := Ideal.Quotient.mk J (X c)
  let V := Localization.Away g
  let pt : Fin (r + 1) → V := fun l => algebraMap A V (Ideal.Quotient.mk J (X l))
  have w167635 : ∀ p, aeval pt p = algebraMap A V (Ideal.Quotient.mk J p) := fun p => by
    have h : (aeval pt : MvPolynomial (Fin (r + 1)) k →ₐ[k] V) =
        (IsScalarTower.toAlgHom k A V).comp (Ideal.Quotient.mkₐ k J) :=
      MvPolynomial.algHom_ext fun l => by simp [pt]; rfl
    exact DFunLike.congr_fun h p
  have hb : pt b = 1 := by
    show algebraMap A V (Ideal.Quotient.mk J (X b)) = 1
    rw [← map_one (algebraMap A V), ← map_one (Ideal.Quotient.mk J)]
    congr 1
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hρ : ∀ i, aeval pt (ρ i) = 0 := fun i => by
    have hmem : ρ i ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    rw [w167635, Ideal.Quotient.eq_zero_iff_mem.2 hmem, map_zero]
  let w : V := IsLocalization.Away.invSelf g
  have hw : w * pt c = 1 := by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf g
  refine ⟨V, inferInstance, inferInstance, ⟨pt, hb, hρ⟩, ⟨fun l => w * pt l, w036706 hT ⟨hb, hρ⟩ hw⟩, fun l => ?_,
    fun v => ?_, fun R _ _ x' y' hxy => ?_⟩
  · show pt l = pt c * (w * pt l)
    rw [← mul_assoc, mul_comm (pt c), hw, one_mul]
  · obtain ⟨⟨a, m⟩, w573381⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) v
    change IsLocalization.mk' V a m = v at w573381
    subst w573381
    obtain ⟨n, hn⟩ := m.2
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨p, n, ?_⟩
    show aeval pt p = pt c ^ n * _
    rw [w167635, ← IsLocalization.mk'_spec' V (Ideal.Quotient.mk J p) m, ← hn, map_pow]
  · have w441061 : J ≤ RingHom.ker (aeval x'.1 : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) := by
      rw [Ideal.span_le]
      rintro p (rfl | ⟨i, rfl⟩)
      · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_X, map_one]
        rw [x'.2.1, sub_self]
      · exact x'.2.2 i
    let φ : A →ₐ[k] R := Ideal.Quotient.liftₐ J (aeval x'.1) fun p hp => w441061 hp
    have hφ : ∀ p, φ (Ideal.Quotient.mk J p) = aeval x'.1 p := fun p => rfl
    have hu : IsUnit (φ g) := by
      rw [hφ, aeval_X]
      exact IsUnit.of_mul_eq_one (y'.1 b) (by rw [← hxy b, x'.2.1])
    let ψ : V →ₐ[k] R := IsLocalization.Away.liftAlgHom g hu
    have hψ : ∀ a, ψ (algebraMap A V a) = φ a := fun a => by simp [ψ]
    have w727385 : ∀ l, ψ (pt l) = x'.1 l := fun l => by
      show ψ (algebraMap A V _) = _
      rw [hψ, hφ, aeval_X]
    have hw' : ψ w * x'.1 c = 1 := by rw [← w727385 c, ← map_mul, hw, map_one]
    refine ⟨ψ, fun l => ⟨w727385 l, ?_⟩⟩
    show ψ (w * pt l) = y'.1 l
    rw [map_mul, w727385, hxy l]
    linear_combination (y'.1 l) * hw'

include hT hσ in
private theorem w860012 {b c : Fin (r + 1)} {R : Type} [CommRing R] [Algebra k R] (x : w146929 ρ b R)
    (y : w146929 ρ c R) (hxy : ∀ l, x.1 l = x.1 c * y.1 l) :
    ∃ s : Fin t → Rˣ, σ b R x - σ c R y = E.w208618 (.ofMul s) := by
  obtain ⟨P, hP⟩ := T.w360555 (hT b) x.2.1 x.2.2
  have hu : y.1 b * x.1 c = 1 := by rw [mul_comm, ← hxy, x.2.1]
  have hPc : T.w588642 P c y.1 := by
    have h := T.smul (hT c) hP hu
    convert h using 1
    funext l
    rw [Pi.smul_apply, smul_eq_mul, hxy l, ← mul_assoc, hu, one_mul]
  have h0 : E.proj (σ b R x - σ c R y) = 0 := by
    rw [map_sub, T.ext (hσ b R x) hP, T.ext (hσ c R y) hPc, sub_self]
  obtain ⟨s, hs⟩ := (E.exact _).1 h0
  exact ⟨s.toMul, hs.symm⟩

include w428092 in
private theorem w751932 {b c : Fin (r + 1)} {V R : Type} [CommRing V] [Algebra k V] [CommRing R]
    [Algebra k R] (ψ : V →ₐ[k] R) (x : w146929 ρ b V) (y : w146929 ρ c V) (x' : w146929 ρ b R)
    (y' : w146929 ρ c R) (hx : ∀ l, x'.1 l = ψ (x.1 l)) (hy : ∀ l, y'.1 l = ψ (y.1 l)) (s : Fin t → Vˣ)
    (s' : Fin t → Rˣ) (hs : σ b V x - σ c V y = E.w208618 (.ofMul s))
    (hs' : σ b R x' - σ c R y' = E.w208618 (.ofMul s')) (ε : Option (Fin t × Bool)) :
    w989286 s' ε = ψ (w989286 s ε) := by
  have h : E.w208618 (.ofMul s') = E.map ψ (E.w208618 (.ofMul s)) := by
    rw [← hs', ← hs, map_sub, w428092 b V R ψ x x' hx, w428092 c V R ψ y y' hy]
  rw [E.w365817] at h
  obtain rfl := Additive.ofMul.injective (E.w722683 h)
  exact w594591 (ψ : V →+* R) s ε

include hT hσ w428092 in
private theorem w125096 (b c : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    ∃ (n : ℕ) (A : MvPolynomial (Fin (r + 1)) k), ∀ (R : Type) [CommRing R] [Algebra k R] (x : w146929 ρ b R)
      (y : w146929 ρ c R), (∀ l, x.1 l = x.1 c * y.1 l) → ∀ s : Fin t → Rˣ,
      σ b R x - σ c R y = E.w208618 (.ofMul s) → aeval x.1 A = x.1 c ^ n * w989286 s ε := by
  obtain ⟨V, _, _, w139685, w491099, hrel, hnum, hlift⟩ := w960936 hT b c
  obtain ⟨w743629, w401429⟩ := w860012 hT σ hσ w139685 w491099 hrel
  obtain ⟨A, n, hA⟩ := hnum (w989286 w743629 ε)
  refine ⟨n, A, fun R _ _ x y hxy s hs => ?_⟩
  obtain ⟨ψ, hψ⟩ := hlift R x y hxy
  rw [w751932 σ w428092 ψ w139685 w491099 x y (fun l => (hψ l).1.symm) (fun l => (hψ l).2.symm) w743629 s w401429 hs ε,
    ← (hψ c).1, ← map_pow, ← map_mul, ← hA, comp_aeval_apply]
  exact congrArg (fun f => aeval f A) (funext fun l => (hψ l).1.symm)

include hT hσ w428092 in
private theorem w669802 (N₁ : ℕ)
    (A : Fin (r + 1) → Fin (r + 1) → Option (Fin t × Bool) → MvPolynomial (Fin (r + 1)) k)
    (hA : ∀ b c ε (R : Type) [CommRing R] [Algebra k R] (x : w146929 ρ b R) (y : w146929 ρ c R),
      (∀ l, x.1 l = x.1 c * y.1 l) → ∀ s : Fin t → Rˣ, σ b R x - σ c R y = E.w208618 (.ofMul s) →
      aeval x.1 (A b c ε) = x.1 c ^ N₁ * w989286 s ε)
    (b b' b'' : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    ∃ m : ℕ, ∀ (R : Type) [CommRing R] [Algebra k R] (x : w146929 ρ b R) (x' : w146929 ρ b' R),
      (∀ l, x.1 l = x.1 b' * x'.1 l) → ∀ s : Fin t → Rˣ, σ b R x - σ b' R x' = E.w208618 (.ofMul s) →
      x.1 b'' ^ m * (aeval x.1 (A b b'' ε) - x.1 b' ^ N₁ * aeval x'.1 (A b' b'' ε) * w989286 s ε) = 0 := by
  obtain ⟨V, _, _, w139685, w491099, hrel, -, hlift⟩ := w960936 hT b b'
  obtain ⟨w743629, w401429⟩ := w860012 hT σ hσ w139685 w491099 hrel
  let W := Localization.Away (w139685.1 b'')
  let φ : V →ₐ[k] W := IsScalarTower.toAlgHom k V W
  have w133902 : ∀ {c : Fin (r + 1)} (z : w146929 ρ c V),
      (fun l => φ (z.1 l)) c = 1 ∧ ∀ i, aeval (fun l => φ (z.1 l)) (ρ i) = 0 := fun z =>
    ⟨by simp [z.2.1], fun i => by rw [← comp_aeval_apply, z.2.2 i, map_zero]⟩
  let w : w146929 ρ b W := ⟨fun l => φ (w139685.1 l), w133902 w139685⟩
  let w' : w146929 ρ b' W := ⟨fun l => φ (w491099.1 l), w133902 w491099⟩
  let gi : W := IsLocalization.Away.invSelf (w139685.1 b'')
  have hgi : gi * w.1 b'' = 1 := by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _
  let z : w146929 ρ b'' W := ⟨fun l => gi * w.1 l, w036706 hT w.2 hgi⟩
  have w263212 : ∀ l, w.1 l = w.1 b' * w'.1 l := fun l => by
    show φ _ = φ _ * φ _
    rw [← map_mul, ← hrel]
  have hwz : ∀ l, w.1 l = w.1 b'' * z.1 l := fun l => by
    show w.1 l = w.1 b'' * (gi * w.1 l)
    rw [← mul_assoc, mul_comm (w.1 b''), hgi, one_mul]
  have w259278 : ∀ l, w'.1 l = w'.1 b'' * z.1 l := fun l => by
    show w'.1 l = w'.1 b'' * (gi * w.1 l)
    linear_combination (-(w'.1 b'') * gi) * w263212 l + (gi * w'.1 l) * w263212 b'' - (w'.1 l) * hgi
  obtain ⟨t₁, ht₁⟩ := w860012 hT σ hσ w z hwz
  obtain ⟨t₂, ht₂⟩ := w860012 hT σ hσ w' z w259278
  let w785121 : Fin t → Wˣ := fun j => Units.map (φ : V →* W) (w743629 j)
  have w217322 : σ b W w - σ b' W w' = E.w208618 (.ofMul w785121) := by
    have h : σ b W w - σ b' W w' = E.map φ (E.w208618 (.ofMul w743629)) := by
      rw [← w401429, map_sub, w428092 b V W φ w139685 w (fun l => rfl), w428092 b' V W φ w491099 w' (fun l => rfl)]
    rw [h, E.w365817]
  have ht : t₁ = w785121 * t₂ := by
    apply Additive.ofMul.injective
    apply E.w722683
    rw [← ht₁, ofMul_mul, map_add, ← w217322, ← ht₂, sub_add_sub_cancel]
  have w579418 : algebraMap V W (aeval w139685.1 (A b b'' ε) - w139685.1 b' ^ N₁ * aeval w491099.1 (A b' b'' ε) * w989286 w743629 ε)
      = 0 := by
    have e1 := hA b b'' ε W w z hwz t₁ ht₁
    have e2 := hA b' b'' ε W w' z w259278 t₂ ht₂
    have w033666 : φ (w989286 w743629 ε) = w989286 w785121 ε := (w594591 (φ : V →+* W) w743629 ε).symm
    change φ _ = 0
    rw [map_sub, map_mul, map_mul, map_pow, comp_aeval_apply, comp_aeval_apply, w033666]
    change aeval w.1 _ - w.1 b' ^ N₁ * aeval w'.1 _ * _ = 0
    rw [e1, e2, ht, w445042, w263212 b'']
    ring
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (w139685.1 b'')) W _).1 w579418
  refine ⟨m, fun R _ _ x x' hxx' s hs => ?_⟩
  obtain ⟨ψ, hψ⟩ := hlift R x x' hxx'
  have hx : x.1 = fun l => ψ (w139685.1 l) := funext fun l => (hψ l).1.symm
  have hx' : x'.1 = fun l => ψ (w491099.1 l) := funext fun l => (hψ l).2.symm
  have h := congrArg ψ hm
  rw [map_zero] at h
  simp only [map_mul, map_sub, map_pow, comp_aeval_apply] at h
  rw [w751932 σ w428092 ψ w139685 w491099 x x' (fun l => (hψ l).1.symm) (fun l => (hψ l).2.symm) w743629 s w401429 hs ε, hx, hx']
  exact h

end Universal

variable {T : w424533 ρ} {t : ℕ} {E : w436414 T t}

theorem w023067 (hT : ∀ j, T.w449565 j) (hE : E.w275534) : Nonempty E.v601116 := by
  choose σ hσ w428092 using hE
  choose n A hA using fun b c ε => w125096 hT σ hσ w428092 b c ε
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, ∀ b c ε, n b c ε ≤ N₁ :=
    ⟨Finset.univ.sup fun q : Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) => n q.1 q.2.1 q.2.2,
      fun b c ε => Finset.le_sup (f := fun q : Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) =>
        n q.1 q.2.1 q.2.2) (Finset.mem_univ (b, c, ε))⟩
  obtain ⟨A', hA', w317664⟩ : ∃ A' : Fin (r + 1) → Fin (r + 1) → Option (Fin t × Bool) → MvPolynomial (Fin (r + 1)) k,
      (∀ b c ε (R : Type) [CommRing R] [Algebra k R] (x : w146929 ρ b R) (y : w146929 ρ c R),
        (∀ l, x.1 l = x.1 c * y.1 l) → ∀ s : Fin t → Rˣ, σ b R x - σ c R y = E.w208618 (.ofMul s) →
        aeval x.1 (A' b c ε) = x.1 c ^ N₁ * w989286 s ε) ∧ ∀ b c, A' b c none = X c ^ N₁ := by
    refine ⟨fun b c ε => ε.elim (X c ^ N₁) fun e => X c ^ (N₁ - n b c (some e)) * A b c (some e),
      fun b c ε R _ _ x y hxy s hs => ?_, fun b c => rfl⟩
    rcases ε with _ | e
    · simp
    · show aeval x.1 (X c ^ (N₁ - n b c (some e)) * A b c (some e)) = _
      rw [map_mul, map_pow, aeval_X, hA b c (some e) R x y hxy s hs, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (hN₁ b c (some e))]
  choose m hm using fun b b' b'' ε => w669802 hT σ hσ w428092 N₁ A' hA' b b' b'' ε
  obtain ⟨M, hM, w426712⟩ : ∃ M, M ≠ 0 ∧ ∀ b b' b'' ε, m b b' b'' ε ≤ M :=
    ⟨(Finset.univ.sup fun q : Fin (r + 1) × Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) =>
      m q.1 q.2.1 q.2.2.1 q.2.2.2) + 1, Nat.succ_ne_zero _, fun b b' b'' ε =>
      (Finset.le_sup (f := fun q : Fin (r + 1) × Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) =>
        m q.1 q.2.1 q.2.2.1 q.2.2.2) (Finset.mem_univ (b, b', b'', ε))).trans (Nat.le_succ _)⟩
  refine ⟨{
    sec := σ
    w807773 := hσ
    w807209 := w428092
    N := N₁ + M
    H := fun b c ε => X c ^ M * A' b c ε
    w678778 := fun b c => ?_
    w034093 := ?_
    w056556 := ?_
    w622270 := ?_ }⟩
  · rw [w317664, ← pow_add, Nat.add_comm M N₁]
  · intro b R _ _ Q x hx ε
    have hxx : ∀ l, x l = x b * x l := fun l => by rw [(T.w400288 hx).1, one_mul]
    obtain ⟨s, hs⟩ := w860012 hT σ hσ ⟨x, T.w400288 hx⟩ ⟨x, T.w400288 hx⟩ hxx
    have hs1 : s = 1 := by
      apply Additive.ofMul.injective
      apply E.w722683
      rw [← hs, sub_self, ofMul_one, map_zero]
    have e := hA' b b ε R ⟨x, T.w400288 hx⟩ ⟨x, T.w400288 hx⟩ hxx s hs
    dsimp only at e
    rw [map_mul, map_pow, aeval_X, e, hs1, w921451, (T.w400288 hx).1]
    simp
  · intro b b' R _ _ Q x x' hx hx' s hs b'' ε
    have hxx : ∀ l, x l = x b' * x' l := fun l => congrFun (T.w928753 hx hx') l
    have e := hm b b' b'' ε R ⟨x, T.w400288 hx⟩ ⟨x', T.w400288 hx'⟩ hxx s hs
    dsimp only at e
    have e' : x b'' ^ M * (aeval x (A' b b'' ε) - x b' ^ N₁ * aeval x' (A' b' b'' ε) * w989286 s ε) = 0 := by
      rw [← Nat.sub_add_cancel (w426712 b b' b'' ε), pow_add, mul_assoc, e, mul_zero]
    simp only [map_mul, map_pow, aeval_X]
    rw [hxx b''] at e' ⊢
    linear_combination e'
  · intro b c L _ _ Q x hx hc ε
    simp only [map_mul, map_pow, aeval_X, hc, zero_pow hM, zero_mul]

end w436414
end w387988.w430892
