import Mathlib
import P.M83538

set_option autoImplicit false
noncomputable section
namespace w581521.w380013

section
variable {R C C' : Type} [CommRing R] [CommRing C] [CommRing C']

def w980378 (g : R →+* C') (π : C →+* C') : Subring (R × C) where
  carrier := {z | g z.1 = π z.2}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Prod.fst_mul, Prod.snd_mul, map_mul] at *
    rw [ha, hb]
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, map_add] at *
    rw [ha, hb]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, Prod.fst_neg, Prod.snd_neg, map_neg] at *
    rw [ha]

theorem w628311 (p m : ℕ) (t : Fin m → R) (hp : IsRegular (p : R))
    (f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}) (hf : f.Etale)
    (hft : ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i))
    (π : C →+* C') (hπ : Function.Surjective π) (hsq : ∀ a b, π a = 0 → π b = 0 → a * b = 0)
    (hpk : ∀ a, π a = 0 → (p : C) * a = 0) (g : R →+* C') (τ : Fin m → C)
    (hτ : ∀ i, π (τ i) = g (t i)) :
    ∃! g' : R →+* C, π.comp g' = g ∧ ∀ i, g' (t i) = τ i := by
  classical
  let A := MvPolynomial (Fin m) (ZMod p)
  let w494532 := R ⧸ Ideal.span {(p : R)}
  let D := w980378 g π
  let w270827 : D →+* R := (RingHom.fst R C).comp D.subtype
  have w888466 : ∀ z : D, g z.1.1 = π z.1.2 := fun z => z.2
  have w999100 : Function.Surjective w270827 := by
    intro r
    obtain ⟨c, hc⟩ := hπ (g r)
    exact ⟨⟨(r, c), hc.symm⟩, rfl⟩
  let Q := D ⧸ Ideal.span {(p : D)}
  let mkQ : D →+* Q := Ideal.Quotient.mk _
  let w129718 : R →+* w494532 := Ideal.Quotient.mk _
  have hle : Ideal.span {(p : D)} ≤ (Ideal.span {(p : R)}).comap w270827 := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    simp [Ideal.mem_span_singleton_self]
  let q : Q →+* w494532 := Ideal.quotientMap _ w270827 hle
  have hq : ∀ d, q (mkQ d) = w129718 (w270827 d) := fun d => rfl
  have hpQ : ((p : ℤ) : Q) = 0 := by
    rw [Int.cast_natCast, ← map_natCast mkQ p]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  let ψ : ZMod p →+* Q := (Ideal.Quotient.lift (Ideal.span {((p : ℕ) : ℤ)}) (Int.castRingHom Q) (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      simp only [map_mul, eq_intCast, hpQ, mul_zero])).comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom
  let d0 : Fin m → D := fun i => ⟨(t i, τ i), (hτ i).symm⟩
  let φ : A →+* Q := MvPolynomial.eval₂Hom ψ (fun i => mkQ (d0 i))
  have w249483 : ∀ i, φ (MvPolynomial.X i) = mkQ (d0 i) := fun i => MvPolynomial.eval₂Hom_X' _ _ _
  letI : Algebra A w494532 := f.toAlgebra
  letI : Algebra A Q := φ.toAlgebra
  haveI : Algebra.Etale A w494532 := hf
  have w600068 : q.comp φ = f := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun
        (Subsingleton.elim ((q.comp φ).comp MvPolynomial.C) (f.comp MvPolynomial.C)) r
    · intro i
      rw [RingHom.comp_apply, w249483, hq, hft]
      rfl
  let w255117 : Q →ₐ[A] w494532 := { q with commutes' := fun a => RingHom.congr_fun w600068 a }
  have hqs : Function.Surjective w255117 := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨d, rfl⟩ := w999100 r
    exact ⟨mkQ d, rfl⟩
  have w441061 : ∀ z : Q, q z = 0 → ∃ e : D, w270827 e = 0 ∧ z = mkQ e := by
    intro z hz
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective z
    have h0 : w129718 (w270827 d) = 0 := hz
    obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    obtain ⟨d', rfl⟩ := w999100 r'
    have w333658 : mkQ (d' * p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    refine ⟨d - d' * p, ?_, ?_⟩
    · rw [map_sub, map_mul, map_natCast, hr', sub_self]
    · show mkQ d = mkQ (d - d' * p)
      rw [map_sub, w333658, sub_zero]
  have hI2 : (RingHom.ker (w255117 : Q →+* w494532)) ^ 2 = ⊥ := by
    rw [sq, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    obtain ⟨e, he, rfl⟩ := w441061 a (RingHom.mem_ker.1 ha)
    obtain ⟨e', w681963, rfl⟩ := w441061 b (RingHom.mem_ker.1 hb)
    have h1 : e.1.1 = 0 := he
    have h2 : e'.1.1 = 0 := w681963
    have hee : e * e' = 0 := by
      apply Subtype.ext
      apply Prod.ext
      · show e.1.1 * e'.1.1 = 0
        rw [h1, zero_mul]
      · show e.1.2 * e'.1.2 = 0
        apply hsq
        · rw [← w888466 e, h1, map_zero]
        · rw [← w888466 e', h2, map_zero]
    rw [Ideal.mem_bot, ← map_mul, hee, map_zero]
  have hnil : IsNilpotent (RingHom.ker (w255117 : Q →+* w494532)) := ⟨2, by rw [hI2, Ideal.zero_eq_bot]⟩

  let w921429 : w494532 →ₐ[A] Q := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A w494532) w255117 hqs hnil
  have w336138 : ∀ y, q (w921429 y) = y := fun y =>
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A w494532) w255117 hqs hnil y
  have uD : ∀ d : D, w270827 d = 0 → mkQ d = 0 → d = 0 := by
    intro d h0 h1
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
    have w110546 : d.1.1 = 0 := h0
    have w456038 : (e * (p : D)).1.1 = e.1.1 * p := by simp
    have w475049 : (e * (p : D)).1.2 = e.1.2 * p := by simp
    have he1 : e.1.1 = 0 := by
      apply hp.1
      show (p : R) * e.1.1 = (p : R) * 0
      rw [mul_zero, mul_comm, ← w456038, he, w110546]
    have w441559 : (p : C) * e.1.2 = 0 := hpk _ (by rw [← w888466 e, he1, map_zero])
    apply Subtype.ext
    apply Prod.ext
    · exact w110546
    · show d.1.2 = 0
      rw [← he, w475049, mul_comm, w441559]
  have hex : ∀ r : R, ∃ d : D, w270827 d = r ∧ mkQ d = w921429 (w129718 r) := by
    intro r
    obtain ⟨e, he⟩ := Ideal.Quotient.mk_surjective (w921429 (w129718 r))
    have h1 : w129718 (r - w270827 e) = 0 := by
      rw [map_sub, ← hq e]
      show w129718 r - q (mkQ e) = 0
      rw [show mkQ e = w921429 (w129718 r) from he, w336138, sub_self]
    obtain ⟨r1, hr1⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
    obtain ⟨d1, rfl⟩ := w999100 r1
    have w333658 : mkQ (d1 * p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    refine ⟨e + d1 * p, ?_, ?_⟩
    · rw [map_add, map_mul, map_natCast, hr1]
      ring
    · rw [map_add, w333658, add_zero]
      exact he
  let s : R → D := fun r => Classical.choose (hex r)
  have hs1 : ∀ r, w270827 (s r) = r := fun r => (Classical.choose_spec (hex r)).1
  have w344415 : ∀ r, mkQ (s r) = w921429 (w129718 r) := fun r => (Classical.choose_spec (hex r)).2
  have w141672 : ∀ r (d : D), w270827 d = r → mkQ d = w921429 (w129718 r) → s r = d := by
    intro r d h1 h2
    exact sub_eq_zero.1 (uD _ (by rw [map_sub, hs1, h1, sub_self]) (by rw [map_sub, w344415, h2, sub_self]))
  let w980156 : R →+* D :=
    { toFun := s
      map_one' := w141672 1 1 (map_one _) (by rw [map_one, map_one, map_one])
      map_mul' := fun a b => w141672 (a * b) (s a * s b) (by rw [map_mul, hs1, hs1])
        (by rw [map_mul, map_mul, map_mul, w344415, w344415])
      map_zero' := w141672 0 0 (map_zero _) (by rw [map_zero, map_zero, map_zero])
      map_add' := fun a b => w141672 (a + b) (s a + s b) (by rw [map_add, hs1, hs1])
        (by rw [map_add, map_add, map_add, w344415, w344415]) }
  let g' : R →+* C := (RingHom.snd R C).comp (D.subtype.comp w980156)
  have w345067 : π.comp g' = g := by
    ext r
    show π (s r).1.2 = g r
    rw [← w888466 (s r)]
    exact congrArg g (hs1 r)
  have w467181 : ∀ i, s (t i) = d0 i := by
    intro i
    apply w141672 (t i) (d0 i) rfl
    rw [← hft i, ← w249483 i]
    exact (w921429.commutes (MvPolynomial.X i)).symm
  refine ⟨g', ⟨w345067, fun i => ?_⟩, ?_⟩
  · show (s (t i)).1.2 = τ i
    rw [w467181 i]
  rintro g1 ⟨hg1, w038255⟩
  let s1 : R →+* D := ((RingHom.id R).prod g1).codRestrict D (fun r => (RingHom.congr_fun hg1 r).symm)
  have w929881 : Ideal.span {(p : R)} ≤ RingHom.ker (mkQ.comp s1) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show mkQ (s1 p) = 0
    rw [map_natCast, map_natCast]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  let w668707 : w494532 →+* Q := Ideal.Quotient.lift _ (mkQ.comp s1) (fun a ha => w929881 ha)
  have w898209 : ∀ r, w668707 (w129718 r) = mkQ (s1 r) := fun r => rfl
  have w051955 : w668707.comp f = φ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun
        (Subsingleton.elim ((w668707.comp f).comp MvPolynomial.C) (φ.comp MvPolynomial.C)) r
    · intro i
      rw [RingHom.comp_apply, hft, w898209, w249483]
      congr 1
      exact Subtype.ext (Prod.ext rfl (w038255 i))
  let w217127 : w494532 →ₐ[A] Q := { w668707 with commutes' := fun a => RingHom.congr_fun w051955 a }
  have hA : w217127 = w921429 := by
    apply Algebra.FormallyUnramified.ext (RingHom.ker (w255117 : Q →+* w494532)) hnil
    intro y
    rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, sub_eq_zero]
    show q (w668707 y) = q (w921429 y)
    rw [w336138]
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    rfl
  ext r
  have h1 : s1 r = s r := by
    symm
    apply w141672 r (s1 r) rfl
    rw [← w898209]
    exact congrArg (fun u : w494532 →ₐ[A] Q => u (w129718 r)) hA
  show (s1 r).1.2 = (s r).1.2
  rw [h1]

theorem w036185 (p m : ℕ) (t : Fin m → R) (hp : IsRegular (p : R))
    (f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}) (hf : f.Etale)
    (hft : ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i))
    {B : Type} [CommRing B] (J₁ J₂ : Ideal B) (h21 : J₂ ≤ J₁) (hsq : J₁ * J₁ ≤ J₂)
    (w943276 : ∀ a ∈ J₁, (p : B) * a ∈ J₂) (τ : Fin m → B) (g : R →+* B ⧸ J₁)
    (hg : ∀ i, g (t i) = Ideal.Quotient.mk J₁ (τ i)) :
    ∃! h : R →+* B ⧸ J₂, (Ideal.Quotient.factor h21).comp h = g ∧
      ∀ i, h (t i) = Ideal.Quotient.mk J₂ (τ i) := by
  have w441061 : ∀ a : B ⧸ J₂, Ideal.Quotient.factor h21 a = 0 → ∃ a₀ ∈ J₁, a = Ideal.Quotient.mk J₂ a₀ := by
    intro a ha
    obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨a₀, ?_, rfl⟩
    rw [Ideal.Quotient.factor_mk] at ha
    exact Ideal.Quotient.eq_zero_iff_mem.1 ha
  refine w628311 p m t hp f hf hft (Ideal.Quotient.factor h21) (Ideal.Quotient.factor_surjective h21)
    ?_ ?_ g (fun i => Ideal.Quotient.mk J₂ (τ i)) (fun i => by rw [Ideal.Quotient.factor_mk, hg])
  · intro a b ha hb
    obtain ⟨a₀, ha₀, rfl⟩ := w441061 a ha
    obtain ⟨b₀, hb₀, rfl⟩ := w441061 b hb
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hsq (Ideal.mul_mem_mul ha₀ hb₀))
  · intro a ha
    obtain ⟨a₀, ha₀, rfl⟩ := w441061 a ha
    rw [← map_natCast (Ideal.Quotient.mk J₂) p, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (w943276 a₀ ha₀)
end

theorem w555661 : w557007 := by
  intro p m R _ t hR w029106 B _ I hI hpI x τ hτ
  obtain ⟨f, hf, hft⟩ := w029106
  haveI := hI
  have hp : IsRegular (p : R) := hR.1
  have hle : ∀ n : ℕ, I ^ (n + 1) ≤ I := fun n => Ideal.pow_le_self n.succ_ne_zero
  let P : ℕ → Prop := fun n => ∃! h : R →+* B ⧸ I ^ (n + 1),
    (Ideal.Quotient.factor (hle n)).comp h = x ∧ ∀ i, h (t i) = Ideal.Quotient.mk _ (τ i)
  have hcomp : ∀ {J₁ J₂ w072758 : Ideal B} (h₁ : J₁ ≤ J₂) (h₂ : J₂ ≤ w072758),
      (Ideal.Quotient.factor h₂).comp (Ideal.Quotient.factor h₁) = Ideal.Quotient.factor (h₁.trans h₂) := by
    intro J₁ J₂ w072758 h₁ h₂
    apply Ideal.Quotient.ringHom_ext
    ext b
    simp [Ideal.Quotient.factor_mk]
  have hP : ∀ n, P n := by
    intro n
    induction n with
    | zero =>
      have h := w036185 p m t hp f hf hft I (I ^ (0 + 1)) (hle 0) (by rw [zero_add, pow_one]; exact Ideal.mul_le_left)
        (fun a ha => by rw [zero_add, pow_one]; exact Ideal.mul_mem_left _ _ ha) τ x (fun i => (hτ i).symm)
      exact h
    | succ n ih =>
      obtain ⟨h₀, ⟨w923152, w273858⟩, w714995⟩ := ih
      have hl : I ^ (n + 1 + 1) ≤ I ^ (n + 1) := Ideal.pow_le_pow_right (by omega)
      obtain ⟨h, ⟨hh, ht⟩, hu⟩ := w036185 p m t hp f hf hft (I ^ (n + 1)) (I ^ (n + 1 + 1)) hl
        (by rw [← pow_add]; exact Ideal.pow_le_pow_right (by omega))
        (fun a ha => by rw [pow_succ']; exact Ideal.mul_mem_mul hpI ha) τ h₀ w273858
      refine ⟨h, ⟨?_, ht⟩, ?_⟩
      · rw [← hcomp hl (hle n), RingHom.comp_assoc, hh, w923152]
      · rintro h' ⟨h'x, h't⟩
        apply hu h'
        refine ⟨?_, h't⟩
        apply w714995
        refine ⟨?_, fun i => by rw [RingHom.comp_apply, h't, Ideal.Quotient.factor_mk]⟩
        rw [← RingHom.comp_assoc, hcomp hl (hle n), h'x]
  choose H hH w774246 using hP
  have w803135 : ∀ a b (hab : a ≤ b), (Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega) : I ^ (b + 1) ≤ I ^ (a + 1))).comp (H b) = H a := by
    intro a b hab
    apply w774246
    refine ⟨?_, fun i => by rw [RingHom.comp_apply, (hH b).2, Ideal.Quotient.factor_mk]⟩
    rw [← RingHom.comp_assoc, hcomp, (hH b).1]
  let F : (n : ℕ) → R →+* B ⧸ I ^ n := fun n =>
    (Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega) : I ^ (n + 1) ≤ I ^ n)).comp (H n)
  have hF : ∀ {a b : ℕ} (hab : a ≤ b), (Ideal.Quotient.factorPow I hab).comp (F b) = F a := by
    intro a b hab
    have e1 : Ideal.Quotient.factorPow I hab = Ideal.Quotient.factor (Ideal.pow_le_pow_right hab) :=
      Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)
    show _ = (Ideal.Quotient.factor _).comp (H a)
    rw [← w803135 a b hab, e1, ← RingHom.comp_assoc, ← RingHom.comp_assoc, hcomp, hcomp]
  let x' : R →+* B := IsAdicComplete.liftRingHom I F hF
  have hx' : ∀ n r, Ideal.Quotient.mk (I ^ (n + 1)) (x' r) = H n r := by
    intro n r
    rw [IsAdicComplete.mk_liftRingHom]
    rw [← w803135 n (n + 1) (by omega)]
  have w513887 : ∀ u v : B, (∀ n, Ideal.Quotient.mk (I ^ (n + 1)) u = Ideal.Quotient.mk (I ^ (n + 1)) v) → u = v := by
    intro u v huv
    apply sub_eq_zero.1
    apply IsHausdorff.haus hI.toIsHausdorff
    intro n
    rw [SModEq.zero]
    have hm : u - v ∈ I ^ n :=
      Ideal.pow_le_pow_right (by omega : n ≤ n + 1) (Ideal.Quotient.eq.1 (huv n))
    have := Submodule.smul_mem_smul hm (Submodule.mem_top : (1 : B) ∈ (⊤ : Submodule B B))
    rwa [smul_eq_mul (u - v) (1 : B), mul_one] at this
  have key : ∀ y : R →+* B, (Ideal.Quotient.mk I).comp y = x → (∀ i, y (t i) = τ i) → y = x' := by
    intro y hy w500833
    have w286368 : ∀ n, (Ideal.Quotient.mk (I ^ (n + 1))).comp y = H n := by
      intro n
      apply w774246
      refine ⟨?_, fun i => by rw [RingHom.comp_apply, w500833]⟩
      rw [← hy]
      rfl
    apply RingHom.ext
    intro r
    apply w513887
    intro n
    rw [hx', ← w286368 n]
    rfl
  refine ⟨x', ⟨?_, fun i => ?_⟩, fun y hy => key y hy.1 hy.2⟩
  · apply RingHom.ext
    intro r
    show Ideal.Quotient.factor (hle 0) (Ideal.Quotient.mk (I ^ (0 + 1)) (x' r)) = x r
    rw [hx' 0 r]
    exact RingHom.congr_fun (hH 0).1 r
  · apply w513887
    intro n
    rw [hx', (hH n).2 i]
end w581521.w380013
