module
public import P.M43709
public import P.M74472

@[expose] public section

noncomputable section
namespace w439130.V.v817492.w339330
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V.w618655 w439130.V.v621234
open w439130.w966260.Core (v827334)
open w357961.w080701 (w702044)

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem w757447 (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

theorem w664148 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem w234243 [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, w757447]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, w664148, WittVector.shift_coeff,
            add_zero, ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)

theorem w938952 [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (w234243 hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu

theorem w958362 [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

end Witt

section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B)
  (c : γ → WittVector p (w702044 p))

abbrev w482132 (p s : ℕ) [Fact p.Prime] : Type := MvPolynomial (Fin s × ℕ) (w702044 p)

def w246098 : γ → w482132 p s := fun g => C ((c g).coeff 0)

def w589787 (p s : ℕ) [Fact p.Prime] : Fin s → w482132 p s := fun i => X (i, 0)

def w483732 : w482132 p s := w021680 (w246098 (s := s) c) (w589787 p s) 𝓜.dl

abbrev w509568 : Type := Localization.Away (w483732 𝓜 c)

def w641308 : Polynomial (w509568 𝓜 c) :=
  𝓜.W.map ((algebraMap (w482132 p s) (w509568 𝓜 c)).comp (w021680 (w246098 c) (w589787 p s)))

abbrev w024410 : Type := AdjoinRoot (w641308 𝓜 c)

def w561416 : w482132 p s →+* w024410 𝓜 c :=
  (AdjoinRoot.of (w641308 𝓜 c)).comp (algebraMap (w482132 p s) (w509568 𝓜 c))

def w328019 : γ → WittVector p (w024410 𝓜 c) :=
  fun g => WittVector.map (algebraMap (w702044 p) (w024410 𝓜 c)) (c g)

def w543462 : Fin s → WittVector p (w024410 𝓜 c) :=
  fun i => WittVector.mk p fun j => w561416 𝓜 c (X (i, j))

theorem w844112 (k : w702044 p) : w561416 𝓜 c (C k) = algebraMap (w702044 p) (w024410 𝓜 c) k := rfl

theorem w065993 {S : Type} [CommRing S] (μ : w509568 𝓜 c →+* S) (x : S) :
    (w641308 𝓜 c).eval₂ μ x =
      w930919 ((μ.comp (algebraMap (w482132 p s) (w509568 𝓜 c))) ∘ w246098 c)
        ((μ.comp (algebraMap (w482132 p s) (w509568 𝓜 c))) ∘ w589787 p s) x 𝓜.W := by
  unfold w641308 w930919
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, w629416]

theorem w157848 :
    w930919 (w561416 𝓜 c ∘ w246098 c) (w561416 𝓜 c ∘ w589787 p s)
      (AdjoinRoot.root (w641308 𝓜 c)) 𝓜.W = 0 := by
  have := w065993 𝓜 c (AdjoinRoot.of (w641308 𝓜 c))
    (AdjoinRoot.root (w641308 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm

theorem w311016 : IsUnit (w561416 𝓜 c (w483732 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (w483732 𝓜 c)).map (AdjoinRoot.of _)

theorem w294433 {I : Ideal (MvPolynomial γ ℤ)} (hc : w094771 I c) :
    w094771 I (w561416 𝓜 c ∘ w246098 c) :=
  w807605 ((w561416 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc

theorem w374980 {I : Ideal (MvPolynomial γ ℤ)} (hM : w072041 𝓜 I)
    (hc : w094771 I c) :
    IsUnit (w930919 (w561416 𝓜 c ∘ w246098 c) (w561416 𝓜 c ∘ w589787 p s)
      (AdjoinRoot.root (w641308 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd : IsUnit (w021680 (w561416 𝓜 c ∘ w246098 c) (w561416 𝓜 c ∘ w589787 p s) 𝓜.dl) := by
    rw [← w377777]; exact w311016 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * w930919 (w561416 𝓜 c ∘ w246098 c)
    (w561416 𝓜 c ∘ w589787 p s) (AdjoinRoot.root _) (𝓜.el f)) (w294433 𝓜 c hc) hd
    (w157848 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1

theorem w890927 {A : Type} [CommRing A] [Nontrivial A] (f : w702044 p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p

theorem w113608 :
    WittVector.constantCoeff ∘ w328019 𝓜 c = w561416 𝓜 c ∘ w246098 c := by
  funext g; simp [w328019, w246098, WittVector.map_coeff, w844112]

theorem w705845 :
    WittVector.constantCoeff ∘ w543462 𝓜 c = w561416 𝓜 c ∘ w589787 p s := by
  funext i; simp [w543462, w589787]

theorem w449601 {I : Ideal (MvPolynomial γ ℤ)} (hM : w072041 𝓜 I)
    (hc : w094771 I c) [Nontrivial (w024410 𝓜 c)] :
    ∃ (Θ : WittVector p (w024410 𝓜 c)) (v : Φ → WittVector p (w024410 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (w641308 𝓜 c) ∧
      w884527 𝓜 (w328019 𝓜 c) (w543462 𝓜 c) Θ v := by
  have : CharP (w024410 𝓜 c) p := w890927 ((w561416 𝓜 c).comp C)
  have w432456 : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (w024410 𝓜 c)),
      (w930919 (w328019 𝓜 c) (w543462 𝓜 c) θ a).coeff 0 =
        w930919 (w561416 𝓜 c ∘ w246098 c) (w561416 𝓜 c ∘ w589787 p s) (θ.coeff 0) a := by
    intro a θ
    have := w417466 WittVector.constantCoeff (w328019 𝓜 c) (w543462 𝓜 c) θ a
    rw [w113608, w705845] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (w021680 (w328019 𝓜 c) (w543462 𝓜 c) f).coeff 0 =
        w021680 (w561416 𝓜 c ∘ w246098 c) (w561416 𝓜 c ∘ w589787 p s) f := by
    intro f
    have := w377777 WittVector.constantCoeff (w328019 𝓜 c) (w543462 𝓜 c) f
    rw [w113608, w705845] at this
    exact this
  obtain ⟨Θ, hΘ, w423507⟩ := v621234.w567295.w364708 p (w024410 𝓜 c) 1
    (𝓜.W.map (w021680 (w328019 𝓜 c) (w543462 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (w641308 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := w432456 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (w641308 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, w157848] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := w432456 (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (w641308 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (w374980 𝓜 c hM hc))
  have hdl : IsUnit (w021680 (w328019 𝓜 c) (w543462 𝓜 c) 𝓜.dl) := by
    apply w958362
    rw [hat, ← w377777]
    exact w311016 𝓜 c
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * w930919 (w328019 𝓜 c) (w543462 𝓜 c) Θ (𝓜.el f),
    (w423507 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

theorem w869573 {S : Type} [CommRing S] [Algebra (w702044 p) S] {T : Fin s → WittVector p S}
    {Θ : WittVector p S} {v : Φ → WittVector p S}
    (w167635 : w884527 𝓜 (fun g => WittVector.map (algebraMap (w702044 p) S) (c g)) T Θ v) :
    ∃ φ : w024410 𝓜 c →+* S,
      (∀ q, φ (w561416 𝓜 c q) = eval₂ (algebraMap (w702044 p) S) (fun w842588 => (T w842588.1).coeff w842588.2) q) ∧
        φ (AdjoinRoot.root (w641308 𝓜 c)) = Θ.coeff 0 := by
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (w702044 p) S) (c g)
  let β₀ : w482132 p s →+* S := eval₂Hom (algebraMap (w702044 p) S) fun w842588 => (T w842588.1).coeff w842588.2
  have w746267 : β₀ ∘ w246098 c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, w246098, cS, WittVector.map_coeff]
  have w971392 : β₀ ∘ w589787 p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, w589787]
  have w675720 : IsUnit (β₀ (w483732 𝓜 c)) := by
    rw [w483732, w377777, w746267, w971392, ← w377777]
    exact w167635.1.map _
  let μ : w509568 𝓜 c →+* S := IsLocalization.Away.lift (w483732 𝓜 c) w675720
  have hμ : μ.comp (algebraMap (w482132 p s) (w509568 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ w675720
  have w432456 : (w641308 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [w065993, hμ, w746267, w971392]
    have := w417466 WittVector.constantCoeff cS T Θ 𝓜.W
    rw [w167635.2.1, map_zero] at this
    exact this.symm
  refine ⟨AdjoinRoot.lift μ (Θ.coeff 0) w432456, fun q => ?_, AdjoinRoot.lift_root w432456⟩
  simp only [w561416, RingHom.comp_apply, AdjoinRoot.lift_of]
  exact RingHom.congr_fun hμ q

end Universal

theorem w201548 {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra (w702044 p) S] [CommRing S']
    [Algebra (w702044 p) S'] {dep : ι → ℕ} (φ : S →+* S')
    (hf : ∀ k, φ (algebraMap (w702044 p) S k) = algebraMap (w702044 p) S' k) (z : w300491 p ι S) (Q : v129527 (w702044 p) dep) :
    ev (w702044 p) dep (fun l => WittVector.map φ (z l)) Q = φ (ev (w702044 p) dep z Q) := by
  simp only [ev, MvPolynomial.aeval_def, WittVector.map_coeff]
  rw [MvPolynomial.hom_eval₂]
  congr 1
  ext k
  exact (hf k).symm

end w439130.V.v817492.w339330
