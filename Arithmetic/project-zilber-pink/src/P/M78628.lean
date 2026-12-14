import P.M36824

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w864864
open Matrix MvPolynomial NumberField w581521.w933418 w128585
open Subring (inclusion closure)
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {W : w128585 D C s K} {y y' : w295602 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : w427199 D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → w427199 D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : v921748 p} {H : w692049.w555103 s.N l}
variable {R R' Q : Type} [CommRing R] [CommRing R'] [CommRing Q]
theorem den {k : Type} [Field k] [NumberField k] (f : k →+* ℂ) (g : 𝓞 k →+* V) (e : ∀ a, (g a).1 = f a) (hp : p ≠ 0)
    (lt : V.valuation p < 1) (w : k) (m : f w ∈ V) : ∃ s b : 𝓞 k, IsUnit (g s) ∧ (s : k) * w = b := by
  let 𝔭 := (IsLocalRing.maximalIdeal V).comap g
  have n : 𝔭 ≠ ⊥ := fun z => Nat.cast_ne_zero.2 hp (z.le (show (p : 𝓞 k) ∈ 𝔭 from by
    rw [Ideal.mem_comap, map_natCast]; exact (V.valuation_lt_one_iff p).2 lt))
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 k) n (Localization.AtPrime 𝔭)
  obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 k) w
  have c0 : algebraMap _ k c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
  obtain ⟨r, h⟩ := ValuationRing.cond (algebraMap _ (Localization.AtPrime 𝔭) a) (algebraMap _ _ c)
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl r
  have u : IsUnit (g s) := IsLocalRing.notMem_maximalIdeal.1 s.2
  simp only [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul,
    (IsLocalization.injective _ 𝔭.primeCompl_le_nonZeroDivisors).eq_iff] at h
  rcases h with h | h <;> have h := congrArg (algebraMap _ k) h <;> rw [map_mul, map_mul] at h
  · have q : algebraMap _ k b * (algebraMap _ k a / algebraMap _ k c) = algebraMap _ k s.1 := by field_simp; linear_combination h
    exact ⟨b, s, isUnit_of_mul_isUnit_left (y := ⟨_, m⟩) (by
      rwa [show g b * ⟨_, m⟩ = g s from Subtype.ext ((congrArg (· * _) (e b)).trans
        ((f.map_mul _ _).symm.trans ((congrArg f q).trans (e s).symm)))]), q⟩
  · exact ⟨s, b, u, show algebraMap _ k s.1 * _ = algebraMap _ k b by field_simp; linear_combination -h⟩
theorem w230021 [IsDomain R] : IsDomain (R ⧸ Ideal.span {((0 : ℕ) : R)}) :=
  (Ideal.Quotient.isDomain_iff_prime _).2 (by rw [Nat.cast_zero, Ideal.span_singleton_zero]; exact Ideal.isPrime_bot)
variable (A : W.w706838 H N)
def w818866 (j) : 𝓞 K →+* W.S j := W.κ.codRestrict _ A.w011437
def w427920 (j : Fin W.n) (l : Fin (C.r 3)) : W.S j := ⟨W.f (W.i j) l, A.w618466 l⟩
def v568159 (j j' : Fin W.n) : W.S j := ⟨_, A.w612190 j'⟩
def w806917 (V : ValuationSubring ℂ) : 𝓞 K →+* V := ((algebraMap K ℂ).comp (algebraMap _ K)).codRestrict V fun a => by
  obtain ⟨c, x, -, z⟩ := A.w927159 a
  obtain ⟨c', m, e⟩ := w411931.1 (A.w751288 V a)
  rw [(algebraMap w340002 W.F).injective (e.trans z), x] at m
  exact m
theorem w825923 (μ : W.S j →+* R) : μ (v568159 A j j') = eval₂ (μ.comp (w818866 A j)) (μ ∘ w427920 A j) (W.U j') := by
  rw [← eval₂_comp_left]
  exact congrArg μ (Subtype.ext (eval₂_comp_left (W.S j).subtype (w818866 A j) (w427920 A j) (W.U j')).symm)
theorem w253927 : v568159 A j j * ⟨_, (A.w842204.1 le_rfl).2.2⟩ = 1 := Subtype.ext (mul_inv_cancel₀ (A.gen j).2.1)
theorem w956717 {μ ν : W.S j →+* R} (k : μ.comp (w818866 A j) = ν.comp (w818866 A j)) (f : μ ∘ w427920 A j = ν ∘ w427920 A j) : μ = ν := by
  have i : ∀ a b, b * a = 1 → μ b = ν b → μ a = ν a := fun a b e h => left_inv_eq_right_inv (a := μ b)
    (by rw [← map_mul, mul_comm, e, map_one]) (by rw [h, ← map_mul, e, map_one])
  refine w567926 (A.gen j).1 ?_
  rintro ⟨_, m⟩ ((⟨a, rfl⟩ | ⟨l, rfl⟩) | rfl | rfl)
  exacts [DFunLike.congr_fun k a, congrFun f l, i _ N (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne'))) (by simp),
    i _ _ (w253927 A) (by rw [w825923, w825923, k, f])]
include A
theorem w760722 (m : b ∈ S) (n : b ≠ 0) (e : T = w661122 S b m) (le : S ≤ T) {ε : T →+* ℂ} (h : W.w300491 y (ε.comp (inclusion le))) : W.w300491 y ε := by
  subst e
  rintro ⟨a, k, f⟩
  have u : ε ⟨b, le m⟩ ^ k ≠ 0 := pow_ne_zero _ ((IsUnit.of_mul_eq_one ⟨_, w116771 m⟩ (Subtype.ext (mul_inv_cancel₀ n))).map ε).ne_zero
  have := A.v964276 (h ⟨_, f⟩) ((h ⟨b, m⟩).pow k) u
  rwa [mul_div_cancel_left₀ _ (pow_ne_zero _ n), show (ε.comp (inclusion le)) ⟨_, f⟩ = ε ⟨b, le m⟩ ^ k * ε ⟨a, k, f⟩ by
    rw [← map_pow, ← map_mul]; rfl, show (ε.comp (inclusion le)) ⟨b, m⟩ = ε ⟨b, le m⟩ from rfl, mul_div_cancel_left₀ _ u] at this
theorem w039000 (w278648 : w877933) (δ : W.w704127 v M R) : Function.Injective δ.lam := (injective_iff_map_eq_zero _).2 fun a h => by
  have e := (w222108 A w278648 _).2 δ.w797567.w368920
  have q := (w278648 _ _ _ e).2.2.2.1 R δ.lam
  have := δ.w779923.2.1
  simpa using q.2 0 (q.1.1 δ.w779923.1) ⟨e, inferInstance, w230021⟩ ⟨δ.w779923.1, this, w230021⟩ a (h ▸ dvd_zero _)
variable (P : W.w022746 N v)
include P
theorem w747005 (δ : W.w704127 v M R) (ξ : R →+* Q) {I : Ideal Q} (h : (p : Q) ∈ I) (h' : ∀ a ∈ I, IsUnit (1 + a)) (a : 𝓞 K)
    (u : IsUnit (w806917 A v.V a)) : IsUnit ((ξ.comp δ.φ).comp (w818866 A _) a) := by
  have := A.fin.1
  have : NumberField K := {}
  have := (Ideal.Quotient.isDomain_iff_prime _).1 δ.w779923.2.2
  obtain ⟨x, y, e⟩ := δ.pt
  obtain ⟨c, i, m, f⟩ := ((Ideal.comap_isPrime (δ.φ.comp (w818866 A _)) (Ideal.span {(p : R)})).isMaximal fun z =>
    Nat.cast_ne_zero.2 P.pr.1.ne_zero (z.le (show (p : 𝓞 K) ∈ _ from by
      rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _))).exists_inv (x := a) fun m => by
    have := map_dvd x (Ideal.mem_span_singleton.1 m)
    rw [map_natCast, show x (δ.φ.comp (w818866 A _) a) = w806917 A v.V a from Subtype.ext ((e _).v584265 (A.w289787 e.v509008 a))] at this
    exact v.lt.ne ((v.V.valuation_eq_one_iff p).1 (isUnit_of_dvd_unit this u))
  have := h' _ (neg_mem (I.mem_of_dvd (map_dvd ξ (Ideal.mem_span_singleton.1 m)) ((map_natCast ξ p).symm ▸ h)))
  rw [show 1 + -ξ (δ.φ.comp (w818866 A _) i) = (ξ.comp δ.φ).comp (w818866 A _) (c * a) by rw [eq_sub_of_add_eq f, map_sub, map_one, sub_eq_add_neg]; rfl,
    map_mul] at this
  exact isUnit_of_mul_isUnit_right this
theorem w567548 (h : IsHausdorff (Ideal.span {(p : Q)}) Q) {μ ν : 𝓞 K →+* Q} (e : ∀ a, IsUnit (w806917 A v.V a) → IsUnit (μ a))
    (e' : ∀ a, IsUnit (w806917 A v.V a) → IsUnit (ν a)) : μ = ν := RingHom.ext fun a => sub_eq_zero.1 (v750018 h fun k => by
  have := A.fin.1
  have : NumberField K := {}
  obtain ⟨z, m⟩ := approx P k _ (a : K).2 (w806917 A v.V a).2
  obtain ⟨c, b, u, f⟩ := den (algebraMap K ℂ) (w806917 A v.V) (fun _ => rfl) P.pr.1.ne_zero v.lt ((a - z) / p ^ k) (by simpa using m)
  have p0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
  have g : (p : 𝓞 K) ^ k ∣ c * (a - z) := ⟨b, RingOfIntegers.ext (by
    simp only [map_mul, map_sub, map_pow, map_natCast, map_intCast]
    rw [← show algebraMap _ K c * _ = algebraMap _ K b from f]; field_simp)⟩
  have q : ∀ μ : 𝓞 K →+* Q, IsUnit (μ c) → (p : Q) ^ k ∣ μ a - z := fun μ u => u.dvd_mul_left.1 (by simpa using map_dvd μ g)
  simpa using dvd_sub (q μ (e c u)) (q ν (e' c u)))
omit A P in
theorem v892529 (w278648 : w877933) (w107538 : w951829) (glue : w635875) (push : w805170) (w918455 : w136927) (w754151 : w397094) (pt : v441779) (reg : w672629) : w811979 := by
  refine fun D C s K W l H N A p _ v P M R _ δ M' R' _ δ' => ⟨fun B _ I ξ w005195 w674330 w399631 w514551 w532452 h => ?_, fun d α η' x y k e h f a a' => ?_⟩
  · have e := A.w855678 δ.w797567.le δ'.j
    have n := A.w455429 (j' := δ'.j) w150567 (A.w096560 δ.j)
    have r := w981763 A P δ.w797567 δ'.j
    have w219224 := w567548 A P w532452 (w747005 A P δ ξ w399631 w514551) (w747005 A P δ' w005195 w399631 w514551)
    have c : ∀ l, w005195 (δ'.φ (w427920 A _ (W.i δ.j))) * ξ (δ.φ (w427920 A _ l)) = w005195 (δ'.φ (w427920 A _ l)) := fun l => by
      rw [mul_comm, h l _ _ 1 (w427920 A _ l) _ rfl (div_self (A.w096560 δ.j)).symm rfl rfl, map_one, map_one, one_mul]
    obtain ⟨ε, hε⟩ := w032528 _ n e le_sup_left (ξ.comp δ.lam) (by
      obtain ⟨m, q⟩ := A.w443571 δ'.j
      have := (IsUnit.of_mul_eq_one _ (w253927 A)).map (w005195.comp δ'.φ)
      rw [w825923, ← w219224, show w005195.comp δ'.φ ∘ w427920 A _ = _ from funext fun l => (c l).symm, q] at this
      exact (w825923 A (ξ.comp δ.φ)).symm ▸ isUnit_of_mul_isUnit_right this : IsUnit (ξ.comp δ.φ (v568159 A _ _)))
    have g : ∀ a, ε (inclusion r.le a) = ξ (δ.φ a) := fun a => DFunLike.congr_fun hε (inclusion δ.w797567.le a)
    have w : ε.comp (inclusion le_sup_right) = w005195.comp δ'.φ := w956717 A (RingHom.ext fun a => (g (w818866 A _ a)).trans (DFunLike.congr_fun w219224 a)) (funext fun l => by
      have := c (W.i δ'.j)
      rw [show w427920 A δ'.j (W.i δ'.j) = 1 from Subtype.ext (div_self (A.w096560 _)), map_one, map_one, ← g] at this
      refine ((one_mul _).symm.trans ?_).trans (c l)
      rw [← this, mul_assoc, ← g]
      exact congrArg _ ((ε.map_mul _ _).symm.trans (congrArg ε (Subtype.ext (w186820 (A.w096560 _) _)))))
    obtain ⟨Q₁, _, η₁, μ, ζ₁, g1, e1, rfl, rfl, -⟩ := push _ R _ δ.w779923.1 p _ _ B δ.lam _ I ξ ε P.pr.1 (w907203 _ n e le_sup_left) w674330 w399631 w514551 hε.symm
    obtain ⟨Q, _, η₂, η', ζ, g2, e2, rfl, rfl, -⟩ := push _ Q₁ _ g1.1 p _ _ B (μ.comp (inclusion le_sup_right)) δ'.φ I ζ₁ w005195 P.pr.1
      ((w222108 A w278648 _).1 δ'.w779923.1) w674330 w399631 w514551 w
    have w694113 : ∀ a, η₂ (η₁ (δ.lam a)) = η₂ (μ (inclusion le_sup_left a)) := fun a => congrArg η₂ (DFunLike.congr_fun e1 a)
    have w033666 : (η₂.comp η₁).comp δ.φ = (η₂.comp μ).comp (inclusion r.le) := RingHom.ext fun a => w694113 _
    obtain ⟨x, y, t, -⟩ := up δ A P w918455 pt (η₂.comp η₁) g2 1 (w631263 g2)
    have cc := fun a b => (reg D C s K W l H N A δ.j δ.j).2.1 1 (one_mem _) a b
    rw [Units.val_one, w086039, sup_idem] at cc
    exact ⟨Q, _, ⟨δ.j, _, r, δ.w073250, η₂.comp μ, _, w033666 ▸ g2, w033666 ▸ v187437 δ.iso _, x, y, w760722 A _ n e le_sup_left fun a =>
      (congrArg (w427383 v x) (w694113 a)) ▸ t a⟩, η₂.comp η₁, η', ζ, ⟨⟨1, w150567⟩, fun a => ⟨(A.w540514 a.1).symm ▸ le_sup_left (a := δ.S) a.2,
        (w694113 a).trans (congrArg (η₂.comp μ) (Subtype.ext (A.w540514 a.1).symm))⟩, fun a b => (cc a b).imp (r.le ·) (r.le ·)⟩, rfl, rfl,
      fun a b f => (DFunLike.congr_fun e2 a).symm.trans (congrArg (η₂.comp μ) (Subtype.ext f)), rfl, rfl⟩
  · have r := w576316 A P w278648 w107538 glue w754151 k h δ.w797567 e δ'.w797567
    obtain ⟨le, n1, w570428, w074350⟩ := w582744 (α := α) A w278648 δ'.w797567
    let μ := (η'.comp δ'.lam).comp (e721402 δ'.S (W.π α : W.F →+* W.F)).symm.toRingHom
    have a2 : W.w300491 y ((w427383 v x).comp μ) := fun b => by rw [← w782837 b]; exact (A.pull d α k y a.v509008 _ _).2 (a' _)
    have t := w809121 a.v509008 (sup_le a.le a2.le)
    have := δ.w779923.2.1
    obtain ⟨ν, e1, e2⟩ := (glue _ _ _ _ h.1 le n1 w570428 (w174529 A w278648 w107538 k h δ.w797567) w074350).2 R ℂ δ.lam μ (w427383 v x) _ (w039000 A w278648 δ)
      (RingHom.ext (by
        rintro ⟨_, b, m, rfl⟩
        exact (f ⟨b, m⟩ _ rfl).symm.trans (congrArg (η'.comp δ'.lam) ((e721402 δ'.S _).symm_apply_apply ⟨b, δ'.w797567.le m⟩).symm)))
      (a.v584265 (t.v163401 _)) (a2.v584265 (t.v163401 _))
    have w694113 : δ.φ = ν.comp (inclusion r.le) := RingHom.ext fun a => (DFunLike.congr_fun e1 _).symm
    have t' : W.w300491 y ((w427383 v x).comp ν) := w300491.v479243 (by rw [RingHom.comp_assoc, e1]; exact a) (by rw [RingHom.comp_assoc, e2]; exact a2)
    have le' : δ.S ≤ δ.S ⊔ W.pS α δ'.S := le_sup_left
    exact ⟨⟨δ.j, _, r, δ.w073250, ν, δ.g, w694113 ▸ δ.w779923, w694113 ▸ δ.iso, x, y, t'⟩, ⟨⟨d, k⟩, fun b => ⟨le_sup_right (a := δ.S) ⟨b, b.2, rfl⟩,
      (congrArg (η'.comp δ'.lam) ((e721402 δ'.S _).symm_apply_apply b).symm).trans (DFunLike.congr_fun e2 (e721402 δ'.S _ b)).symm⟩,
      fun a b => (h.2 a b).imp (le' ·) (le' ·)⟩, t', fun _ _ _ _ _ _ m => ⟨m.1, fun a => let ⟨b, c⟩ := m.2.1 a
        ⟨le' b, c.trans (DFunLike.congr_fun e1 _).symm⟩, fun a b => (m.2.2 a b).imp (le' ·) (le' ·)⟩⟩
end w581521.w167885.w864864
