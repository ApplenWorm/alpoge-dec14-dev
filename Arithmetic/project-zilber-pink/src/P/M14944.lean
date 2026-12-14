import Mathlib
import P.M71291

set_option autoImplicit false
noncomputable section
namespace w581521.v169275
open w581521.w397618

theorem w545856 {F : Type} [Field F] {ι : Type} (s : Finset ι) (r : ι → F)
    (e : ι → Derivation ℤ F F) (x : F) :
    (∑ a ∈ s, r a • e a) x = ∑ a ∈ s, r a * e a x := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply, ih,
    smul_eq_mul]

theorem w380781 {F Ω : Type} [Field F] [Field Ω] (φ : F →+* Ω) {n : ℕ}
    (d : Module.Basis (Fin n) F (Derivation ℤ F F)) (D : Derivation ℤ Ω Ω) :
    ∃ c : Fin n → Ω, ∀ f : F, D (φ f) = ∑ a, c a * φ (d a f) := by
  letI : Algebra F Ω := φ.toAlgebra
  let Λ : KaehlerDifferential ℤ F →ₗ[F] (Fin n → F) :=
    LinearMap.pi fun a => (d a).liftKaehlerDifferential
  have hΛ : ∀ f : F, Λ (KaehlerDifferential.D ℤ F f) = fun a => d a f := by
    intro f; funext a
    simp only [Λ, LinearMap.pi_apply, Derivation.liftKaehlerDifferential_comp_D]
  have w441061 : LinearMap.ker Λ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro ω hω
    have w264725 : ∀ μ : Module.Dual F (KaehlerDifferential ℤ F), μ ω = 0 := by
      intro μ
      have hμ : μ = ∑ a, d.repr (μ.compDer (KaehlerDifferential.D ℤ F)) a •
          (d a).liftKaehlerDifferential := by
        refine LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation ℤ F) (fun x => ?_)
        have h1 : μ (KaehlerDifferential.D ℤ F x) = (μ.compDer (KaehlerDifferential.D ℤ F)) x := rfl
        conv_lhs => rw [h1, ← d.sum_repr (μ.compDer (KaehlerDifferential.D ℤ F))]
        rw [w545856, LinearMap.sum_apply]
        simp only [LinearMap.smul_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
      rw [hμ, LinearMap.sum_apply]
      refine Finset.sum_eq_zero (fun a _ => ?_)
      rw [LinearMap.smul_apply]
      have e : (d a).liftKaehlerDifferential ω = Λ ω a := rfl
      rw [e, hω]; simp
    first
    | exact (Module.forall_dual_apply_eq_zero_iff F ω).1 w264725
    | exact (Module.forall_dual_apply_eq_zero_iff F).1 w264725
    | exact Module.eq_zero_of_forall_dual_eq_zero F w264725
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective Λ w441061
  let δ : Derivation ℤ F Ω := D.compAlgebraMap F
  refine ⟨fun a => δ.liftKaehlerDifferential (G (Pi.single a 1)), fun f => ?_⟩
  have e1 : D (φ f) = δ.liftKaehlerDifferential (KaehlerDifferential.D ℤ F f) := by
    rw [Derivation.liftKaehlerDifferential_comp_D]; rfl
  have e2 : KaehlerDifferential.D ℤ F f = G (Λ (KaehlerDifferential.D ℤ F f)) :=
    (LinearMap.congr_fun hG (KaehlerDifferential.D ℤ F f)).symm
  have w694113 : (fun a => d a f) = ∑ a, d a f • (Pi.single a (1 : F) : Fin n → F) := by
    funext b; simp [Finset.sum_apply, Pi.single_apply]
  rw [e1, e2, hΛ, w694113, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [map_smul, map_smul, Algebra.smul_def]
  exact mul_comm _ _

def w996553 {Ω : Type} [Field Ω] {n : ℕ} (y : Ω) (v : Fin n → Ω) (P : Matrix (Fin n) (Fin n) Ω) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Ω :=
  Matrix.of (Fin.cons (Fin.cons 1 v : Fin (n + 1) → Ω)
    (fun a => (Fin.cons 0 (fun b => y * P a b) : Fin (n + 1) → Ω)) : Fin (n + 1) → Fin (n + 1) → Ω)

def w384824 {Ω : Type} [Field Ω] {n : ℕ} (q : Ω) (w : Fin n → Ω) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Ω :=
  Matrix.of (Fin.cons (Fin.cons q (fun _ => 0) : Fin (n + 1) → Ω)
    (fun a => (Fin.cons (w a) (fun b => if a = b then 1 else 0) : Fin (n + 1) → Ω)) :
      Fin (n + 1) → Fin (n + 1) → Ω)

def w940951 {Ω : Type} [Field Ω] {n : ℕ} (u : Fin (n + 1) → Ω) (c : Fin (n + 1) → Fin n → Ω) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Ω :=
  Matrix.of fun i => (Fin.cons (u i) (c i) : Fin (n + 1) → Ω)

theorem w548800 {Ω : Type} [Field Ω] {n : ℕ} (y : Ω) (v : Fin n → Ω) (P : Matrix (Fin n) (Fin n) Ω) :
    (w996553 y v P).det = y ^ n * P.det := by
  have h0 : ∀ i : Fin n, w996553 y v P i.succ 0 = 0 := by intro i; simp [w996553]
  have hs : (w996553 y v P).submatrix (Fin.succAbove 0) Fin.succ = y • P := by
    ext a b; simp [w996553, Fin.succAbove_zero]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hs, Matrix.det_smul,
    Fintype.card_fin]
  simp [w996553]

theorem w930988 {Ω : Type} [Field Ω] {n : ℕ} (q : Ω) (w : Fin n → Ω) : (w384824 q w).det = q := by
  have h0 : ∀ j : Fin n, w384824 q w 0 j.succ = 0 := by intro j; simp [w384824]
  have hs : (w384824 q w).submatrix Fin.succ (Fin.succAbove 0) = 1 := by
    ext a b; simp [w384824, Fin.succAbove_zero, Matrix.one_apply]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hs, Matrix.det_one]
  simp [w384824]

theorem w060321 {Ω : Type} [Field Ω] {n : ℕ} (u u' : Fin (n + 1) → Ω) (c : Fin (n + 1) → Fin n → Ω)
    (q : Ω) (w : Fin n → Ω) (hu : ∀ i, u' i = u i * q + ∑ a, c i a * w a) :
    w940951 u' c = w940951 u c * w384824 q w := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun b => ?_) j
  · simp [w940951, w384824, hu]
  · simp [w940951, w384824]

theorem w084374 {F Ω : Type} [Field F] [Field Ω] (φ : F →+* Ω) {n : ℕ}
    (d : Fin n → Derivation ℤ F F) (D : Fin (n + 1) → Derivation ℤ Ω Ω)
    (c : Fin (n + 1) → Fin n → Ω) (hc : ∀ i f, D i (φ f) = ∑ a, c i a * φ (d a f))
    (Z : Fin (n + 1) → Ω) (s : Fin n → F) (w512847 : ∀ b, Z b.succ = Z 0 * φ (s b)) :
    (Matrix.of fun i b => D i (Z b)) = w940951 (fun i => D i (Z 0)) c *
      w996553 (Z 0) (fun b => φ (s b)) ((Matrix.of fun a b => d a (s b)).map φ) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun b => ?_) j
  · simp [w940951, w996553]
  · simp only [w940951, w996553, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Matrix.map_apply]
    rw [w512847 b, Derivation.leibniz, hc i, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    have e : ∀ x : Fin n, c i x * (Z 0 * φ (d x (s b))) = Z 0 * (c i x * φ (d x (s b))) :=
      fun x => by ring
    simp only [e]
    ring

theorem w975933 {F Ω : Type} [Field F] [Field Ω] (φ : F →+* Ω) {n : ℕ}
    (d : Module.Basis (Fin n) F (Derivation ℤ F F)) (D : Fin (n + 1) → Derivation ℤ Ω Ω)
    (Y Y' : Fin (n + 1) → Ω) (t t' : Fin n → F) (r : F)
    (ht : ∀ b, φ (t b) = Y b.succ / Y 0) (ht' : ∀ b, φ (t' b) = Y' b.succ / Y' 0)
    (hr : φ r = Y' 0 / Y 0) (h1 : (Matrix.of fun i b => D i (Y b)) = 1) :
    Y' 0 ^ (n + 1) * φ (Matrix.of fun a b => d a (t' b)).det =
      Y 0 ^ (n + 1) * φ (Matrix.of fun a b => d a (t b)).det *
        (Matrix.of fun i b => D i (Y' b)).det := by
  have w597482 : Y 0 ≠ 0 := by
    intro h0
    have e := congrFun (congrFun h1 0) 0
    simp [h0] at e
  choose c hc using fun i => w380781 φ d (D i)
  have key : ∀ (Z : Fin (n + 1) → Ω) (s : Fin n → F), Z 0 ≠ 0 → (∀ b, φ (s b) = Z b.succ / Z 0) →
      (Matrix.of fun i b => D i (Z b)).det =
        (w940951 (fun i => D i (Z 0)) c).det * (Z 0 ^ n * φ (Matrix.of fun a b => d a (s b)).det) := by
    intro Z s w019127 hs
    have w512847 : ∀ b, Z b.succ = Z 0 * φ (s b) := by
      intro b; rw [hs b, mul_div_left_comm, div_self w019127, mul_one]
    rw [w084374 φ d D c hc Z s w512847, Matrix.det_mul, w548800, RingHom.map_det]
    rfl
  have w492105 := key Y t w597482 ht
  rw [h1, Matrix.det_one] at w492105
  by_cases w644698 : Y' 0 = 0
  · have hz : (Matrix.of fun i b => D i (Y' b)).det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero 0 (fun i => by simp [w644698])
    rw [hz, w644698]; simp
  · have w876555 : Y' 0 = Y 0 * φ r := by rw [hr, mul_div_left_comm, div_self w597482, mul_one]
    have w244320 := key Y' t' w644698 ht'
    have hGK : w940951 (fun i => D i (Y' 0)) c =
        w940951 (fun i => D i (Y 0)) c * w384824 (φ r) (fun a => Y 0 * φ (d a r)) := by
      apply w060321
      intro i
      show D i (Y' 0) = D i (Y 0) * φ r +  ∑ a, c i a * (Y 0 * φ (d a r))
      rw [w876555, Derivation.leibniz, hc i, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
      have e : ∀ x : Fin n, c i x * (Y 0 * φ (d x r)) = Y 0 * (c i x * φ (d x r)) :=
        fun x => by ring
      simp only [e]; ring
    rw [hGK, Matrix.det_mul, w930988] at w244320
    rw [w244320, w876555]
    linear_combination ((Y 0 * φ r) ^ (n + 1) * φ (Matrix.of fun a b => d a (t' b)).det) * w492105

theorem w422911 (T : w534253) {f f' : T.R} (h : ∀ x, T.ev x f = T.ev x f') : f = f' := by
  by_contra w713276
  have h0 : f - f' ≠ 0 := sub_ne_zero.mpr w713276
  have hl : LinearIndepOn w340002 id ({f - f'} : Set T.R) := by
    first
    | exact LinearIndepOn.singleton h0
    | exact (linearIndepOn_singleton_iff w340002).mpr h0
  have hc := T.ind _ hl
  have hz : (fun x => T.ev x (f - f')) = 0 := by funext x; simp [map_sub, h x]
  exact LinearIndependent.ne_zero (⟨f - f', Set.mem_singleton _⟩ : ({f - f'} : Set T.R)) hc hz

theorem w903011 (T : w534253) {s : ℂˣ} {g : T.G} {Φ : T.R ≃ₐ[w340002] T.R} (hP : w497977 s g Φ) {j : ℕ} {f : T.R}
    (hf : T.v593690 j f) : T.v593690 j (Φ f) := by
  intro u x
  show T.ev (u • x) (Φ f) = u.1 ^ j * T.ev x (Φ f)
  rw [hP (u • x) f, hP x f, T.w067924 g u x, smul_smul, mul_comm s u, ← smul_smul]
  exact hf u (s • g • x)

theorem w603905 (T : w534253) {j : ℕ} {p q : T.R} (hp : T.v593690 j p) (hq : T.v593690 j q) :
    T.ι p / T.ι q ∈ T.φ.range := (T.w101846 _).2 ⟨j, p, q, hp, hq, rfl⟩

theorem w837977 (T : w534253) (Φ : T.R ≃+* T.R) (f : T.R) : T.ext Φ (T.ι f) = T.ι (Φ f) := by
  first
  | exact IsFractionRing.ringEquivOfRingEquiv_algebraMap Φ f
  | simp [w534253.ext, IsFractionRing.ringEquivOfRingEquiv_algebraMap]

theorem w377527 (T : w534253) (Φ : T.R ≃+* T.R) (p q : T.R) :
    T.ext Φ (T.ι p / T.ι q) = T.ι (Φ p) / T.ι (Φ q) := by
  rw [map_div₀, w837977, w837977]

theorem w723209 (T : w534253) (Φ : T.R ≃ₐ[w340002] T.R) (f : T.R) :
    T.ext Φ.toRingEquiv (T.ι f) = T.ι (Φ f) := w837977 T _ f

theorem w448359 (T : w534253) (Φ : T.R ≃ₐ[w340002] T.R) (p q : T.R) :
    T.ext Φ.toRingEquiv (T.ι p / T.ι q) = T.ι (Φ p) / T.ι (Φ q) := w377527 T _ p q

theorem w925167 (T : w534253) (Ψ : T.R ≃+* T.R) {s : ℂˣ} {a : w340002}
    (hΨ : ∀ x f, T.ev x (Ψ f) = T.ev (s • x) f) (ha : a.1 = s.1) {j : ℕ} {f : T.R}
    (hf : T.v593690 j f) : Ψ f = algebraMap w340002 T.R (a ^ j) * f := by
  apply w422911 T
  intro x
  rw [hΨ, map_mul (T.ev x), AlgHom.commutes, show T.ev (s • x) f = s.1 ^ j * T.ev x f from hf s x]
  simp [ha]

theorem w258966 (T : w534253) (Ψ : T.R ≃+* T.R) {s : ℂˣ} {a : w340002}
    (hΨ : ∀ x f, T.ev x (Ψ f) = T.ev (s • x) f) (ha : a.1 = s.1) :
    ∀ y ∈ T.φ.range, T.ext Ψ y = y := by
  intro y hy
  obtain ⟨j, p, q, hp, hq, rfl⟩ := (T.w101846 y).1 hy
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact s.ne_zero (by rw [← ha]; rfl)
  have w713276 : T.ι (algebraMap w340002 T.R (a ^ j)) ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω),
      map_ne_zero_iff _ (algebraMap w340002 T.R).injective]
    exact pow_ne_zero _ ha0
  rw [w377527, w925167 T Ψ hΨ ha hp, w925167 T Ψ hΨ ha hq, map_mul T.ι, map_mul T.ι,
    mul_div_mul_left _ _ w713276]

theorem w475794 (T : w534253) {s : ℂˣ} {g : T.G} {Φ : T.R ≃ₐ[w340002] T.R} {a : w340002} (hC : T.w878729)
    (hP : w497977 s g Φ) (ha : a.1 = s.1) (t t'' : Fin T.n → T.F)
    (ht : ∀ b, T.φ (t'' b) = T.ext Φ.toRingEquiv (T.φ (t b))) :
    T.ext Φ.toRingEquiv (T.w907786 t) = v990159 T a * T.w907786 t'' := by
  let Ψ : T.R ≃+* T.R := (T.ρ g).toRingEquiv.trans Φ.toRingEquiv
  have hΨ : ∀ x f, T.ev x (Ψ f) = T.ev (s • x) f := by
    intro x f
    show T.ev x (Φ (T.ρ g f)) = _
    rw [hP x (T.ρ g f), ← T.w067924 g s x, T.w231077]
  have hinv : ∀ f, T.ρ g (T.ρ g⁻¹ f) = f := by
    intro f
    first
    | simp
    | (show (T.ρ g * T.ρ g⁻¹) f = f; rw [← map_mul, mul_inv_cancel, map_one]; rfl)
  have hcomp : ∀ ω, T.ext Φ.toRingEquiv ω = T.ext Ψ (T.ext (T.ρ g⁻¹).toRingEquiv ω) := by
    intro ω
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := T.R) ω
    rw [w377527, w377527, w377527]
    show T.ι (Φ p) / T.ι (Φ q) = T.ι (Φ (T.ρ g (T.ρ g⁻¹ p))) / T.ι (Φ (T.ρ g (T.ρ g⁻¹ q)))
    rw [hinv, hinv]
  obtain ⟨-, w009678, hc3⟩ := hC g⁻¹
  have hfix := w258966 T Ψ hΨ ha
  have w526254 : ∀ b, T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (t b)) ∈ T.φ.range := by
    intro b
    obtain ⟨j, p, q, hp, hq, e⟩ := (T.w101846 _).1 (RingHom.mem_range_self T.φ (t b))
    rw [e, w377527]
    exact w603905 T (w009678 j p hp) (w009678 j q hq)
  have hvol : T.w907786 t'' = T.ext (T.ρ g⁻¹).toRingEquiv (T.w907786 t) :=
    hc3 t t'' fun b => by rw [ht b, hcomp, hfix _ (w526254 b)]
  rw [hcomp, ← hvol]
  simp only [w534253.w907786]
  rw [map_mul (T.ext Ψ), w837977, hfix _ (RingHom.mem_range_self T.φ _),
    w925167 T Ψ hΨ ha T.w450665.2, pow_one, map_mul T.ι]
  exact mul_assoc _ _ _

theorem w066199 : w412175 := by
  intro T m m' s g Φ s' g' Φ' a a' hC hP hP' ha ha' I I' D hD
  have hz : ∀ b, T.v593690 1 (Φ (m.z (I b))) := fun b => w903011 T hP (m.w617143 _)
  have hz' : ∀ b, T.v593690 1 (Φ' (m'.z (I' b))) := fun b => w903011 T hP' (m'.w617143 _)
  choose t ht using fun b : Fin T.n => RingHom.mem_range.1 (w603905 T (m.w617143 (I b.succ)) (m.w617143 (I 0)))
  choose t' ht' using fun b : Fin T.n =>
    RingHom.mem_range.1 (w603905 T (m'.w617143 (I' b.succ)) (m'.w617143 (I' 0)))
  choose u hu using fun b : Fin T.n => RingHom.mem_range.1 (w603905 T (hz b.succ) (hz 0))
  choose u' hu' using fun b : Fin T.n => RingHom.mem_range.1 (w603905 T (hz' b.succ) (hz' 0))
  obtain ⟨r, hr⟩ := RingHom.mem_range.1 (w603905 T (hz' 0) (hz 0))
  have w513829 : T.ι (Φ (m.J I)) = v990159 T a * (T.ι (Φ (m.z (I 0))) ^ (T.k * (T.n + 1)) * T.w907786 u) := by
    have e := congrArg (T.ext Φ.toRingEquiv) (m.jac I t ht)
    rw [w723209, map_mul (T.ext Φ.toRingEquiv), map_pow (T.ext Φ.toRingEquiv), w723209,
      w475794 T hC hP ha t u (fun b => by rw [hu b, ht b, w448359])] at e
    rw [e]; ring
  have hJ' : T.ι (Φ' (m'.J I')) =
      v990159 T a' * (T.ι (Φ' (m'.z (I' 0))) ^ (T.k * (T.n + 1)) * T.w907786 u') := by
    have e := congrArg (T.ext Φ'.toRingEquiv) (m'.jac I' t' ht')
    rw [w723209, map_mul (T.ext Φ'.toRingEquiv), map_pow (T.ext Φ'.toRingEquiv), w723209,
      w475794 T hC hP' ha' t' u' (fun b => by rw [hu' b, ht' b, w448359])] at e
    rw [e]; ring
  have core := w975933 T.φ T.d D (fun b => T.ι (Φ (m.z (I b)))) (fun b => T.ι (Φ' (m'.z (I' b))))
    u u' r hu hu' hr hD
  beta_reduce at core
  have hk := congrArg (· ^ T.k) core
  simp only [mul_pow] at hk
  rw [w513829, hJ']
  simp only [w534253.w907786, map_mul T.φ, map_pow T.φ]
  rw [pow_mul', pow_mul']
  linear_combination (v990159 T a * v990159 T a' * T.ι T.ν * T.φ ↑T.h) * hk

end w581521.v169275
