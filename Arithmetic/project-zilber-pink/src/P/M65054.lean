import Mathlib
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.v297605
open Ideal.Quotient
open Ideal (span)

variable {p : ℕ} {R S W A B T : Type} [CommRing R] [CommRing S] [CommRing W] [CommRing A] [CommRing B] [CommRing T]

variable (p) in
def w925012 (η : R →+* S) : Prop := ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → (p : B) ∈ I →
  ∀ (x : R →+* B) (y : S →+* B ⧸ I), y.comp η = (mk I).comp x → ∃! y' : S →+* B, (mk I).comp y' = y ∧ y'.comp η = x

theorem w925012.v584265 {η : R →+* S} (h : w925012 p η) {I : Ideal B} (c : IsAdicComplete I B) (hp : (p : B) ∈ I) {y y' : S →+* B}
    (e : ∀ s, y s - y' s ∈ I) (e' : y.comp η = y'.comp η) : y = y' :=
  (h B I c hp (y'.comp η) ((mk I).comp y') rfl).unique ⟨RingHom.ext fun s => Ideal.Quotient.eq.2 (e s), e'⟩ ⟨rfl, rfl⟩

theorem w925012.w758238 {η : R →+* S} (h : w925012 p η) {I : Ideal B} (c : IsAdicComplete I B) (hp : (p : B) ∈ I) (x : R →+* B) (y : S →+* B)
    (e : ∀ r, y (η r) - x r ∈ I) : ∃ y' : S →+* B, (∀ s, y' s - y s ∈ I) ∧ y'.comp η = x :=
  (h B I c hp x ((mk I).comp y) (RingHom.ext fun r => Ideal.Quotient.eq.2 (e r))).exists.imp fun _ k =>
    ⟨fun s => Ideal.Quotient.eq.1 (DFunLike.congr_fun k.1 s), k.2⟩

theorem w657245 {I : Ideal B} (h : IsNilpotent I) : IsAdicComplete I B := by
  obtain ⟨n, h⟩ := h
  have z : ∀ x y : B, x ≡ y [SMOD (I ^ n • ⊤ : Submodule B B)] → x = y := fun x y e => by
    rw [h, zero_smul] at e
    exact SModEq.bot.1 e
  exact { haus' := fun x e => z x 0 (e n)
          prec' := fun f e => ⟨f n, fun m => (le_total m n).elim (fun l => e l) fun l => z _ _ (e l) ▸ SModEq.rfl⟩ }

theorem v750018 {a x : T} (h : IsHausdorff (span {a}) T) (e : ∀ n, a ^ n ∣ x) : x = 0 :=
  IsHausdorff.haus h x fun n => by
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact e n

def w084172 (u : S →+* T) (D : S →+ T) : Prop := ∀ a b, D (a * b) = u a * D b + u b * D a

theorem w084172.v122109 {u : S →+* T} {D : S →+ T} (h : w084172 u D) : D 1 = 0 := by
  have := h 1 1
  rw [mul_one, u.map_one, one_mul] at this
  exact left_eq_add.1 this

def w084172.hom {u : S →+* T} {D : S →+ T} (h : w084172 u D) (z : ∀ a b, D a * D b = 0) : S →+* T where
  toFun s := u s + D s
  map_one' := by rw [h.v122109, map_one, add_zero]
  map_zero' := by rw [map_zero, map_zero, add_zero]
  map_add' a b := by rw [map_add, map_add]; ring
  map_mul' a b := by rw [h, map_mul]; linear_combination -z a b

theorem w925012.w107538 {η : R →+* S} (h : w925012 p η) (c : IsHausdorff (span {(p : T)}) T) {u : S →+* T} {D : S →+ T} (l : w084172 u D)
    (e : ∀ r, D (η r) = 0) (s : S) : D s = 0 := v750018 c fun n => by
  let Q := T ⧸ span {(p : T) ^ n}
  let q : T →+* DualNumber Q := (algebraMap Q (DualNumber Q)).comp (mk _)
  have l' : w084172 (q.comp u) ((AddMonoidHom.mulLeft DualNumber.eps).comp (q.toAddMonoidHom.comp D)) := fun a b => by
    show DualNumber.eps * q (D (a * b)) = q (u a) * (DualNumber.eps * q (D b)) + q (u b) * (DualNumber.eps * q (D a))
    rw [l, map_add, map_mul, map_mul]; ring
  have z : ∀ a b : DualNumber Q, DualNumber.eps * a * (DualNumber.eps * b) = 0 := fun a b => by
    rw [mul_mul_mul_comm, DualNumber.eps_mul_eps, zero_mul]
  have N : IsNilpotent (span {(p : DualNumber Q), DualNumber.eps}) :=
    (Ideal.FG.isNilpotent_iff_le_nilradical (Submodule.fg_span (Set.toFinite _))).2 (Ideal.span_le.2 (by
      rintro _ (rfl | rfl)
      · refine ⟨n, ?_⟩
        rw [← map_natCast q, ← map_pow]
        exact (congrArg (algebraMap Q (DualNumber Q)) (eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))).trans (map_zero _)
      · exact ⟨2, DualNumber.eps_pow_two⟩))
  have := h.v584265 (w657245 N) (Ideal.subset_span (.inl rfl)) (y := l'.hom fun _ _ => z _ _) (y' := q.comp u) (fun s => by
    show q (u s) + DualNumber.eps * q (D s) - q (u s) ∈ _
    rw [add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (.inr rfl))) (RingHom.ext fun r => by
      show q (u (η r)) + DualNumber.eps * q (D (η r)) = q (u (η r))
      rw [e, map_zero, mul_zero, add_zero])
  have k : DualNumber.eps * q (D s) = 0 := left_eq_add.1 (DFunLike.congr_fun this s).symm
  have k' := congrArg TrivSqZeroExt.snd k
  refine Ideal.mem_span_singleton.1 (eq_zero_iff_mem.1 ?_)
  simp [q] at k'
  exact k'

theorem w323419 (h : ∀ w : W, ∃ a b, w = a ^ p + p * b) (c : IsHausdorff (span {(p : T)}) T) {u : W →+* T}
    (δ : Derivation ℤ T T) (w : W) : δ (u w) = 0 := v750018 c fun n => by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, b, rfl⟩ := h w
    rw [map_add, map_pow, map_mul, map_natCast, map_add, δ.leibniz_pow, δ.leibniz, δ.map_natCast, smul_zero, add_zero,
      nsmul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_add, pow_succ']
    exact mul_dvd_mul_left _ (dvd_add ((ih a).mul_left _) (ih b))

variable {m : ℕ} {j : W →+* S} {t : Fin m → S}
section
open MvPolynomial

theorem w084172.v185148 {u : S →+* T} {D : S →+ T} (l : w084172 u D) (hj : ∀ w, D (j w) = 0) (ht : ∀ i, D (t i) = 0) (r) :
    D (eval₂Hom j t r) = 0 := by
  induction r using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C, hj]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul_X a i ha => rw [map_mul, l, ha, eval₂Hom_X', ht, mul_zero, mul_zero, add_zero]

def v248192 (d : Fin m → Derivation ℤ S S) (u : S →+* T) (c : Fin m → T) : S →+ T where
  toFun f := ∑ i, u (d i f) * c i
  map_zero' := by simp
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]

theorem w435270 (d : Fin m → Derivation ℤ S S) (u : S →+* T) (c : Fin m → T) : w084172 u (v248192 d u c) := fun a b => by
  show ∑ i, u (d i (a * b)) * c i = u a * ∑ i, u (d i b) * c i + u b * ∑ i, u (d i a) * c i
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

variable {d : Fin m → Derivation ℤ S S}

theorem v113546 (h : w925012 p (eval₂Hom j t)) (hd : ∀ i, (∀ w, d i (j w) = 0) ∧ ∀ l, d i (t l) = if i = l then 1 else 0)
    (c : IsHausdorff (span {(p : T)}) T) {u : S →+* T} {D : S →+ T} (l : w084172 u D) (hj : ∀ w, D (j w) = 0) (f : S) :
    D f = ∑ i, u (d i f) * D (t i) := by
  have l' : w084172 u (D - v248192 d u fun i => D (t i)) := fun a b => by
    simp only [AddMonoidHom.sub_apply, l a b, w435270 d u _ a b]; ring
  refine sub_eq_zero.1 (h.w107538 c l' (l'.v185148 (fun w => ?_) fun i => ?_) f)
  · show D (j w) - ∑ i, u (d i (j w)) * D (t i) = 0
    simp [hj, (hd _).1]
  · show D (t i) - ∑ l, u (d l (t i)) * D (t l) = 0
    simp [(hd _).2, apply_ite u]

theorem v511422 (h : w925012 p (eval₂Hom j t)) (hd : ∀ i, (∀ w, d i (j w) = 0) ∧ ∀ l, d i (t l) = if i = l then 1 else 0)
    {τ : Fin m → S} (hτ : IsUnit (Matrix.of fun i l => d i (τ l)).det) (I : Ideal B) (hI : I ^ 2 = ⊥) (hp : (p : B) = 0)
    (x : MvPolynomial (Fin m) W →+* B) (y : S →+* B ⧸ I) (e : y.comp (eval₂Hom j τ) = (mk I).comp x) :
    ∃! y' : S →+* B, (mk I).comp y' = y ∧ y'.comp (eval₂Hom j τ) = x := by
  have z : ∀ a ∈ I, ∀ b ∈ I, a * b = 0 := fun a ha b hb => Ideal.mem_bot.1 (hI ▸ pow_two I ▸ Ideal.mul_mem_mul ha hb)
  have un : ∀ u : S →+* B, IsUnit (Matrix.of fun i l => u (d i (τ l))).det := fun u => by
    have := hτ.map u
    rwa [RingHom.map_det] at this
  have w626790 : ∀ w, y (j w) = mk I (x (C w)) := fun w => (congrArg y (eval₂Hom_C j τ w)).symm.trans (DFunLike.congr_fun e (C w))
  refine existsUnique_of_exists_of_unique ?_ ?_
  · choose b hb using fun i => mk_surjective (y (t i))
    obtain ⟨u, ⟨u1, w780697⟩, -⟩ := h B I (w657245 ⟨2, hI⟩) (hp ▸ zero_mem I) (eval₂Hom (x.comp C) b) y
      (ringHom_ext (fun w => by simp [w626790]) fun i => by simp [hb])
    let M := Matrix.of fun i l => u (d i (τ l))
    let c := Matrix.vecMul (fun l => x (X l) - u (τ l)) M⁻¹
    have w151872 : ∀ f, v248192 d u c f ∈ I := fun f => I.sum_mem (t := Finset.univ) fun i _ => I.mul_mem_left (u (d i f)) (I.sum_mem
      (t := Finset.univ) (f := fun l => (x (X l) - u (τ l)) * M⁻¹ l i) fun l _ => I.mul_mem_right _
      (Ideal.Quotient.eq.1 (((DFunLike.congr_fun u1 (τ l)).trans ((congrArg y (eval₂Hom_X' j τ l)).symm.trans
        (DFunLike.congr_fun e (X l)))).symm)))
    have w335936 : Matrix.vecMul c M = fun l => x (X l) - u (τ l) := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (un u), Matrix.vecMul_one]
    refine ⟨(w435270 d u c).hom fun a b => z _ (w151872 a) _ (w151872 b), RingHom.ext fun s => ?_, ringHom_ext (fun w => ?_) fun l => ?_⟩
    · show mk I (u s + v248192 d u c s) = _
      rw [map_add, eq_zero_iff_mem.2 (w151872 s), add_zero]
      exact DFunLike.congr_fun u1 s
    · rw [RingHom.comp_apply, eval₂Hom_C]
      show u (j w) + ∑ i, u (d i (j w)) * c i = _
      simpa [(hd _).1] using DFunLike.congr_fun w780697 (C w)
    · rw [RingHom.comp_apply, eval₂Hom_X']
      show u (τ l) + ∑ i, u (d i (τ l)) * c i = _
      rw [← eq_sub_iff_add_eq', ← congrFun w335936 l]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rintro u v ⟨u1, w780697⟩ ⟨v1, v2⟩
  have w652669 : ∀ s, v s - u s ∈ I := fun s => Ideal.Quotient.eq.1 (DFunLike.congr_fun (v1.trans u1.symm) s)
  have l : w084172 u (v.toAddMonoidHom - u.toAddMonoidHom) := fun a b => by
    show v (a * b) - u (a * b) = u a * (v b - u b) + u b * (v a - u a)
    rw [map_mul, map_mul]; linear_combination z _ (w652669 a) _ (w652669 b)
  have k := v113546 h hd (by rw [hp, Ideal.span_singleton_zero]; infer_instance) l fun w => sub_eq_zero.2 (by
    simpa using DFunLike.congr_fun (v2.trans w780697.symm) (C w))
  have w450000 : Matrix.vecMul (fun i => v (t i) - u (t i)) (Matrix.of fun i l => u (d i (τ l))) = 0 := funext fun l =>
    ((Finset.sum_congr rfl fun i _ => mul_comm _ _).trans (k (τ l)).symm).trans (sub_eq_zero.2 (by
      simpa using DFunLike.congr_fun (v2.trans w780697.symm) (X l)))
  have w456038 : (fun i => v (t i) - u (t i)) = 0 := by
    rw [← Matrix.vecMul_one (fun i => v (t i) - u (t i)), ← Matrix.mul_nonsing_inv _ (un u), ← Matrix.vecMul_vecMul, w450000,
      Matrix.zero_vecMul]
  exact RingHom.ext fun s => (sub_eq_zero.1 ((k s).trans (Finset.sum_eq_zero fun i _ =>
    mul_eq_zero_of_right _ (congrFun w456038 i)))).symm
end

theorem w412706 (η : R →+* S) : span {(p : R)} ≤ (span {(p : S)}).comap η :=
  (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_comap.2 (by rw [map_natCast]; exact Ideal.mem_span_singleton_self _))

theorem w420786 (η : R →+* S) (c : W →+* R) (hW : (span {(p : W)}).IsMaximal) (hc : c.FiniteType)
    (hf : ((mk (span {(p : S)})).comp (η.comp c)).FiniteType)
    (h : ∀ (B : Type) [CommRing B] (I : Ideal B), I ^ 2 = ⊥ → (p : B) = 0 → ∀ (x : R →+* B) (y : S →+* B ⧸ I),
      y.comp η = (mk I).comp x → ∃! y' : S →+* B, (mk I).comp y' = y ∧ y'.comp η = x) :
    (Ideal.quotientMap _ η (w412706 (p := p) η)).Etale := by
  let := (Ideal.quotientMap _ η (w412706 (p := p) η)).toAlgebra
  have N : IsNoetherianRing (R ⧸ span {(p : R)}) := by
    let := Ideal.Quotient.field (span {(p : W)})
    let := (Ideal.quotientMap _ c (w412706 (p := p) c)).toAlgebra
    have : Algebra.FiniteType (W ⧸ span {(p : W)}) (R ⧸ span {(p : R)}) :=
      RingHom.FiniteType.of_comp_finiteType (f := mk _) (g := Ideal.quotientMap _ c (w412706 (p := p) c))
        ((RingHom.FiniteType.of_surjective _ mk_surjective).comp hc)
    exact Algebra.FiniteType.isNoetherianRing (W ⧸ span {(p : W)}) _
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.2 fun B _ _ I hI => ?_, RingHom.FinitePresentation.of_finiteType.1
    (RingHom.FiniteType.of_comp_finiteType (f := (mk _).comp c) hf)⟩
  have hp : (p : B) = 0 := by
    rw [← map_natCast ((algebraMap (R ⧸ span {(p : R)}) B).comp (mk _)), RingHom.comp_apply,
      eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
  refine (Function.bijective_iff_existsUnique _).2 fun y => ?_
  obtain ⟨u, ⟨u1, w780697⟩, w991243⟩ := h B I hI hp ((algebraMap _ B).comp (mk (span {(p : R)}))) (y.toRingHom.comp (mk _))
    (RingHom.ext fun r => y.commutes (mk _ r))
  refine ⟨⟨Ideal.Quotient.lift _ u fun a ha => ?_, fun r => ?_⟩, AlgHom.ext fun s => ?_, fun v w573381 => AlgHom.ext fun s => ?_⟩
  · obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, map_natCast, hp, zero_mul]
  · obtain ⟨r, rfl⟩ := mk_surjective r
    exact DFunLike.congr_fun w780697 r
  · obtain ⟨s, rfl⟩ := mk_surjective s
    exact DFunLike.congr_fun u1 s
  · obtain ⟨s, rfl⟩ := mk_surjective s
    exact DFunLike.congr_fun (w991243 (v.toRingHom.comp (mk _)) ⟨RingHom.ext fun s => DFunLike.congr_fun w573381 (mk _ s),
      RingHom.ext fun r => v.commutes (mk _ r)⟩) s

theorem w506710 {f : R →+* A} {g : A →+* B} (hf : f.Etale) (h : (g.comp f).Etale) : g.Etale := by
  algebraize [f, g, g.comp f]
  exact Algebra.Etale.of_restrictScalars R A B

section
open MvPowerSeries
theorem w933271 (h : w925012 p (MvPolynomial.eval₂Hom j t)) {P : Ideal A} (c : IsAdicComplete P A) (hp : (p : A) ∈ P)
    (c' : IsAdicComplete (P.comap (constantCoeff (σ := Fin m))) (MvPowerSeries (Fin m) A)) (z : S →+* A) :
    ∃! θ : S →+* MvPowerSeries (Fin m) A, θ.comp j = C.comp (z.comp j) ∧ constantCoeff.comp θ = z ∧ ∀ i, θ (t i) = C (z (t i)) + X i := by
  have hp' : (p : MvPowerSeries (Fin m) A) ∈ P.comap (constantCoeff (σ := Fin m)) := Ideal.mem_comap.2 (by rwa [map_natCast])
  refine existsUnique_of_exists_of_unique ?_ ?_
  · have e : constantCoeff.comp (MvPolynomial.eval₂Hom (C.comp (z.comp j)) fun i => C (z (t i)) + X i) =
        z.comp (MvPolynomial.eval₂Hom j t) := MvPolynomial.ringHom_ext (fun w => by simp) fun i => by simp
    obtain ⟨θ, a, b⟩ := h.w758238 c' hp' (MvPolynomial.eval₂Hom (C.comp (z.comp j)) fun i => C (z (t i)) + X i) (C.comp z) fun r =>
      Ideal.mem_comap.2 (by
        rw [map_sub, RingHom.comp_apply, constantCoeff_C]; exact Ideal.Quotient.eq.1 (congrArg _ (DFunLike.congr_fun e r).symm))
    refine ⟨θ, RingHom.ext fun w => by simpa using DFunLike.congr_fun b (MvPolynomial.C w), h.v584265 c hp (fun s => ?_)
      (by rw [RingHom.comp_assoc, b, e]), fun i => by simpa using DFunLike.congr_fun b (MvPolynomial.X i)⟩
    simpa using Ideal.mem_comap.1 (a s)
  rintro u v ⟨u1, w780697, w991243⟩ ⟨v1, v2, v3⟩
  refine h.v584265 c' hp' (fun s => Ideal.mem_comap.2 ?_) (MvPolynomial.ringHom_ext (fun w => ?_) fun i => by simp [w991243, v3])
  · rw [map_sub]; exact Ideal.Quotient.eq.1 (congrArg _ (DFunLike.congr_fun (w780697.trans v2.symm) s))
  · simpa using DFunLike.congr_fun (u1.trans v1.symm) w

theorem w175443 (θ : S →+* MvPowerSeries (Fin m) S) (h1 : θ.comp j = C.comp j) (h2 : constantCoeff.comp θ = RingHom.id S)
    (h3 : ∀ i, θ (t i) = C (t i) + X i) :
    ∃ d : Fin m → Derivation ℤ S S, ∀ i, (∀ w, d i (j w) = 0) ∧ ∀ l, d i (t l) = if i = l then 1 else 0 := by
  have e : ∀ a, constantCoeff (θ a) = a := DFunLike.congr_fun h2
  have e0 : ∀ i (a : S), pderiv i (C a : MvPowerSeries (Fin m) S) = 0 := fun i a => (pderiv i).map_algebraMap a
  refine ⟨fun i => Derivation.mk' (constantCoeff.toAddMonoidHom.comp ((pderiv i).toLinearMap.toAddMonoidHom.comp
    θ.toAddMonoidHom)).toIntLinearMap fun a b => ?_, fun i => ⟨fun w => ?_, fun l => ?_⟩⟩
  · show constantCoeff (pderiv i (θ (a * b))) = a * constantCoeff (pderiv i (θ b)) + b * constantCoeff (pderiv i (θ a))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, e, e]
  · show constantCoeff (pderiv i (θ (j w))) = 0
    rw [show θ (j w) = C (j w) from DFunLike.congr_fun h1 w, e0, map_zero]
  · show constantCoeff (pderiv i (θ (t l))) = _
    rw [h3, map_add, e0, zero_add, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, coeff_X]
    simp [Finsupp.single_left_inj]

theorem v807956 [IsNoetherianRing S] (h : w925012 p (MvPolynomial.eval₂Hom j t)) {z : S →+* W} (hz : z.comp j = RingHom.id W)
    {θ : S →+* MvPowerSeries (Fin m) W} (h1 : θ.comp j = C) (h2 : constantCoeff.comp θ = z) (h3 : ∀ i, θ (t i) = C (z (t i)) + X i)
    (dec : ∀ f : MvPowerSeries (Fin m) W, ∃ g : Fin m → MvPowerSeries (Fin m) W, f = C (constantCoeff f) + ∑ i, X i * g i)
    (ev : ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → ∀ (j : W →+* B) (τ : Fin m → B), (∀ i, τ i ∈ I) →
      ∃ f : MvPowerSeries (Fin m) W →+* B, (∀ c, f (C c) = j c) ∧ ∀ i, f (X i) = τ i)
    (J : Ideal S) (w513829 : (p : S) ∈ J) (r : S) (hr : θ r ∈ J.map θ) : ∃ s, z s = 1 ∧ s * r ∈ J := by
  have k : ∀ f, f - j (z f) ∈ RingHom.ker z := fun f => by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]; exact (DFunLike.congr_fun hz (z f)).symm
  have a : ∀ n, r ∈ J ⊔ RingHom.ker z ^ n := fun n => by
    let q := mk (J ⊔ RingHom.ker z ^ n)
    have c : IsAdicComplete ((RingHom.ker z).map q) _ := w657245 ⟨n, by
      rw [← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]; exact le_sup_right⟩
    obtain ⟨ψ, w997924, w693812⟩ := ev _ _ c (q.comp j) (fun i => q (t i - j (z (t i)))) fun i => Ideal.mem_map_of_mem _ (k _)
    have e : q = ψ.comp θ := h.v584265 c (by
      rw [← map_natCast q, eq_zero_iff_mem.2 (Ideal.mem_sup_left w513829)]; exact zero_mem _) (fun s => by
        obtain ⟨g, hg⟩ := dec (θ s)
        rw [RingHom.comp_apply, hg, map_add, w997924, ← sub_sub, map_sum, show constantCoeff (θ s) = z s from DFunLike.congr_fun h2 s]
        refine sub_mem ?_ (sum_mem fun i _ => ?_)
        · rw [RingHom.comp_apply, ← map_sub]; exact Ideal.mem_map_of_mem _ (k _)
        · rw [map_mul, w693812]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (k _)))
      (MvPolynomial.ringHom_ext (fun w => by simp [show θ (j w) = C w from DFunLike.congr_fun h1 w, w997924]) fun i => by
        simp [h3, w997924, w693812])
    have := Ideal.mem_map_of_mem ψ hr
    rw [Ideal.map_map, ← RingHom.comp_apply, ← e, (Ideal.map_eq_bot_iff_le_ker q).2 (by rw [Ideal.mk_ker]; exact le_sup_left)] at this
    exact eq_zero_iff_mem.1 this
  obtain ⟨⟨s, hs⟩, e⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff (RingHom.ker z) (mk J r)).1 ((Submodule.mem_iInf _).2 fun n => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (a n)
    rw [map_add, eq_zero_iff_mem.2 ha, zero_add, ← mul_one b]
    exact Submodule.smul_mem_smul hb (Submodule.mem_top (x := mk J 1)))
  refine ⟨1 - s, by rw [map_sub, map_one, hs, sub_zero], ?_⟩
  rw [sub_mul, one_mul]
  exact Ideal.Quotient.eq.1 e.symm
end
end w581521.w556393.v297605
