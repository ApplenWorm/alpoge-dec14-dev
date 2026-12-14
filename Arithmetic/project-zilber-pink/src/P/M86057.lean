import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.E
open Ideal (span)
open Ideal.Quotient (mk mk_surjective eq_zero_iff_mem)
open scoped TensorProduct

abbrev I (p : ℕ) (A : Type) [CommRing A] : Ideal A := span {(p : A)}
variable {p : ℕ} {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
def w544874 (p : ℕ) (A : Type) [CommRing A] : Prop := IsRegular (p : A) ∧ IsAdicComplete (I p A) A
def w862183 (p : ℕ) (η : R →+* S) : Prop := ∃ f : R ⧸ I p R →+* S ⧸ I p S, f.Etale ∧ f.comp (mk _) = (mk _).comp η
def v463352 (p : ℕ) (φ : T →+* S) : Prop := (∀ s, ∃ z w, s = φ z + p * w) ∧ ∀ z, (p : S) ∣ φ z → (p : T) ∣ z
class v742983 : Prop where
  out : ∀ {A A' S : Type} [CommRing A] [CommRing A'] [CommRing S] (q : A →+* A'), Function.Surjective q → ∀ f : A' →+* S, f.Etale →
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra A T) (c : T →+* S), Algebra.Etale A T ∧ Function.Surjective c ∧
      c.comp (algebraMap A T) = f.comp q ∧ RingHom.ker c ≤ (RingHom.ker q).map (algebraMap A T)

theorem w552650 {x : A} : x ∈ I p A ↔ (p : A) ∣ x := Ideal.mem_span_singleton
theorem pm : (p : A) ∈ I p A := w552650.2 dvd_rfl
theorem v708161 {x : A} : mk (I p A) x = 0 ↔ (p : A) ∣ x := eq_zero_iff_mem.trans w552650
theorem w051981 {x y : A} : mk (I p A) x = mk (I p A) y ↔ (p : A) ∣ x - y := Ideal.Quotient.eq.trans w552650
theorem w269440 (f : A →+* B) {x : A} (h : (p : A) ∣ x) : (p : B) ∣ f x := map_natCast f p ▸ map_dvd f h
theorem w704658 (f : A →+* B) : (I p A).map f = I p B := by rw [Ideal.map_span, Set.image_singleton, map_natCast]
theorem v918797 {J : Ideal A} (h : (p : A) ∈ J) : (p : A ⧸ J) = 0 := by rw [← map_natCast (mk J), eq_zero_iff_mem.2 h]
theorem v750018 {J : Ideal A} (h : IsHausdorff J A) {x : A} (d : ∀ n, x ∈ J ^ n) : x = 0 :=
  h.haus x fun n => by simpa [SModEq.zero] using d n
theorem w461984 {J : Ideal A} (h : IsHausdorff J A) (m : (p : A) ∈ J) {x : A} (d : ∀ n, (p : A) ^ n ∣ x) : x = 0 :=
  v750018 h fun n => Ideal.mem_of_dvd _ (d n) (Ideal.pow_mem_pow m n)
theorem w544874.v750018 (h : w544874 p A) : IsHausdorff (I p A) A := h.2.toIsHausdorff
theorem v791575 {J : Ideal A} (h : IsAdicComplete J A) {x : A} (u : IsUnit (mk J x)) : IsUnit x :=
  haveI := isLocalHom_of_le_jacobson_bot J (IsAdicComplete.le_jacobson_bot J)
  IsUnit.of_map _ _ u

def v040221 (p : ℕ) (f : A →+* B) : A ⧸ I p A →+* B ⧸ I p B :=
  Ideal.Quotient.lift _ ((mk _).comp f) fun _ h => v708161.2 (w269440 f (w552650.1 h))
theorem w342353 (f : A →+* B) (g : B →+* T) : v040221 p (g.comp f) = (v040221 p g).comp (v040221 p f) := Ideal.Quotient.ringHom_ext rfl
theorem w033338 {η : R →+* S} : w862183 p η ↔ (v040221 p η).Etale :=
  ⟨fun ⟨f, a, b⟩ => (Ideal.Quotient.ringHom_ext b : f = v040221 p η) ▸ a, fun h => ⟨_, h, rfl⟩⟩
theorem w862183.comp {f : A →+* B} {g : B →+* T} (a : w862183 p f) (b : w862183 p g) : w862183 p (g.comp f) :=
  w033338.2 (w342353 f g ▸ RingHom.Etale.stableUnderComposition _ _ (w033338.1 a) (w033338.1 b))
theorem v193183 {f : A →+* B} {g : B →+* T} (a : f.Etale) (b : (g.comp f).Etale) : g.Etale := by
  algebraize [f, g, g.comp f]
  exact Algebra.Etale.of_restrictScalars A B T
theorem w862183.v290810 {f : A →+* B} {g : B →+* T} (a : w862183 p f) (b : w862183 p (g.comp f)) : w862183 p g :=
  w033338.2 (v193183 (w033338.1 a) (w342353 f g ▸ w033338.1 b))
theorem w930330 {φ : T →+* S} : v463352 p φ ↔ Function.Bijective (v040221 p φ) := by
  refine ⟨fun h => ⟨(injective_iff_map_eq_zero _).2 fun a e => ?_, fun s => ?_⟩, fun h => ⟨fun s => ?_, fun z d => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := mk_surjective a
    exact v708161.2 (h.2 a (v708161.1 e))
  · obtain ⟨s, rfl⟩ := mk_surjective s
    obtain ⟨z, w, rfl⟩ := h.1 s
    exact ⟨mk _ z, (w051981.2 ⟨w, add_sub_cancel_left _ _⟩).symm⟩
  · obtain ⟨z, e⟩ := h.2 (mk _ s)
    obtain ⟨z, rfl⟩ := mk_surjective z
    obtain ⟨w, e⟩ := w051981.1 e.symm
    exact ⟨z, w, eq_add_of_sub_eq' e⟩
  · exact v708161.1 ((injective_iff_map_eq_zero _).1 h.1 _ (v708161.2 d))
theorem v463352.w368920 {φ : T →+* S} (h : v463352 p φ) : w862183 p φ := w033338.2 (.of_bijective (w930330.1 h))
theorem w723427 [Algebra R T] [Algebra.Etale R T] : w862183 p (algebraMap R T) := by
  have : Algebra.Etale (R ⧸ I p R) (T ⧸ (I p R).map (algebraMap R T)) :=
    .of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor T (I p R)).symm
  exact ⟨(Ideal.quotEquivOfEq (w704658 _)).toRingHom.comp (algebraMap _ (T ⧸ (I p R).map (algebraMap R T))),
    RingHom.Etale.stableUnderComposition _ _ (RingHom.etale_algebraMap.2 this) (.of_bijective (RingEquiv.bijective _)), rfl⟩

theorem v434556 {φ : T →+* S} (s : ∀ r, ∃ z w, r = φ z + p * w) (n : ℕ) (r : S) : ∃ z w, r = φ z + p ^ n * w := by
  induction n with
  | zero => exact ⟨0, r, by simp⟩
  | succ n ih =>
    obtain ⟨z, w, rfl⟩ := ih
    obtain ⟨z', w, rfl⟩ := s w
    exact ⟨z + p ^ n * z', w, by simp only [map_add, map_mul, map_pow, map_natCast]; ring⟩
theorem w534801 {φ : T →+* S} (reg : IsRegular (p : S)) (i : ∀ z, (p : S) ∣ φ z → (p : T) ∣ z) (n : ℕ) :
    ∀ z, (p : S) ^ n ∣ φ z → (p : T) ^ n ∣ z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rintro z ⟨w, e⟩
    obtain ⟨z, rfl⟩ := i z ⟨p ^ n * w, by rw [e]; ring⟩
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at e
    exact pow_succ' (p : T) n ▸ mul_dvd_mul_left _ (ih z ⟨w, reg.1 e⟩)
theorem w684590 {φ : T →+* S} (s : ∀ r, ∃ z w, r = φ z + p * w) {J : Ideal B} (h : IsHausdorff J B) (m : (p : B) ∈ J) (D : S →+ B)
    (e : ∀ z, D (φ z) = 0) (r : S) : D r = 0 := w461984 h m fun n => by
  obtain ⟨z, w, rfl⟩ := v434556 s n r
  exact ⟨D w, by rw [map_add, e, zero_add, ← Nat.cast_pow, ← Nat.cast_pow, ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]⟩
theorem w855606 {φ : T →+* S} (s : ∀ r, ∃ z w, r = φ z + p * w) {J : Ideal B} (h : IsHausdorff J B) (m : (p : B) ∈ J) {g g' : S →+* B}
    (e : g.comp φ = g'.comp φ) : g = g' := RingHom.ext fun r => sub_eq_zero.1
  (w684590 s h m (g.toAddMonoidHom - g'.toAddMonoidHom) (fun z => sub_eq_zero.2 (DFunLike.congr_fun e z)) r)
theorem w243699 {J : Ideal B} {n : ℕ} (h : J ^ n = ⊥) : IsAdicComplete J B where
  haus' x d := by simpa [SModEq.zero, h] using d n
  prec' f c := ⟨f n, fun k => (le_total k n).elim c fun l => by
    have := c l
    rw [h, Submodule.bot_smul, SModEq.bot] at this
    rw [this]⟩
theorem w912231 (J : Ideal B) (n : ℕ) : IsAdicComplete (J.map (mk (J ^ n))) (B ⧸ J ^ n) :=
  w243699 (n := n) (by rw [← Ideal.map_pow, Ideal.map_quotient_self])
theorem v236714 (f : T →+* S) (s : Function.Surjective f) (g : T →+* B) (h : ∀ z, f z = 0 → g z = 0) : ∃ k : S →+* B, k.comp f = g :=
  ⟨_, f.liftOfSurjective_comp s ⟨g, h⟩⟩
theorem v973109 {φ : T →+* S} (reg : IsRegular (p : S)) (i : v463352 p φ) {J : Ideal B} (h : IsAdicComplete J B) (m : (p : B) ∈ J)
    (ψ : T →+* B) : ∃! g : S →+* B, g.comp φ = ψ := by
  have : ∀ n, ∃ g : S →+* B ⧸ J ^ n, g.comp φ = (mk _).comp ψ := fun n =>
    (v236714 ((mk (span {(p : S) ^ n})).comp φ) (fun r => by
      obtain ⟨r, rfl⟩ := mk_surjective r
      obtain ⟨z, w, rfl⟩ := v434556 i.1 n r
      exact ⟨z, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨w, add_sub_cancel_left _ _⟩)).symm⟩)
      ((mk (J ^ n)).comp ψ) fun z d => eq_zero_iff_mem.2 (by
        obtain ⟨w, rfl⟩ := w534801 reg i.2 n z (Ideal.mem_span_singleton.1 (eq_zero_iff_mem.1 d))
        rw [map_mul, map_pow, map_natCast]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow m n))).elim fun k e => ⟨k.comp (mk _), e⟩
  choose g hg using this
  have c : ∀ {a b : ℕ} (l : a ≤ b), (Ideal.Quotient.factorPow J l).comp (g b) = g a := fun l =>
    w855606 i.1 (w912231 J _).toIsHausdorff (map_natCast (mk (J ^ _)) p ▸ Ideal.mem_map_of_mem _ m) (by rw [RingHom.comp_assoc, hg, hg]; rfl)
  have e : (IsAdicComplete.liftRingHom J g c).comp φ = ψ := RingHom.ext fun z => sub_eq_zero.1 (v750018 h.toIsHausdorff fun n =>
    Ideal.Quotient.eq.1 ((IsAdicComplete.mk_liftRingHom J g c n _).trans (DFunLike.congr_fun (hg n) z)))
  exact ⟨_, e, fun y e' => w855606 i.1 h.toIsHausdorff m (e'.trans e.symm)⟩

theorem w619158 (reg : IsRegular (p : T)) : ∃ (B : Type) (_ : CommRing B) (i : T →+* B), w544874 p B ∧ v463352 p i := by
  have fg : (I p T).FG := Submodule.fg_span_singleton _
  have c := AdicCompletion.isAdicComplete_self _ fg
  have k := AdicCompletion.ker_evalOneₐ_eq_map _ fg
  rw [w704658] at c k
  have s : ∀ r, ∃ z w, r = algebraMap T (AdicCompletion (I p T) T) z + p * w := fun r => by
    obtain ⟨z, e⟩ := mk_surjective (AdicCompletion.evalOneₐ _ r)
    obtain ⟨w, e⟩ := w552650.1 (k.le (show AdicCompletion.evalOneₐ _ (r - algebraMap T _ z) = 0 by
      rw [map_sub, AlgHom.commutes, ← e]; exact sub_self _))
    exact ⟨z, w, eq_add_of_sub_eq' e⟩
  refine ⟨AdicCompletion (I p T) T, inferInstance, algebraMap T _, ⟨isRegular_iff_mem_nonZeroDivisors.2
    (mem_nonZeroDivisors_iff_left.2 fun x e => w461984 (p := p) c.toIsHausdorff pm fun n => ?_), c⟩,
    s, fun z d => v708161.1 (((AdicCompletion.evalOneₐ (I p T)).commutes z).symm.trans (k.ge (w552650.2 d)))⟩
  obtain ⟨z, w, rfl⟩ := v434556 s n x
  have := congrArg (AdicCompletion.evalₐ (I p T) (n + 1)) e
  rw [mul_add, ← mul_assoc, ← pow_succ', map_add, map_mul, map_mul, map_pow, map_natCast, AlgHom.commutes, map_zero,
    ← map_natCast (mk (I p T ^ (n + 1))), ← map_pow, eq_zero_iff_mem.2 (Ideal.pow_mem_pow pm _), zero_mul, add_zero,
    Ideal.Quotient.algebraMap_eq, ← map_mul, eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
  obtain ⟨v, e⟩ := this
  rw [pow_succ', mul_assoc] at e
  rw [reg.1 e, map_mul, map_pow, map_natCast, ← mul_add]
  exact dvd_mul_right _ _
theorem w692596 [Algebra A T] [Module.Flat A T] {a : A} (h : IsRegular a) : IsRegular (algebraMap A T a) :=
  (Commute.isRegular_iff (Commute.all _)).2 (IsSMulRegular.of_flat (S := T) h.1)

theorem v874003 (f : R →+* S) (h : f.Etale) : ∃ (n : ℕ) (a b : Fin n → S), ∑ l, a l * b l = 1 ∧
    ∀ (T : Type) [CommRing T] (x y : S →+* T), x.comp f = y.comp f → ∀ s, (∑ l, x (a l) * y (b l)) * (x s - y s) = 0 := by
  algebraize [f]
  obtain ⟨t, t1, t2⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := R) (S := S)).1 inferInstance
  obtain ⟨n, a, b, rfl⟩ := t.exists_sum_tmul_eq
  refine ⟨n, a, b, by simpa using t2, fun T _ x y e s => ?_⟩
  letI := (x.comp f).toAlgebra
  have := congrArg (Algebra.TensorProduct.productMap (⟨x, fun _ => rfl⟩ : S →ₐ[R] T) ⟨y, fun r => (DFunLike.congr_fun e r).symm⟩) (t1 s)
  simp only [map_mul, map_sub, map_sum, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul, mul_one, map_zero, AlgHom.coe_mk] at this
  linear_combination -this

variable [v742983]
theorem v452872 {η : R →+* S} (c : IsAdicComplete (I p S) S) (h : w862183 p η) : ∃ (T : Type) (_ : CommRing T) (_ : Algebra R T) (φ : T →+* S),
    Algebra.Etale R T ∧ φ.comp (algebraMap R T) = η ∧ v463352 p φ := by
  obtain ⟨T, _, _, k, _, w456038, w475049, w303567⟩ := v742983.out (mk _) mk_surjective _ (w033338.1 h)
  rw [Ideal.mk_ker, w704658] at w303567
  letI := η.toAlgebra
  obtain ⟨φ, e⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := R) (I := I p S) ⟨k, DFunLike.congr_fun w475049⟩
  replace e : ∀ z, mk _ (φ z) = k z := DFunLike.congr_fun e
  refine ⟨T, _, _, φ, ‹_›, φ.comp_algebraMap, fun s => ?_, fun z d => w552650.1 (w303567 ((e z).symm.trans (v708161.2 d)))⟩
  obtain ⟨z, e'⟩ := w456038 (mk _ s)
  obtain ⟨w, e'⟩ := w051981.1 ((e z).trans e').symm
  exact ⟨z, w, eq_add_of_sub_eq' e'⟩
theorem v584265 {η : R →+* S} (c : IsAdicComplete (I p S) S) (h : w862183 p η) {J : Ideal B} (w513829 : IsHausdorff J B) (m : (p : B) ∈ J)
    {g g' : S →+* B} (e : g.comp η = g'.comp η) (e' : ∀ s, g s - g' s ∈ J) : g = g' := by
  obtain ⟨T, _, _, φ, _, rfl, i⟩ := v452872 c h
  letI := (g.comp (φ.comp (algebraMap R T))).toAlgebra
  exact w855606 i.1 w513829 m (congrArg AlgHom.toRingHom (Algebra.FormallyUnramified.ext_of_iInf (R := R) (g₁ := ⟨g.comp φ, fun _ => rfl⟩)
    (g₂ := ⟨g'.comp φ, fun r => (DFunLike.congr_fun e r).symm⟩) J (by simpa using w513829.iInf_pow_smul) fun z => Ideal.Quotient.eq.2 (e' _)))
theorem v602622 {η : R →+* S} (c : w544874 p S) (h : w862183 p η) {J : Ideal B} (w513829 : IsAdicComplete J B) (m : (p : B) ∈ J) (x : R →+* B)
    (y : S →+* B ⧸ J) (e : y.comp η = (mk J).comp x) : ∃! y' : S →+* B, (mk J).comp y' = y ∧ y'.comp η = x := by
  refine existsUnique_of_exists_of_unique ?_ fun g g' a b => v584265 c.2 h w513829.toIsHausdorff m (a.2.trans b.2.symm) fun s =>
    Ideal.Quotient.eq.1 (DFunLike.congr_fun (a.1.trans b.1.symm) s)
  obtain ⟨T, _, _, φ, _, rfl, i⟩ := v452872 c.2 h
  letI := x.toAlgebra
  obtain ⟨ψ, e'⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := R) (I := J) ⟨y.comp φ, DFunLike.congr_fun e⟩
  obtain ⟨g, a, -⟩ := v973109 c.1 i w513829 m (ψ : T →+* B)
  exact ⟨g, w855606 i.1 (IsHausdorff.bot _) (v918797 m) (by rw [RingHom.comp_assoc, a]; exact congrArg AlgHom.toRingHom e'),
    by rw [← RingHom.comp_assoc, a]; exact ψ.comp_algebraMap⟩
theorem ex (f : A ⧸ I p A →+* T) (reg : IsRegular (p : A)) (h : f.Etale) : ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (q : B →+* T),
    w544874 p B ∧ Function.Surjective q ∧ RingHom.ker q = I p B ∧ q.comp i = f.comp (mk _) := by
  obtain ⟨C, _, _, k, _, w456038, w475049, w303567⟩ := v742983.out (mk _) mk_surjective _ h
  rw [Ideal.mk_ker, w704658] at w303567
  obtain ⟨B, _, i, b, c⟩ := w619158 (map_natCast (algebraMap A C) p ▸ w692596 reg)
  have z : (p : T) = 0 := by rw [← map_natCast f, v918797 pm, map_zero]
  obtain ⟨q, rfl, -⟩ := v973109 b.1 c (IsAdicComplete.bot T) z k
  refine ⟨B, _, i.comp (algebraMap A C), q, b, .of_comp w456038, le_antisymm (fun s e => ?_)
    ((Ideal.span_singleton_le_iff_mem _).2 ((map_natCast q p).trans z)), w475049⟩
  obtain ⟨a, w, rfl⟩ := c.1 s
  rw [RingHom.mem_ker, map_add, map_mul, map_natCast, z, zero_mul, add_zero] at e
  exact w552650.2 (dvd_add (w269440 i (w552650.1 (w303567 e))) (dvd_mul_right _ _))
theorem w910061 {η : R →+* S} (c : w544874 p S) (h : w862183 p η) (x : R →+* A) (reg : IsRegular (p : A)) : ∃ (B : Type) (_ : CommRing B) (i : A →+* B)
    (y : S →+* B), w544874 p B ∧ w862183 p i ∧ y.comp η = i.comp x ∧ ∀ (T : Type) [CommRing T] (u : A →+* T) (v : S →+* T),
      IsAdicComplete (I p T) T → v.comp η = u.comp x → ∃! w : B →+* T, w.comp i = u ∧ w.comp y = v := by
  obtain ⟨C, _, _, φ, _, rfl, i⟩ := v452872 c.2 h
  letI := x.toAlgebra
  obtain ⟨B, _, k, b, d⟩ := w619158 (map_natCast (algebraMap A (A ⊗[R] C)) p ▸ w692596 reg)
  obtain ⟨y, a, -⟩ := v973109 c.1 i b.2 pm (k.comp Algebra.TensorProduct.includeRight.toRingHom)
  refine ⟨B, _, k.comp (algebraMap A _), y, b, w723427.comp d.w368920, ?_, fun T _ u v t e => ?_⟩
  · rw [← RingHom.comp_assoc, a]
    exact RingHom.ext fun r => congrArg k (Algebra.TensorProduct.includeRight.commutes r)
  letI := (u.comp x).toAlgebra
  obtain ⟨w, e1, -⟩ := v973109 b.1 d t pm (Algebra.TensorProduct.productMap (⟨u, fun _ => rfl⟩ : A →ₐ[R] T)
    ⟨v.comp φ, DFunLike.congr_fun e⟩).toRingHom
  refine existsUnique_of_exists_of_unique ⟨w, ?_, w855606 i.1 t.toIsHausdorff pm ?_⟩ fun w w' a1 a2 => w855606 d.1 t.toIsHausdorff pm ?_
  · rw [← RingHom.comp_assoc, e1]; ext; simp
  · rw [RingHom.comp_assoc, a, ← RingHom.comp_assoc, e1]; ext; simp
  · refine Algebra.TensorProduct.ringHom_ext (a1.1.trans a2.1.symm) ?_
    rw [RingHom.comp_assoc, RingHom.comp_assoc, ← a, ← RingHom.comp_assoc, ← RingHom.comp_assoc, a1.2, a2.2]

end w581521.w556393.E
