import P.M35399
import P.M89826

set_option autoImplicit false

noncomputable section
namespace w581521.w243304.w269095
open Polynomial w581521.w397618 w581521.w397618.w534253

variable {T : w534253}
structure w679305 (m : T.w558391) where
  H : Type
  [ring : CommRing H]
  [dom : IsDomain H]
  [alg : Algebra ℂ H]
  [w225675 : IsIntegrallyClosed H]
  ev : T.X → H →ₐ[ℂ] ℂ
  inj : ∀ f g, (∀ x, ev x f = ev x g) → f = g
  w779923 : ∀ f, ∃ (N : ℕ) (g : ℕ → H), (∀ j, w954675 j (ev · (g j))) ∧ f = ∑ j ∈ Finset.range N, g j
  inc : ∀ f, ∃ F, ∀ x, ev x F = T.ev x f
  w754151 : ∀ (g : T.G) f, ∃ F, ∀ x, ev x F = ev (g⁻¹ • x) f
  full : ∀ j f, w954675 j (ev · f) → (∀ g ∈ m.Γ, ∀ x, ev (g • x) f = ev x f) →
    ∃ (l : ℕ) (c : Fin l → ℂ) (b : Fin l → T.R), ∀ x, ev x f = ∑ i, c i * T.ev x (b i)
  w603763 : ∀ A ≤ m.Γ, ∀ x, ∀ g ∈ m.Γ, g ∉ A → ∃ f, (∀ a ∈ A, ∀ y, ev (a • y) f = ev y f) ∧ ev (g • x) f ≠ ev x f
attribute [instance] w679305.ring w679305.dom w679305.alg w679305.w225675
namespace w679305
variable {m : T.w558391} (h : w679305 m)

theorem w760670 : ∃ i : T.R →+* h.H, ∀ f x, h.ev x (i f) = T.ev x f := by
  choose i e using h.inc
  exact ⟨⟨⟨⟨i, h.inj _ _ (by simp [e])⟩, fun a b => h.inj _ _ (by simp [e])⟩, h.inj _ _ (by simp [e]),
    fun a b => h.inj _ _ (by simp [e])⟩, e⟩

theorem w270957 : ∃ _ : MulSemiringAction T.G h.H, ∀ (g : T.G) f x, h.ev x (g • f) = h.ev (g⁻¹ • x) f := by
  choose i e using h.w754151
  let _ : SMul T.G h.H := ⟨i⟩
  replace e : ∀ (g : T.G) f x, h.ev x (g • f) = h.ev (g⁻¹ • x) f := e
  exact ⟨{ one_smul f := h.inj _ _ (by simp [e]), mul_smul a b f := h.inj _ _ (by simp [e, mul_smul])
           smul_zero g := h.inj _ _ (by simp [e]), smul_add g a b := h.inj _ _ (by simp [e])
           smul_one g := h.inj _ _ (by simp [e]), smul_mul g a b := h.inj _ _ (by simp [e]) }, e⟩

instance : Algebra T.R h.H := h.w760670.choose.toAlgebra
instance : MulSemiringAction T.G h.H := h.w270957.choose

theorem w629282 (f : T.R) (x : T.X) : h.ev x (algebraMap T.R h.H f) = T.ev x f :=
  h.w760670.choose_spec f x

theorem w395293 (g : T.G) (f : h.H) (x : T.X) : h.ev x (g • f) = h.ev (g⁻¹ • x) f :=
  h.w270957.choose_spec g f x

instance : IsScalarTower w340002 T.R h.H := .of_algebraMap_eq fun c => h.inj _ _ fun x =>
  ((h.ev x).commutes c.1).trans (((T.ev x).commutes c).symm.trans (h.w629282 _ x).symm)
instance : SMulCommClass T.G ℂ h.H := ⟨fun g c f => h.inj _ _ fun x => by simp [w395293]⟩
instance : FaithfulSMul T.R h.H := (faithfulSMul_iff_algebraMap_injective ..).2 fun a b e => w652441 fun x => by
  rw [← h.w629282, e, h.w629282]

theorem w430495 (g : T.G) (f : T.R) : g • algebraMap T.R h.H f = algebraMap T.R h.H (T.ρ g f) :=
  h.inj _ _ fun x => by rw [w395293, w629282, w629282, w001073]

theorem w056253 {P Q : h.H[X]} (e : ∀ x (s : ℂˣ), P.eval₂ (h.ev x : h.H →+* ℂ) s.1 = Q.eval₂ (h.ev x : h.H →+* ℂ) s.1) : P = Q :=
  Polynomial.ext fun n => h.inj _ _ fun x => by
    have := eq_of_infinite_eval_eq (P.map (h.ev x : h.H →+* ℂ)) (Q.map _) ((Set.finite_singleton 0).infinite_compl.mono
      fun s (z : s ≠ 0) => (eval_map _ _).trans ((e x (.mk0 s z)).trans (eval_map _ _).symm))
    simpa using congrArg (coeff · n) this

theorem w868153 : ∃ γ : h.H →+* h.H[X], (∀ j f, w954675 j (h.ev · f) → γ f = monomial j f) ∧ (∀ f, γ (algebraMap T.R _ f) =
    (T.w868153 f).map (algebraMap T.R _)) ∧ ∀ f, (∀ g : T.G, γ (g • f) = g • γ f) ∧ (∀ j, w954675 j (h.ev · ((γ f).coeff j))) ∧
      f = ∑ j ∈ Finset.range ((γ f).natDegree + 1), (γ f).coeff j := by
  have : ∀ f, ∃ P : h.H[X], (∀ x (s : ℂˣ), P.eval₂ (h.ev x : h.H →+* ℂ) s.1 = h.ev (s • x) f) ∧ ∀ j, w954675 j (h.ev · (P.coeff j)) :=
    fun f => by
      obtain ⟨N, g, a, rfl⟩ := h.w779923 f
      refine ⟨∑ j ∈ Finset.range N, monomial j (g j), fun x s => ?_, fun j => ?_⟩
      · simp only [eval₂_finset_sum, eval₂_monomial, map_sum, fun j => a j s x, mul_comm]; rfl
      · simp only [finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq']
        split_ifs
        exacts [a j, fun _ _ => by simp]
  choose γ e d using this
  refine ⟨⟨⟨⟨γ, h.w056253 fun x s => by simp [e]⟩, fun a b => h.w056253 fun x s => by simp [e]⟩, h.w056253 fun x s => by simp [e],
    fun a b => h.w056253 fun x s => by simp [e]⟩, fun j f k => h.w056253 fun x s => (e f x s).trans ?_,
    fun f => h.w056253 fun x s => (e _ x s).trans ?_, fun f => ⟨fun g => h.w056253 fun x s => (e _ x s).trans ?_, d f, h.inj _ _ fun x => ?_⟩⟩
  · rw [eval₂_monomial, mul_comm]; exact k s x
  · rw [w629282, eval₂_map, ← w075451, show (h.ev x : h.H →+* ℂ).comp (algebraMap T.R h.H) = T.ev x from RingHom.ext (h.w629282 · x)]
  · rw [w395293, T.w067924, ← e, smul_eq_map, eval₂_map, show (h.ev x : h.H →+* ℂ).comp (MulSemiringAction.toRingHom T.G h.H g) =
      h.ev (g⁻¹ • x) from RingHom.ext (h.w395293 g · x)]
    rfl
  · simpa [eval₂_eq_sum_range] using (e f x 1).symm

theorem w582779 {f : h.H} (k : ∀ g : m.Γ, g • f = f) : f ∈ Submodule.span ℂ (Set.range (algebraMap T.R h.H)) := by
  obtain ⟨γ, -, -, e⟩ := h.w868153
  rw [(e f).2.2]
  refine sum_mem fun j _ => ?_
  obtain ⟨l, c, b, q⟩ := h.full j _ ((e f).2.1 j) fun g a x => by
    rw [← inv_inv g, ← w395293, ← coeff_smul, ← (e f).1, show g⁻¹ • f = f from k ⟨_, inv_mem a⟩]
  rw [h.inj ((γ f).coeff j) (∑ i, c i • algebraMap T.R h.H (b i)) fun x => by simp [q, w629282]]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

abbrev w765278 := integralClosure T.R h.H
instance : MulSemiringAction T.G h.w765278 where
  smul g f := ⟨g • f.1, IsIntegral.map_of_comp_eq (T.ρ g : T.R →+* T.R) (MulSemiringAction.toRingHom T.G h.H g)
    (RingHom.ext fun a => (h.w430495 g a).symm) f.2⟩
  one_smul f := Subtype.ext (one_smul T.G f.1)
  mul_smul a b f := Subtype.ext (mul_smul a b f.1)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g a b := Subtype.ext (smul_add g a.1 b.1)
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g a b := Subtype.ext (smul_mul' g a.1 b.1)
instance : SMulCommClass T.G w340002 h.w765278 := ⟨fun g c f => Subtype.ext (smul_comm g c.1 f.1)⟩
instance : IsIntegrallyClosed h.w765278 := .of_isIntegrallyClosed_of_isIntegrallyClosedIn _ h.H
def v879376 : h.w765278 →ₐ[w340002] h.H := h.w765278.val.restrictScalars w340002
def w979494 (x : T.X) : h.w765278 →ₐ[w340002] ℂ := ((h.ev x).restrictScalars w340002).comp h.v879376

theorem w338032 (f : h.w765278) : IsIntegral (m.A ⊤ ⊤) f.1 :=
  have : Algebra.IsIntegral (m.A ⊤ ⊤) T.R := ⟨m.w159352⟩
  isIntegral_trans _ f.2

theorem w059429 (f : h.w765278) : (MulAction.orbit m.Γ f.1).Finite := by
  obtain ⟨P, p1, p2⟩ := h.w338032 f
  refine (P.rootSet_finite h.H).subset fun _ ⟨g, e⟩ => e ▸ p1.mem_rootSet.2 ?_
  have := hom_eval₂ P (algebraMap _ _) (MulSemiringAction.toRingHom T.G h.H g.1) f.1
  rw [p2, map_zero, show RingHom.comp _ _ = algebraMap (m.A ⊤ ⊤) h.H from RingHom.ext fun a =>
    (h.w430495 g.1 a.1).trans (congrArg _ (m.w887954 a.2 _ g.2))] at this
  exact this.symm

theorem w421220 (T : w534253) : Nonempty T.X :=
  by_contra fun n => T.w450665.1 (w766155 fun x => (n ⟨x⟩).elim)

theorem den {f : h.w765278} (k : ∀ x, m.v542217 w340002 x → h.w979494 x f = 0) : f = 0 := by_contra fun n => by
  obtain ⟨a, a0, b, e⟩ := (h.w338032 f).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero fun z => n (Subtype.ext z))
  obtain ⟨P, p⟩ := (Algebra.adjoin_range_eq_range_aeval w340002 m.z).le ((m.full _).1 (m.w887954 a.2))
  obtain ⟨x₀⟩ := w421220 T
  obtain ⟨c, hc, u⟩ := ((m.w715738 _).1 ⟨x₀, rfl⟩).1
  obtain ⟨w, w247127, w187560⟩ := w189535 m.z (P := P * ∏ i ∈ c.support, .X i) (by
    rw [map_mul, map_prod]
    exact mul_ne_zero (fun z => a0 (Subtype.ext (p.symm.trans z))) (Finset.prod_ne_zero_iff.2 fun i hi z => u i hi (by
      rw [MvPolynomial.aeval_X] at z; simp [z])))
  have w032096 : ∀ Q : MvPolynomial m.κ w340002, MvPolynomial.aeval (fun i => (w i : ℂ)) Q = algebraMap w340002 ℂ (MvPolynomial.aeval w Q) :=
    MvPolynomial.aeval_algebraMap_apply ℂ w
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at w247127
  obtain ⟨x, hx⟩ := (m.w715738 fun i => (w i : ℂ)).2 ⟨⟨c, hc, fun i hi => by simpa using w247127.2 i hi⟩, fun Q q => by rw [w032096, w187560 Q q, map_zero]⟩
  have z : h.ev x f.1 = 0 := k x fun i => congrFun hx i ▸ (w i).2
  refine w247127.1 ((map_eq_zero (algebraMap w340002 ℂ)).1 ?_)
  rw [← w032096, hx, ← MvPolynomial.comp_aeval_apply, show MvPolynomial.aeval m.z P = a.1 from p, ← h.w629282,
    show algebraMap T.R h.H a.1 = _ from e, map_mul, z, zero_mul]

theorem v341924 (ι : Type) (s : Finset ι) (c : ι → ℂ) (y : ι → h.w765278) (e : ∑ i ∈ s, c i • h.v879376 (y i) = 0) (Λ : ℂ →ₗ[w340002] w340002) :
    ∑ i ∈ s, Λ (c i) • y i = 0 := h.den fun x k => by
  have l : m.A ⊤ ⊤ ≤ w340002.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ) :=
    m.w349825 (fun c _ => ((T.ev x).commutes c).symm.subst (motive := (· ∈ w340002)) c.2) k
  have v : ∀ f, ∃ a : w340002, h.w979494 x f = a := fun f => ⟨⟨_, mem_algebraicClosure_iff.2 ((IsIntegral.map_of_comp_eq (T := w340002)
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict w340002 fun a => l a.2) (h.ev x : h.H →+* ℂ)
    (RingHom.ext fun a => (h.w629282 a.1 x).symm) (h.w338032 f)).isAlgebraic.restrictScalars ℚ)⟩, rfl⟩
  choose v w573381 using v
  have z : ∑ i ∈ s, v (y i) • c i = 0 := by
    have := congrArg (h.ev x) e
    rw [map_sum, map_zero] at this
    exact (Finset.sum_congr rfl fun i _ => by rw [map_smul, show h.ev x (h.v879376 _) = _ from w573381 _]; exact mul_comm _ _).trans this
  rw [map_sum, ← show algebraMap w340002 ℂ (Λ (∑ i ∈ s, v (y i) • c i)) = 0 by rw [z, map_zero, map_zero], map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, w573381, smul_eq_mul, map_mul, mul_comm]; rfl

theorem w279777 {f : h.w765278} (k : ∀ g : m.Γ, g • f = f) : f ∈ Set.range (algebraMap T.R h.w765278) := by
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (h.w582779 (f := f.1) fun g => congrArg Subtype.val (k g))
  obtain ⟨Λ, l⟩ := (Algebra.linearMap w340002 ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have := h.v341924 _ c.support.insertNone (·.elim 1 c) (·.elim (-f) (algebraMap T.R h.w765278)) (by
    rw [Finset.sum_insertNone]; exact (congrArg₂ (· + ·) (one_smul _ _) e).trans (neg_add_cancel _)) Λ
  rw [Finset.sum_insertNone, Option.elim_none, show Λ 1 = 1 from LinearMap.congr_fun l 1, one_smul, Option.elim_none,
    neg_add_eq_zero] at this
  exact ⟨∑ a ∈ c.support, Λ (c a) • a, ((map_sum (IsScalarTower.toAlgHom w340002 T.R h.w765278) _ _).trans
    (Finset.sum_congr rfl fun a _ => map_smul _ _ _)).trans this.symm⟩

def v522024 : Set (Subgroup T.G) := {A | ∃ B ∈ T.Op, ∃ E : Finset h.w765278, B ⊓ ⨅ f : E, MulAction.stabilizer T.G f.1 ≤ A}
variable {A : Subgroup T.G}

theorem v498322 (o : A ∈ h.v522024) : A.relIndex m.Γ ≠ 0 := fun z => by
  obtain ⟨B, b, E, l⟩ := o
  refine Subgroup.relIndex_inf_ne_zero (m.op.2 B b) (Subgroup.relIndex_iInf_ne_zero fun f : E => ?_)
    (Subgroup.relIndex_eq_zero_of_le_left l z)
  rw [Subgroup.relIndex, show (MulAction.stabilizer T.G f.1).subgroupOf m.Γ = MulAction.stabilizer m.Γ f.1.1 from
    Subgroup.ext fun g => Subtype.ext_iff (a1 := g.1 • f.1) (a2 := f.1), MulAction.index_stabilizer]
  exact Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self _) (h.w059429 _)

theorem gen (o : A ∈ h.v522024) {W : Type} [AddCommGroup W] [Module w340002 W] (e : h.w765278 →ₗ[w340002] W) (k : ∀ g ∈ m.Γ, g ∉ A →
    ∃ v, (∀ a ∈ A ⊓ m.Γ, a • v = v) ∧ e (g • v) ≠ e v) : ∃ v : h.w765278, (∀ g : m.Γ, g.1 ∈ A → g • v = v) ∧
      ∀ g : m.Γ, e (g • v) = e v → g.1 ∈ A :=
  have : (A.subgroupOf m.Γ).FiniteIndex := ⟨h.v498322 o⟩
  w919550 ((DistribMulAction.toModuleEnd w340002 h.w765278).comp m.Γ.subtype) (A.subgroupOf m.Γ) e fun g n =>
    (k g g.2 n).imp fun _ t => ⟨fun a b => t.1 a ⟨b, a.2⟩, t.2⟩

theorem v418731 (o : A ∈ h.v522024) : ∃ v : h.w765278, ∀ g : m.Γ, g • v = v → g.1 ∈ A := by
  obtain ⟨B, b, E, l⟩ := o
  refine (h.gen ⟨B, b, E, le_rfl⟩ .id fun g a n => by_contra fun k => n ?_).imp fun v t g e => l (t.2 g e)
  push Not at k
  obtain ⟨x⟩ := w421220 T
  refine Subgroup.mem_inf.2 ⟨B.inv_mem_iff.1 (m.w952731 ((T.up B b).2.1 _ m.op.1) inf_le_right (inv_mem a) (x := x) fun f q => ?_).1,
    Subgroup.mem_iInf.2 fun f => k _ fun a t => Subgroup.mem_iInf.1 t.1.2 f⟩
  rw [← h.w629282, ← h.w629282, ← w395293]
  exact congrArg (h.w979494 x) (k (algebraMap T.R h.w765278 f) fun a t => Subtype.ext ((h.w430495 a f).trans (congrArg _ (q a ⟨t.1.1, t.2⟩))))

theorem w126622 (o : A ∈ h.v522024) {f : h.H} (k : ∀ a ∈ A, a • f = f) : ∃ (ι : Type) (s : Finset ι) (c : ι → ℂ) (y : ι → h.w765278),
    f = ∑ i ∈ s, c i • h.v879376 (y i) := by
  obtain ⟨θ, t⟩ := h.v418731 o
  obtain ⟨P, -, -, -, p1, p2, w042049⟩ := w891608 (h.w059429 θ)
  obtain ⟨Q, w087246, w105579, -⟩ := w042049 f fun g e => k _ (t g (Subtype.ext e))
  have fin : (MulAction.orbit m.Γ f).Finite := Set.finite_of_ncard_ne_zero (by
    rw [← MulAction.index_stabilizer]
    exact fun z => h.v498322 o (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_dvd_of_le fun g a => k _ a)))
  obtain ⟨M, m1, w066881, w894543, -⟩ := w891608 fin
  have sp : ∀ (N : h.H[X]), (∀ g : m.Γ, g • N = N) → ∀ i (b : h.w765278), N.coeff i * b.1 ∈ Submodule.span ℂ (Set.range h.v879376) :=
    fun N n i b => (Submodule.span_le (p := (Submodule.span ℂ (Set.range h.v879376)).comap (LinearMap.mulRight ℂ b.1))).2
      (by rintro _ ⟨a, rfl⟩; exact Submodule.subset_span ⟨algebraMap T.R h.w765278 a * b, rfl⟩)
      (h.w582779 fun g => congrArg (coeff · i) (n g))
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (spec h.v879376 h.v341924
    (D := ⟨_, (p2 h.w765278.toSubring fun g => (g • θ).2).1⟩) (p1 _ (RingHom.id _) fun _ => id)
    (((mul_comm _ _).trans w105579.symm).symm.subst (motive := (· ∈ Submodule.span ℂ (Set.range h.v879376))) (by
      rw [eval_eq_sum_range]; exact sum_mem fun i _ => sp Q w087246 i (θ ^ i))) m1 (fun i => mul_one (M.coeff i) ▸ sp M w066881 i 1) w894543)
  exact ⟨_, _, _, id, e.symm⟩

theorem w868673 (o : A ∈ h.v522024) {f : h.H} (k : ∀ a ∈ A, a • f = f) : f ∈ Submodule.span ℂ (h.v879376 '' {y | ∀ (L : h.H →ₗ[ℂ] h.H)
    (L' : h.w765278 →ₗ[w340002] h.w765278), (∀ b, h.v879376 (L' b) = L (h.v879376 b)) → L f = f → L' y = y}) := by
  obtain ⟨ι, s, c, y, e⟩ := h.w126622 o k
  refine Submodule.span_mono ?_ (e.symm.subst (motive := (· ∈ Submodule.span ℂ _)) (w934757.w264436 (k := w340002) s c fun i => h.v879376 (y i)))
  rintro _ ⟨Λ, rfl⟩
  refine ⟨∑ i ∈ s, Λ (c i) • y i, fun L L' l q => ?_, by simp only [map_sum, map_smul, algebraMap_smul]⟩
  have := h.v341924 ι s c (fun i => L' (y i) - y i) (by
    simp only [map_sub, smul_sub, Finset.sum_sub_distrib, l, ← map_smul L, ← map_sum L, ← e, q, sub_self]) Λ
  simpa only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero, map_sum, map_smul] using this

theorem v709014 (o : A ∈ h.v522024) (l : A ≤ m.Γ) {g : T.G} (a : g ∈ m.Γ) (x : T.X)
    (k : ∀ v : h.w765278, (∀ a ∈ A, a • v = v) → h.w979494 (g • x) v = h.w979494 x v) : g ∈ A := by_contra fun n => by
  obtain ⟨f, f1, f2⟩ := h.w603763 A l x g a n
  have q : ∀ a ∈ A, a • f = f := fun a b => h.inj _ _ fun y => (h.w395293 ..).trans (f1 _ (inv_mem b) y)
  refine f2 ((Submodule.span_le (p := LinearMap.eqLocus (h.ev (g • x)).toLinearMap (h.ev x).toLinearMap)).2 ?_ (h.w868673 o q))
  rintro _ ⟨y, t, rfl⟩
  exact k y fun a b => t (DistribMulAction.toModuleEnd ℂ h.H a) (DistribMulAction.toModuleEnd w340002 h.w765278 a) (fun _ => rfl) (q a b)

theorem v807956 (x : T.X) (a b : h.w765278) : ∃ θ : h.w765278, (∃ P : T.R[X], aeval θ P = 0 ∧ (h.w979494 x : h.w765278 →+* ℂ) (aeval θ P.derivative) ≠ 0) ∧
    a ∈ w856118 (R := T.R) (h.w979494 x : h.w765278 →+* ℂ) θ ∧ b ∈ w856118 (R := T.R) (h.w979494 x : h.w765278 →+* ℂ) θ := by
  classical
  have o : _ ∈ h.v522024 := ⟨m.Γ, m.op.1, {a, b}, le_rfl⟩
  obtain ⟨θ, t1, t2⟩ := h.gen o (h.w979494 x).toLinearMap fun g c n => by_contra fun k => n (inv_mem_iff.1
    (h.v709014 o inf_le_left (inv_mem c) x fun v q => (h.w395293 g v.1 x).symm.trans (by_contra fun z => k ⟨v, fun a t => q a t.1, z⟩)))
  obtain ⟨P, -, p1, p2, w042049, -, w182631⟩ := w891608 (G := m.Γ) (θ := θ) (((h.w059429 θ).preimage Subtype.val_injective.injOn).subset
    fun _ ⟨g, e⟩ => ⟨g, congrArg Subtype.val e⟩)
  have w384715 : ∀ N : h.w765278[X], (∀ g : m.Γ, g • N = N) → ∃ N₀ : T.R[X], N₀.map (algebraMap _ _) = N := fun N n =>
    (lifts_iff_coeff_lifts _).2 fun i => h.w279777 fun g => congrArg (coeff · i) (n g)
  obtain ⟨P, rfl⟩ := w384715 P p1
  simp only [derivative_map, eval_map_algebraMap] at p2 w042049 w182631
  have u := w042049 ℂ (h.w979494 x : h.w765278 →+* ℂ) fun g e => t1 g (t2 g e)
  have k : ∀ f ∈ ({a, b} : Finset h.w765278), f ∈ w856118 (R := T.R) (h.w979494 x : h.w765278 →+* ℂ) θ := fun f c => by
    obtain ⟨Q, w087246, w105579, -⟩ := w182631 f fun g e => Subgroup.mem_iInf.1 (t2 g (congrArg _ e)).2 ⟨f, c⟩
    obtain ⟨Q, rfl⟩ := w384715 Q w087246
    exact ⟨_, Q, u, w105579.symm.trans (eval_map_algebraMap _ _)⟩
  exact ⟨θ, ⟨P, p2, u⟩, k a (by simp), k b (by simp)⟩

end w679305
end w581521.w243304.w269095
