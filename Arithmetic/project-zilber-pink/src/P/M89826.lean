import P.M30652
import P.M61630
import P.M94096

set_option autoImplicit false
noncomputable section
namespace w581521.w397618.w534253
open Polynomial w581521.v974137.T
variable {T : w534253} {f : T.R} {g : T.G} {j : ℕ} {A : Subgroup T.G}

instance : CharZero T.R := charZero_of_injective_algebraMap (algebraMap w340002 T.R).injective
theorem w644635 : Function.Injective T.ι := IsFractionRing.injective _ _
instance : CharZero T.Ω := charZero_of_injective_algebraMap (R := T.R) w644635
instance : IsAlgClosed w340002 := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem w771892 (L : Type) [Field L] [Algebra w340002 L] [Algebra.IsIntegral w340002 L] : Nonempty (L →ₐ[w340002] ℂ) := ⟨IsAlgClosed.lift⟩
theorem w766155 (h : ∀ x, T.ev x f = 0) : f = 0 := by_contra fun n =>
  (T.ind {f} (LinearIndepOn.singleton n)).ne_zero rfl (funext h)
theorem w652441 {f' : T.R} (h : ∀ x, T.ev x f = T.ev x f') : f = f' := sub_eq_zero.1 (w766155 fun x => by rw [map_sub, h, sub_self])
theorem w001073 (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by rw [← T.w231077 g f (g⁻¹ • x), smul_inv_smul]
theorem w735624 (g g' : T.G) (f : T.R) : T.ρ (g * g') f = T.ρ g (T.ρ g' f) := by rw [map_mul]; rfl
theorem v074746 (g : T.G) (f : T.R) : T.ρ g (T.ρ g⁻¹ f) = f := by rw [← w735624, mul_inv_cancel, map_one]; rfl
theorem w584038 (Φ : T.R ≃+* T.R) (f : T.R) : T.ext Φ (T.ι f) = T.ι (Φ f) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
theorem w230087 (h : T.v593690 j f) : T.v593690 j (T.ρ g f) := fun s x => by simp only [w001073, T.w067924]; exact h s _
theorem w288762 {f' : T.R} {j' : ℕ} (h : T.v593690 j f) (h' : T.v593690 j' f') : T.v593690 (j + j') (f * f') := fun s x => by
  simp only [map_mul, h s x, h' s x]; ring
theorem w524589 (h : T.v593690 j f) (n : ℕ) : T.v593690 (j * n) (f ^ n) := fun s x => by simp only [map_pow, h s x]; ring
theorem w185959 (c : w340002) : T.v593690 0 (algebraMap w340002 T.R c) := fun s x => by simp
theorem w056253 {P Q : T.R[X]} (h : ∀ x (s : ℂˣ), P.eval₂ (T.ev x : T.R →+* ℂ) s.1 = Q.eval₂ (T.ev x : T.R →+* ℂ) s.1) : P = Q :=
  Polynomial.ext fun n => w652441 fun x => by
    have := eq_of_infinite_eval_eq (P.map (T.ev x : T.R →+* ℂ)) (Q.map _) ((Set.finite_singleton 0).infinite_compl.mono
      fun s (z : s ≠ 0) => (eval_map _ _).trans ((h x (.mk0 s z)).trans (eval_map _ _).symm))
    simpa using congrArg (coeff · n) this
theorem w197325 (T : w534253) : ∃ γ : T.R →ₐ[w340002] T.R[X], ∀ f x (s : ℂˣ), (γ f).eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f := by
  have : ∀ f, ∃ P : T.R[X], ∀ x (s : ℂˣ), P.eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f := fun f => by
    obtain ⟨N, g, a, rfl⟩ := T.w779923 f
    exact ⟨∑ j ∈ Finset.range N, monomial j (g j), fun x s => by
      simp only [eval₂_finset_sum, eval₂_monomial, map_sum, fun j => a j s x, mul_comm]; rfl⟩
  choose γ e using this
  exact ⟨⟨⟨⟨⟨γ, w056253 fun x s => by simp [e]⟩, fun a b => w056253 fun x s => by simp [e]⟩, w056253 fun x s => by simp [e],
    fun a b => w056253 fun x s => by simp [e]⟩, fun c => w056253 fun x s => by simp [e]⟩, e⟩
def w868153 (T : w534253) : T.R →ₐ[w340002] T.R[X] := (w197325 T).choose
theorem w075451 (f : T.R) (x : T.X) (s : ℂˣ) : (T.w868153 f).eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f := (w197325 T).choose_spec f x s
theorem w929262 (h : T.v593690 j f) : T.w868153 f = monomial j f := w056253 fun x s => by
  rw [w075451, eval₂_monomial, mul_comm]; exact h s x
theorem w858263 (f : T.R) : (T.w868153 f).eval 1 = f := w652441 fun x => by
  simpa using (eval₂_at_one (T.ev x : T.R →+* ℂ)).symm.trans (w075451 f x 1)
theorem w448634 (Φ : T.R →+* T.R) (h : ∀ j f, T.v593690 j f → T.v593690 j (Φ f)) (f : T.R) : T.w868153 (Φ f) = (T.w868153 f).map Φ := by
  obtain ⟨N, g, a, rfl⟩ := T.w779923 f
  simp only [map_sum, Polynomial.map_sum, fun j => w929262 (a j), fun j => w929262 (h j _ (a j)), map_monomial]
theorem w279595 (f : T.R) (j : ℕ) : T.v593690 j ((T.w868153 f).coeff j) := by
  obtain ⟨N, g, a, rfl⟩ := T.w779923 f
  simp only [map_sum, fun j => w929262 (a j), finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs
  exacts [a j, fun s x => by simp]
theorem w890897 (h : f ∈ T.v062926 A) (j : ℕ) : (T.w868153 f).coeff j ∈ T.v062926 A := fun g m =>
  (coeff_map (T.ρ g : T.R →+* T.R) j).symm.trans (by rw [← w448634 _ fun _ _ => w230087]; exact congrArg (fun a => (T.w868153 a).coeff j) (h g m))
def w409063 (A : Subgroup T.G) : Subalgebra w340002 T.R where
  carrier := T.v062926 A
  mul_mem' a b g m := by rw [map_mul, a g m, b g m]
  add_mem' a b g m := by rw [map_add, a g m, b g m]
  algebraMap_mem' c g _ := (T.ρ g).commutes c

namespace w558391
variable (m : T.w558391) (V : ValuationSubring ℂ) {K : IntermediateField ℚ ℂ}
theorem w053239 (i : m.κ) : m.z i ∈ T.v062926 m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
theorem w643224 (i : m.κ) : m.z i ∈ m.A V K := Subring.subset_closure (.inr ⟨i, rfl⟩)
theorem w133489 : T.w220534 V K ≤ m.A V K := fun _ h => Subring.subset_closure (.inl h)
theorem w583846 (c : m.κ →₀ ℕ) : m.v454453 c ∈ m.A V K := prod_mem fun i _ => pow_mem (m.w643224 V i) _
variable {V}
theorem w320738 {c : w340002} (h : (c : ℂ) ∈ V) : algebraMap w340002 T.R c ∈ m.A V ⊤ := m.w133489 V ⟨c, ⟨h, trivial⟩, rfl⟩
theorem w349825 {S : Subring T.R} (c : ∀ c : w340002, (c : ℂ) ∈ V → algebraMap w340002 T.R c ∈ S) (z : ∀ i, m.z i ∈ S) : m.A V K ≤ S :=
  Subring.closure_le.2 (by rintro _ (⟨b, a, rfl⟩ | ⟨i, rfl⟩); exacts [c b a.1, z i])
theorem w236120 : m.A V K ≤ m.A V ⊤ := m.w349825 (fun _ => m.w320738) (m.w643224 V)
theorem w887954 (h : f ∈ m.A V K) : f ∈ T.v062926 m.Γ :=
  m.w349825 (S := (w409063 m.Γ).toSubring) (fun c _ => (w409063 m.Γ).algebraMap_mem c) m.w053239 h
theorem w708764 : f ∈ m.B V A ↔ f ∈ T.v062926 A ∧ IsIntegral (m.A V ⊤) f :=
  ⟨fun h => (Subring.closure_le (t := (w409063 A).toSubring ⊓ (integralClosure (m.A V ⊤) T.R).toSubring)).2 (fun _ => id) h,
    fun h => Subring.subset_closure h⟩
theorem w152723 (l : A ≤ m.Γ) : m.A V ⊤ ≤ m.B V A := fun f h =>
  m.w708764.2 ⟨fun g a => m.w887954 h g (l a), isIntegral_algebraMap (x := (⟨f, h⟩ : m.A V ⊤))⟩
theorem w082776 {L : Type} [Field L] (ψ : T.R →+* L) (O : ValuationSubring L) (h : ∀ a ∈ m.A V K, ψ a ∈ O)
    (i : IsIntegral (m.A V K) f) : ψ f ∈ O :=
  w090660 (R := O) (i.map_of_comp_eq ((ψ.comp (m.A V K).subtype).codRestrict O fun a => h a a.2) ψ rfl) O fun a => a.2
theorem w321603 {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ V) : ∀ a ∈ m.A V K, T.ev x a ∈ V :=
  m.w349825 (S := V.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c a => show T.ev x _ ∈ V by rw [AlgHom.commutes]; exact a) h
theorem w353934 {m' : T.w558391} (Φ : T.R →+* T.R) (h : ∀ a ∈ m.A V K, IsIntegral (m'.A V K) (Φ a)) (i : IsIntegral (m.A V K) f) :
    IsIntegral (m'.A V K) (Φ f) := isIntegral_trans (A := integralClosure (m'.A V K) T.R) _
  (i.map_of_comp_eq ((Φ.comp (m.A V K).subtype).codRestrict (integralClosure (m'.A V K) T.R) fun a => h a a.2) Φ rfl)
theorem w772772 (a : g ∈ m.Γ) (i : IsIntegral (m.A V K) f) : IsIntegral (m.A V K) (T.ρ g f) :=
  i.map_of_comp_eq (.id _) (T.ρ g : T.R →+* T.R) (RingHom.ext fun b => (m.w887954 b.2 g a).symm)
theorem w022803 (h : f ∈ m.A V ⊤) (j : ℕ) : (T.w868153 f).coeff j ∈ m.A V ⊤ := by
  obtain ⟨P, e⟩ := m.w349825 (S := (mapRingHom (m.A V ⊤).subtype).range.comap (T.w868153 : T.R →+* T.R[X]))
    (fun c a => ⟨monomial 0 ⟨_, m.w320738 a⟩, (map_monomial _).trans (w929262 (w185959 c)).symm⟩)
    (fun i => ⟨monomial 1 ⟨_, m.w643224 V i⟩, (map_monomial _).trans (w929262 (m.w617143 i)).symm⟩) h
  exact (congrArg (coeff · j) e).symm.trans (coeff_map _ j) ▸ (P.coeff j).2
theorem w037928 (c : m.κ →₀ ℕ) : T.v593690 c.degree (m.v454453 c) := fun s x => by
  simp only [v454453, Finsupp.prod, map_prod, map_pow, fun i => m.w617143 i s x, mul_pow, pow_one, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]; rfl

structure v080436 (A : Subgroup T.G) : Prop where
  op : A ∈ T.Op
  le : A ≤ m.Γ
  w225675 : (A.subgroupOf m.Γ).Normal
abbrev w309457 (A : Subgroup T.G) := m.Γ ⧸ A.subgroupOf m.Γ
theorem w836007 (h : A ∈ T.Op) : Finite (m.w309457 A) :=
  haveI : (A.subgroupOf m.Γ).FiniteIndex := ⟨m.op.2 A h⟩
  Subgroup.finite_quotient_of_finiteIndex
theorem v566075 {ι : Type} [Finite ι] (B : ι → Subgroup T.G) (h : ∀ i, B i ∈ T.Op) : m.Γ ⊓ ⨅ i, B i ∈ T.Op := by
  haveI := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, m.Γ ⊓ s.inf B ∈ T.Op by simpa only [Finset.inf_univ_eq_iInf] using this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa using m.op.1
  | cons i s _ a => rw [Finset.inf_cons, inf_left_comm]; exact (T.up _ (h i)).2.1 _ a
theorem w502688 (h : A ∈ T.Op) : ∃ B ≤ A, m.v080436 B := by
  haveI := m.w836007 h
  refine ⟨(A.subgroupOf m.Γ).normalCore.map m.Γ.subtype, ?_, (T.up _ (m.v566075 (fun q : m.w309457 A => A.map (MulAut.conj q.out.1).toMonoidHom)
    fun q => (T.up A h).2.2 _)).1 _ fun g a => ⟨⟨g, a.1⟩, fun b => ?_, rfl⟩, Subgroup.map_subtype_le _, ?_⟩
  · rintro _ ⟨g, a, rfl⟩; exact Subgroup.normalCore_le (A.subgroupOf m.Γ) a
  · obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) b⁻¹
    obtain ⟨u, c, rfl⟩ := Subgroup.mem_iInf.1 a.2 (b⁻¹ : m.Γ)
    simpa [Subgroup.mem_subgroupOf, e, mul_assoc] using A.mul_mem t.2 (A.mul_mem c (A.inv_mem t.2))
  · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective m.Γ.subtype_injective]; infer_instance
theorem w668241 {ι : Type} [Finite ι] (f : ι → T.R) : ∃ A, m.v080436 A ∧ ∀ i, f i ∈ T.v062926 A := by
  choose B a b using fun i => T.w955998 (f i)
  obtain ⟨A, l, h⟩ := m.w502688 (m.v566075 B a)
  exact ⟨A, h, fun i g k => b i g (Subgroup.mem_iInf.1 (l k).2 i)⟩
theorem norm (P : T.R[X]) : ∃ (ι : Type) (_ : Fintype ι) (g : ι → m.Γ), (∃ i, P.map (T.ρ (g i) : T.R →+* T.R) = P) ∧
    ∀ n, (∏ i, P.map (T.ρ (g i) : T.R →+* T.R)).coeff n ∈ T.v062926 m.Γ := by
  obtain ⟨A, l, h⟩ := m.w668241 fun n : P.support => P.coeff n
  haveI := m.w836007 l.op
  haveI := Fintype.ofFinite (m.w309457 A)
  have o : ∀ g : m.Γ, P.map (T.ρ (g : m.w309457 A).out : T.R →+* T.R) = P.map (T.ρ g : T.R →+* T.R) := fun g => Polynomial.ext fun n => by
    obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) g
    by_cases c : n ∈ P.support
    · simp only [coeff_map, e]; exact (w735624 _ _ _).trans (congrArg _ (h ⟨n, c⟩ _ t.2))
    · simp only [coeff_map, notMem_support_iff.1 c, map_zero]
  refine ⟨m.w309457 A, inferInstance, Quotient.out, ⟨_, (o 1).trans (Polynomial.ext fun n => by simp)⟩, fun n g a =>
    (coeff_map (T.ρ g : T.R →+* T.R) n).symm.trans (congrArg (coeff · n) ?_)⟩
  rw [Polynomial.map_prod]
  refine Fintype.prod_equiv (MulAction.toPerm (⟨g, a⟩ : m.Γ)) _ _ fun q => ?_
  rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out, o, Polynomial.map_map]
  exact congrArg P.map (RingHom.ext fun f => (w735624 _ _ f).symm)
theorem v294300 (f : T.R) : ∃ P : T.R[X], P.Monic ∧ P.eval f = 0 ∧ ∀ n, P.coeff n ∈ T.v062926 m.Γ ∧
    ∀ S : Subring T.R, (∀ g ∈ m.Γ, T.ρ g f ∈ S) → P.coeff n ∈ S := by
  obtain ⟨ι, _, g, ⟨i, e⟩, h⟩ := m.norm (Polynomial.X - C f)
  refine ⟨_, monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C f).map _, ?_, fun n => ⟨h n, fun S k => ?_⟩⟩
  · rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [e])]
  · have : (∏ i, (Polynomial.X - C (⟨_, k _ (g i).2⟩ : S))).map S.subtype = ∏ i, (Polynomial.X - C f).map (T.ρ (g i) : T.R →+* T.R) := by
      simp [Polynomial.map_prod]
    exact this ▸ coeff_map S.subtype n ▸ Subtype.property _
theorem w903388 (h : f ∈ T.v062926 m.Γ) : f ∈ m.A ⊤ ⊤ := by
  induction (m.full f).1 h using Algebra.adjoin_induction with
  | mem x a => exact Subring.subset_closure (.inr a)
  | algebraMap c => exact m.w320738 trivial
  | add a b i j p q => exact add_mem (p ((m.full _).2 i)) (q ((m.full _).2 j))
  | mul a b i j p q => exact mul_mem (p ((m.full _).2 i)) (q ((m.full _).2 j))
theorem w159352 (f : T.R) : IsIntegral (m.A ⊤ ⊤) f := let ⟨_, a, b, c⟩ := m.v294300 f; w568820 _ a (fun n => m.w903388 (c n).1) b

variable {m} (l : m.v080436 A) (V)
include l
theorem v080436.w006465 (a : g ∈ m.Γ) (h : f ∈ m.B V A) : T.ρ g f ∈ m.B V A := m.w708764.2 ⟨fun t k => by
  have := (m.w708764.1 h).1 _ (l.w225675.conj_mem' ⟨t, l.le k⟩ k ⟨g, a⟩)
  rw [← v074746 g (T.ρ t _), ← w735624 g⁻¹, ← w735624 (g⁻¹ * t)]; exact congrArg _ this, m.w772772 a (m.w708764.1 h).2⟩
@[reducible] def v080436.v453658 : Group (m.w309457 A) := haveI := l.w225675; inferInstance
@[reducible] def v080436.v089970 : letI := l.v453658; MulSemiringAction (m.w309457 A) (m.B V A) :=
  haveI := l.w225675
  .compHom _ (QuotientGroup.lift (A.subgroupOf m.Γ) (⟨⟨fun g => (T.ρ g : T.R →+* T.R).restrict _ _ fun _ => l.w006465 V g.2,
    RingHom.ext fun f => Subtype.ext (by simp)⟩, fun g g' => RingHom.ext fun f => Subtype.ext (w735624 _ _ _)⟩ :
      m.Γ →* (m.B V A →+* m.B V A)) fun g a => RingHom.ext fun f => Subtype.ext ((m.w708764.1 f.2).1 _ a))
theorem v080436.v738330 : ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : MulSemiringAction G (m.B V A)) (q : m.Γ →* G),
    Function.Surjective q ∧ (∀ g, q g = 1 ↔ g.1 ∈ A) ∧ Nat.card G = A.relIndex m.Γ ∧
      ∀ (g : m.Γ) (b : m.B V A), q g • b = ⟨_, l.w006465 V g.2 b.2⟩ :=
  haveI := l.w225675; haveI := m.w836007 l.op
  ⟨_, l.v453658, .ofFinite _, l.v089970 V, QuotientGroup.mk' _, QuotientGroup.mk'_surjective _, QuotientGroup.eq_one_iff, rfl, fun _ _ => rfl⟩
theorem v080436.conj {S k : Type} [CommRing S] [CommRing k] [IsDomain k] (i : S →+* m.B V A) (φ : m.B V A →+* k) (ψ : S →+* k)
    (z : ∀ s, i s = 0 → ψ s = 0) (h : ∀ b : m.B V A, b.1 ∈ T.v062926 m.Γ → ∃ s, i s = b ∧ ψ s = φ b) :
    ∃ g, ∃ a : g ∈ m.Γ, ∀ s, ψ s = φ ⟨_, l.w006465 V a (i s).2⟩ := by
  letI := l.v453658; letI := l.v089970 V; haveI := m.w836007 l.op
  obtain ⟨q, e⟩ := v974137.T.conj (G := m.w309457 A) i φ ψ z fun b k => h b fun g a => congrArg Subtype.val (k (⟨g, a⟩ : m.Γ))
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨g, g.2, e⟩
omit l
variable (m)
theorem w809121 {S : Type} [CommRing S] [Algebra w340002 S] (i : S →ₐ[w340002] T.R) (ψ : S →ₐ[w340002] ℂ) (o : A ∈ T.Op) (a : ∀ s, i s ∈ T.v062926 A)
    (z : ∀ s, i s = 0 → ψ s = 0) (y : m.κ → S) (e : ∀ k, i (y k) = m.z k) (c : ∃ c ∈ m.χ, ∀ k ∈ c.support, ψ (y k) ≠ 0) :
    ∃ x, ∀ s, ψ s = T.ev x (i s) := by
  have e' : ∀ P, i (MvPolynomial.aeval y P) = MvPolynomial.aeval m.z P := fun P => by
    rw [MvPolynomial.comp_aeval_apply]; simp only [e]
  obtain ⟨x, hx⟩ := (m.w715738 fun k => ψ (y k)).2 ⟨c, fun P h => (MvPolynomial.comp_aeval_apply _ _ _).symm.trans (z _ ((e' P).trans h))⟩
  obtain ⟨B, b, l⟩ := m.w502688 o
  obtain ⟨g, r, h⟩ := l.conj ⊤ (i.toRingHom.codRestrict _ fun s => m.w708764.2 ⟨fun g k => a s g (b k), m.w159352 _⟩)
    ((T.ev x : T.R →+* ℂ).comp (Subring.subtype _)) ψ.toRingHom (fun s h => z s (congrArg Subtype.val h)) fun f h => by
      obtain ⟨P, q⟩ := (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 h)
      refine ⟨_, Subtype.ext ((e' P).trans q), (MvPolynomial.comp_aeval_apply _ _ _).trans (.trans ?_ (congrArg (T.ev x) q))⟩
      rw [hx]; exact (MvPolynomial.comp_aeval_apply _ _ _).symm
  exact ⟨g⁻¹ • x, fun s => (h s).trans (w001073 g x _)⟩
include m in
theorem w814753 (I : Ideal T.R) (h : f ∉ I.radical) : ∃ ψ : T.R →ₐ[w340002] ℂ, ψ f ≠ 0 ∧ ∀ a ∈ I, ψ a = 0 := by
  have i : (MvPolynomial.aeval (R := w340002) m.z).toRingHom.IsIntegral := fun a => by
    obtain ⟨P, p, q, r⟩ := m.v294300 a
    obtain ⟨Q, rfl, -, k⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := (MvPolynomial.aeval (R := w340002) m.z).toRingHom) P).2
      fun n => (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 (r n).1)) p
    exact ⟨Q, k, (eval_map _ _).symm.trans q⟩
  haveI := isJacobsonRing_of_isIntegral' _ i
  rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf] at h
  push Not at h
  obtain ⟨M, ⟨a, b⟩, c⟩ := h
  haveI := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ i M
  haveI : Algebra.IsIntegral w340002 (T.R ⧸ M) := ⟨by
    letI := Ideal.Quotient.field (M.comap (MvPolynomial.aeval (R := w340002) m.z).toRingHom)
    haveI := finite_of_finite_type_of_isJacobsonRing w340002 (_ ⧸ M.comap (MvPolynomial.aeval (R := w340002) m.z).toRingHom)
    have := ((algebraMap_isIntegral_iff (R := w340002)).2 inferInstance).trans _ _ (i.quotient (I := M))
    rwa [show RingHom.comp _ _ = algebraMap w340002 (T.R ⧸ M) from RingHom.ext fun c =>
      congrArg (Ideal.Quotient.mk M) ((MvPolynomial.aeval m.z).commutes c)] at this⟩
  letI := Ideal.Quotient.field M
  obtain ⟨φ⟩ := w771892 (T.R ⧸ M)
  exact ⟨φ.comp (Ideal.Quotient.mkₐ w340002 M), (map_ne_zero φ).2 (mt Ideal.Quotient.eq_zero_iff_mem.1 c), fun x k =>
    (map_eq_zero φ).2 (Ideal.Quotient.eq_zero_iff_mem.2 (a k))⟩
theorem w168800 {L : Type} [Field L] (ψ : T.R →+* L) {c : m.κ →₀ ℕ} : ψ (m.v454453 c) ≠ 0 ↔ ∀ i ∈ c.support, ψ (m.z i) ≠ 0 := by
  rw [v454453, Finsupp.prod, map_prod, Finset.prod_ne_zero_iff]
  exact forall₂_congr fun i a => by rw [map_pow, pow_ne_zero_iff (Finsupp.mem_support_iff.1 a)]
theorem w570589 (o : A ∈ T.Op) (s : Set T.R) (a : s ⊆ T.v062926 A) (b : f ∈ T.v062926 A) (h : ∀ x, (∀ u ∈ s, T.ev x u = 0) → T.ev x f = 0)
    {c : m.κ →₀ ℕ} (k : c ∈ m.χ) : m.v454453 c * f ∈ (Ideal.span s).radical := by_contra fun n => by
  obtain ⟨ψ, p, q⟩ := m.w814753 _ n
  rw [map_mul, mul_ne_zero_iff] at p
  obtain ⟨x, e⟩ := m.w809121 (w409063 (A ⊓ m.Γ)).val (ψ.comp (Subalgebra.val _)) ((T.up A o).2.1 _ m.op.1) (fun s => s.2)
    (fun s z => (congrArg ψ z).trans (map_zero ψ)) (fun i => ⟨_, fun g r => m.w053239 i g r.2⟩) (fun _ => rfl)
    ⟨c, k, (m.w168800 ψ.toRingHom).1 p.1⟩
  exact p.2 ((e ⟨f, fun g r => b g r.1⟩).trans (h x fun u r => (e ⟨u, fun g t => a r g t.1⟩).symm.trans (q u (Ideal.subset_span r))))
theorem w952731 (o : A ∈ T.Op) (le : A ≤ m.Γ) (a : g ∈ m.Γ) {x : T.X} (h : ∀ f ∈ T.v062926 A, T.ev (g • x) f = T.ev x f) : g ∈ A := by
  obtain ⟨t, b, e⟩ := m.sep A o le x _ h
  rwa [← inv_mul_eq_one.1 (m.free (t⁻¹ * g) (mul_mem (inv_mem (le b)) a) x 1 (by rw [mul_smul, e, inv_smul_smul, one_smul]))]

end w558391
end w581521.w397618.w534253
