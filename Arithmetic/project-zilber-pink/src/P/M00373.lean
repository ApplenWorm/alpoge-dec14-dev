import P.M24552
import P.M32274

set_option autoImplicit false
noncomputable section
namespace w581521.w397618.w534253.w558391
open w581521.v974137.T
variable {T : w534253} {f : T.R} {g : T.G} {A : Subgroup T.G} {m : T.w558391} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {p : ℕ} {x x' : T.X}

theorem w480886 (a : f ∈ T.v062926 A) : f ∈ m.B ⊤ A := m.w708764.2 ⟨a, m.w159352 f⟩
theorem w300491.smul (h : m.w300491 V x) (a : g ∈ m.Γ) : m.w300491 V (g • x) := by
  have : ∀ f ∈ T.v062926 m.Γ, T.ev (g • x) f = T.ev x f := fun f k => by rw [← T.w231077 g f x, k g a]
  simpa only [w300491, this _ (m.w053239 _), this _ (m.w887954 (m.w583846 V (K := ⊤) _))] using h
theorem w263381 (h : ∀ i, T.ev x (m.z i) ∈ V) (a : f ∈ m.B V A) : T.ev x f ∈ V := m.w082776 (T.ev x : T.R →+* ℂ) V (m.w321603 h) (m.w708764.1 a).2
theorem w992355 (h : ∀ i, T.ev x (m.z i) ∈ V) {a : m.A V ⊤} (k : a ∈ m.v657442 V ⊤) : V.valuation (T.ev x a.1) < 1 := by
  obtain ⟨y, -, e⟩ := v903378 ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) V fun b => m.w321603 h _ b.2
  exact (e a).1 ((show m.v657442 V ⊤ ≤ y from Ideal.span_le.2 fun b ⟨c, l, q⟩ =>
    (e b).2 ((congrArg _ ((congrArg (T.ev x) q).trans ((T.ev x).commutes c))).trans_lt l)) k)
theorem w873009 (h : m.v542217 w340002 x) (f : T.R) : IsAlgebraic ℚ (T.ev x f) :=
  ((m.w159352 f).map_of_comp_eq (T := w340002) (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict w340002 fun a => m.w349825
    (S := w340002.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c _ => show T.ev x _ ∈ w340002 by rw [AlgHom.commutes]; exact c.2) h a.2)
    (T.ev x : T.R →+* ℂ) rfl).isAlgebraic.restrictScalars ℚ
theorem v080436.v456095 (l : m.v080436 A) (a : g ∈ m.Γ) (n : g ∉ A) {c : m.κ →₀ ℕ} (k : c ∈ m.χ) (Q : Ideal T.R) [i : Q.IsPrime]
    (e : ∀ b ∈ T.v062926 A, T.ρ g b - b ∈ Q) : m.v454453 c ∈ Q := by
  have := m.w570589 l.op ((fun b => T.ρ g b - b) '' T.v062926 A) (Set.image_subset_iff.2 fun b r => (w409063 A).sub_mem
    (m.w708764.1 (l.w006465 ⊤ a (w480886 r))).1 r) (w409063 A).one_mem (fun x q => absurd (A.inv_mem_iff.1 (m.w952731 l.op l.le (inv_mem a)
      fun b r => (w001073 g x b).symm.trans (sub_eq_zero.1 ((map_sub _ _ _).symm.trans (q _ ⟨b, r, rfl⟩))))) n) k
  rw [mul_one] at this
  exact i.radical_le_iff.2 (Ideal.span_le.2 (Set.image_subset_iff.2 e)) this
@[reducible] def v784864 (V : ValuationSubring ℂ) (le : A ≤ m.Γ) : Algebra (m.A V ⊤) (m.B V A) := (Subring.inclusion (m.w152723 le)).toAlgebra
theorem w250947 {R : Type} [CommRing R] {S S' : Subring R} (l : S ≤ S') (a : S) : Subring.inclusion l a = ⟨a.1, l a.2⟩ := rfl
theorem w517037 (le : A ≤ m.Γ) (a : m.A V ⊤) : letI := v784864 V le; algebraMap (m.A V ⊤) (m.B V A) a = ⟨a.1, m.w152723 le a.2⟩ := w250947 _ a
theorem w479249 (le : A ≤ m.Γ) {q : Ideal (m.B V A)} {a : m.A V ⊤} : letI := v784864 V le
    a ∈ q.under (m.A V ⊤) ↔ ⟨a.1, m.w152723 le a.2⟩ ∈ q := Ideal.mem_comap
theorem v080436.w670872 (l : m.v080436 A) (i : ∀ f ∈ T.v062926 m.Γ, IsIntegral (m.A V ⊤) f → f ∈ m.A V ⊤) : letI := v784864 V l.le
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : MulSemiringAction G (m.B V A)) (_ : Algebra.IsInvariant (m.A V ⊤) (m.B V A) G)
      (_ : SMulCommClass G (m.A V ⊤) (m.B V A)) (_ : FaithfulSMul (m.A V ⊤) (m.B V A)) (q : m.Γ →* G), Function.Surjective q ∧
      (∀ g, q g = 1 ↔ g.1 ∈ A) ∧ Nat.card G = A.relIndex m.Γ ∧ ∀ (g : m.Γ) (b : m.B V A), q g • b = ⟨_, l.w006465 V g.2 b.2⟩ := by
  letI := v784864 V l.le
  obtain ⟨G, _, _, _, q, w592866, k, cd, w942729⟩ := l.v738330 V
  refine ⟨G, inferInstance, inferInstance, inferInstance, ⟨fun b k => ⟨⟨_, i _ (fun g a => congrArg Subtype.val ((w942729 ⟨g, a⟩ b).symm.trans (k _))) (m.w708764.1 b.2).2⟩, rfl⟩⟩,
    ⟨w592866.forall.2 fun g a b => ?_⟩, (faithfulSMul_iff_algebraMap_injective _ _).2 (Subring.inclusion_injective _), q, w592866, k, cd, w942729⟩
  have e : q g • algebraMap (m.A V ⊤) (m.B V A) a = algebraMap (m.A V ⊤) (m.B V A) a := by
    rw [w517037]; exact (w942729 g _).trans (Subtype.ext (m.w887954 a.2 g g.2))
  rw [Algebra.smul_def a, Algebra.smul_def a, smul_mul', e]
theorem v080436.v108557 (l : m.v080436 A) (i : ∀ f ∈ T.v062926 m.Γ, IsIntegral (m.A V ⊤) f → f ∈ m.A V ⊤) (a : m.A V ⊤)
    (k : ∀ g (r : g ∈ m.Γ), g ∉ A → ∀ q : Ideal (m.B V A), q.IsPrime → (∀ b, ⟨_, l.w006465 V r b.2⟩ - b ∈ q) → ⟨_, m.w152723 l.le a.2⟩ ∈ q) :
    (Localization.awayMap (Subring.inclusion (m.w152723 l.le)) a).Etale ∧ (Localization.awayMap (Subring.inclusion (m.w152723 l.le)) a).Finite := by
  letI := v784864 V l.le
  obtain ⟨G, _, _, _, _, _, _, q, w592866, o, -, w942729⟩ := l.w670872 i
  exact w449936 (G := G) a (w592866.forall.2 fun g n r j e => k g g.2 (mt (o g).2 n) r j fun b => w942729 g b ▸ e b)
theorem w724730 (q : Ideal (m.B V A)) [q.IsPrime] : ∃ w : ValuationSubring T.Ω, ∀ b : m.B V A, T.ι b.1 ∈ w ∧
    (w.valuation (T.ι b.1) < 1 ↔ b ∈ q) := v485645 (f := T.ι.comp (m.B V A).subtype) (w644635.comp Subtype.val_injective) q
theorem v080436.w958002 (l : m.v080436 A) : m.w862183 ⊤ A := ⟨m.w152723 l.le, fun c k a e => l.v108557 (fun _ r _ => m.w903388 r) a fun g r n q _ i => by
  obtain ⟨w, u⟩ := w724730 q
  obtain ⟨Q, _, j⟩ := v903378 T.ι w fun f => m.w082776 T.ι w (fun a b => (u ⟨a, m.w152723 l.le b⟩).1) (m.w159352 f)
  exact (u _).2.1 ((j _).1 (e ▸ l.v456095 r n k Q fun b t => (j _).2 ((u _).2.2 (i ⟨b, w480886 t⟩))))⟩

namespace w767388
variable (h : m.w767388 V K π s p) (hp : p.Prime)
include h
theorem w657953 : (p : m.A V ⊤) ∈ m.v657442 V ⊤ := w891931 (c := p) (by simpa using h.w420516.1) _ (by simp)
theorem w631680 (c : w340002) (r) (q : Ideal (m.A V ⊤)) (n : q ≠ ⊤) (a : ⟨algebraMap w340002 T.R c, m.w320738 r⟩ ∈ q) : V.valuation (c : ℂ) < 1 :=
  by_contra fun z => n (q.eq_top_of_isUnit_mem a (.of_mul_eq_one ⟨_, m.w320738 (c := c⁻¹) (by simpa using inv_mem' V z)⟩
    (Subtype.ext ((map_mul _ _ _).symm.trans (by rw [mul_inv_cancel₀ fun e => z (by simp [e]), map_one]; rfl)))))
theorem w686654 (l : m.v080436 A) (c : m.w217210 V m.Γ x x') : ∃ g ∈ m.Γ, m.w217210 V A (g • x) x' := by
  let e (x : T.X) (a : m.w300491 V x) := (IsLocalRing.residue V).comp (((T.ev x : T.R →+* ℂ).comp (m.B V A).subtype).codRestrict V
    fun b => w263381 a.1 b.2)
  have k : ∀ a b : V, IsLocalRing.residue V a = IsLocalRing.residue V b ↔ V.valuation ((a : ℂ) - b) < 1 := fun a b =>
    Ideal.Quotient.eq.trans (V.valuation_lt_one_iff _)
  obtain ⟨g, a, r⟩ := l.conj V (.id _) (e x c.1) (e x' c.2.1) (by rintro _ rfl; simp) fun b r =>
    ⟨b, rfl, ((k _ _).2 (c.2.2 b.1 (m.w708764.2 ⟨r, (m.w708764.1 b.2).2⟩))).symm⟩
  exact ⟨_, inv_mem a, c.1.smul (inv_mem a), c.2.1, fun b t => w001073 g x b ▸ (k _ _).1 (r ⟨b, t⟩).symm⟩
include hp
theorem w356739 (a : f ∈ T.v062926 A) : ∃ n : ℕ, (p : T.R) ^ n * f ∈ m.B V A :=
  (h.den hp f).imp fun _ i => m.w708764.2 ⟨(w409063 A).mul_mem (pow_mem (natCast_mem _ p) _) a, i⟩
theorem w225901 (q : Ideal (m.A V ⊤)) [i : q.IsPrime] (a : (p : m.A V ⊤) ∈ q) : m.v657442 V ⊤ ≤ q := Ideal.span_le.2 fun b ⟨c, l, e⟩ => by
  have p0 : (p : w340002) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨n, r⟩ := v447657 hp V h.w420516.1 (isAlgebraic_nat p) (mem_algebraicClosure_iff.1 c.2) (Nat.cast_ne_zero.2 hp.ne_zero) l
  refine i.mem_of_pow_mem n (q.mem_of_dvd ⟨⟨_, m.w320738 (c := c ^ n / p) ((V.valuation_le_one_iff _).1 (by
    simpa using div_le_one_of_le₀ r.le zero_le))⟩, Subtype.ext ?_⟩ a)
  rw [Subring.coe_pow, e, ← map_pow, ← congrArg (algebraMap w340002 T.R) (mul_div_cancel₀ (c ^ n) p0), map_mul, map_natCast]; rfl
theorem v456095 (o : A ∈ T.Op) (le : A ≤ m.Γ) (e : m.w862183 V A) (a : g ∈ m.Γ) (c : m.w217210 V A (g • x) x) : g ∈ A := by
  obtain ⟨l, e⟩ := e
  obtain ⟨d, k, u⟩ := c.2.1.2
  have z : ∀ f ∈ m.A V ⊤, T.ev (g • x) f = T.ev x f := fun f k => by rw [← T.w231077 g f x, m.w887954 k g a]
  let φ (x : T.X) (a : m.w300491 V x) := ((T.ev x : T.R →+* ℂ).comp (m.B V A).subtype).codRestrict V fun b => w263381 a.1 b.2
  let t := Subring.inclusion l ⟨_, m.w583846 V d⟩
  have u1 : IsUnit (φ x c.2.1 t) := (V.valuation_eq_one_iff _).2 u
  have w780697 : IsUnit (φ _ c.1 t) := (V.valuation_eq_one_iff _).2 ((congrArg _ (z _ (m.w583846 V d))).trans u)
  have := w330748 (w183867 (e d k ⟨_, m.w583846 V d⟩ rfl).1) _ (IsLocalRing.maximalIdeal.isMaximal V).ne_top
    (IsLocalization.Away.lift t w780697) (IsLocalization.Away.lift t u1) (by
      rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext fun b => Subtype.ext (z (Subring.inclusion l b).1 (by rw [w250947]; exact b.2))) fun b => Ideal.Quotient.eq.1 (RingHom.congr_fun (IsLocalization.ringHom_ext
        (j := (Ideal.Quotient.mk _).comp _) (k := (Ideal.Quotient.mk _).comp _) (.powers t) (by
      rw [RingHom.comp_assoc, RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext fun b => Ideal.Quotient.eq.2 ((V.valuation_lt_one_iff _).2 (c.2.2 b.1 b.2)))) b)
  refine m.w952731 (x := x) o le a fun f r => ?_
  obtain ⟨n, q⟩ := h.w356739 hp r
  have := RingHom.congr_fun this (algebraMap (m.B V A) _ ⟨_, q⟩)
  rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at this
  replace this : T.ev (g • x) (p ^ n * f) = T.ev x (p ^ n * f) := congrArg Subtype.val this
  simpa [hp.ne_zero] using this
theorem w699678 (l : m.v080436 A) (u : ∀ g ∈ m.Γ, ∀ w, m.v878938 V w → (∀ b ∈ m.B V A, w.valuation (T.ι (T.ρ g b - b)) < 1) → g ∈ A) :
    m.w862183 V A := by
  letI := v784864 V l.le
  haveI := h.w844389
  obtain ⟨G, _, _, _, _, _, _, κ, w592866, w802905, -, w942729⟩ := l.w670872 fun _ => h.v308409
  haveI := Algebra.IsInvariant.isIntegral (m.A V ⊤) (m.B V A) G
  have u' : ∀ (g : m.Γ) (r : Ideal (m.B V A)), r.IsPrime → r.under (m.A V ⊤) = m.v657442 V ⊤ →
      (∀ b, κ g • b - b ∈ r) → g.1 ∈ A := fun g r _ e i => by
    obtain ⟨w, k⟩ := w724730 r
    exact u g g.2 w (fun a => ⟨(k ⟨_, m.w152723 l.le a.2⟩).1, (k ⟨_, m.w152723 l.le a.2⟩).2.trans (by rw [← e, w479249])⟩) fun b t =>
      (k _).2.2 (w942729 g _ ▸ i ⟨b, t⟩ :)
  choose t t1 t2 using fun g : G => show ∃ t ∉ m.v657442 V ⊤, g ≠ 1 →
      t ∈ (Ideal.span (Set.range fun b : m.B V A => g • b - b)).under (m.A V ⊤) by
    by_contra! k
    obtain ⟨g, rfl⟩ := w592866 g
    obtain ⟨r, a, b, c⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (m.v657442 V ⊤) _ fun t z => by_contra fun n => (k t n).2 z
    exact (k 1 ((Ideal.ne_top_iff_one _).1 h.w844389.ne_top)).1 ((w802905 g).2
      (u' g r b c fun b => a (Ideal.subset_span ⟨b, rfl⟩)))
  have w823203 : ∏ g, t g ∉ m.v657442 V ⊤ := fun z => let ⟨g, _, z⟩ := h.w844389.prod_mem_iff.1 z; t1 g z
  refine ⟨m.w152723 l.le, fun c k a e => l.v108557 (fun _ => h.v308409) a fun g r n q hq i => by_contra fun z => ?_⟩
  have w586492 : ∀ g (r : g ∈ m.Γ), g ∉ A → ∀ q : Ideal (m.B V A), q.IsPrime → (∀ b, ⟨_, l.w006465 V r b.2⟩ - b ∈ q) →
      (p : m.A V ⊤) ∈ q.under _ ∨ a ∈ q.under _ := fun g r n q _ i => or_iff_not_imp_left.2 fun z => by
    obtain ⟨w, v⟩ := w724730 q
    have p1 : w.valuation (T.ι p) = 1 := (w626910 w (v p).1).2 (mt (v p).2.1 (by simpa [Ideal.mem_comap] using z))
    obtain ⟨Q, j, o⟩ := v903378 T.ι w fun f => by
      obtain ⟨N, d⟩ := h.den hp f
      have := (w.valuation_le_one_iff _).2 (m.w082776 T.ι w (fun a b => (v ⟨a, m.w152723 l.le b⟩).1) d)
      rwa [map_mul, map_mul, map_pow, map_pow, p1, one_pow, one_mul, w.valuation_le_one_iff] at this
    refine (w479249 l.le).2 <| (v ⟨_, m.w152723 l.le a.2⟩).2.1 ((o _).1 (e.symm.subst (motive := (· ∈ Q)) (l.v456095 r n k Q fun b t => ?_)))
    obtain ⟨N, d⟩ := h.w356739 hp t
    refine (j.mem_or_mem ?_).resolve_left fun z : (p : T.R) ^ N ∈ Q => ((o _).1 (j.mem_of_pow_mem N z)).ne p1
    simpa [mul_sub] using (o _).2 ((v _).2.2 (i ⟨_, d⟩))
  have sq := h.w225901 hp (q.under (m.A V ⊤)) ((w586492 g r n q hq i).resolve_right (mt (w479249 l.le).1 z))
  obtain ⟨N, b, w779527⟩ := h.gen.2 c k
  let J (I : Fin (T.n + 1) → m.κ) : m.A V ⊤ := ⟨_, mul_mem (m.w643224 V (I 0)) (m.w236120 (h.gen.1 I))⟩
  obtain ⟨I, hI⟩ : ∃ I, algebraMap _ (m.B V A) (J I) ∉ q := by
    by_contra! w
    refine z ((w479249 l.le).1 ((Ideal.IsPrime.under (m.A V ⊤) q).mem_of_pow_mem (r := a) N ?_))
    rw [show a ^ N = ∑ I, ⟨_, m.w236120 (b I).2⟩ * J I from Subtype.ext (by simp [J, e, w779527])]
    exact sum_mem fun I _ => Ideal.mul_mem_left _ _ (Ideal.mem_comap.2 (w I))
  obtain ⟨y, w223984, y2, w501625⟩ := w938869 (B := m.B V A) (Subring.inclusion (m.w133489 V)) (fun b => ⟨_, m.w643224 V (I b)⟩) (a * J I) p (∏ g, t g)
    (m.v657442 V ⊤) q (h.w368920 ⊤ le_top c k I _ _ _ (congrArg (· * _) e) fun _ => rfl)
    (l.v108557 (fun _ => h.v308409) _ fun g r n q hq i => (w479249 l.le).1 <| (w586492 g r n q hq i).elim (Ideal.mul_mem_right _ _)
      fun z => Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ z)).1
    (l.v108557 (fun _ => h.v308409) _ fun g r n q _ i => (w479249 l.le).1 <| (q.under (m.A V ⊤)).mul_mem_right _ (Ideal.prod_mem _ (Finset.mem_univ _)
      (Ideal.comap_mono (Ideal.span_le.2 (Set.range_subset_iff.2 fun b => by rw [w942729]; exact i b)) (t2 (κ ⟨g, r⟩) (mt (w802905 _).1 n))))).1
    (Nat.cast_ne_zero.2 hp.ne_zero) (fun z => w823203 (z ▸ zero_mem _)) (fun w => (hq.mem_or_mem ((map_mul _ _ _).subst (motive := (· ∈ q)) w)).elim z hI)
    (fun n j b ⟨d, w⟩ => by
      have p0 : (p : T.R) ^ n * ((p ^ n : w340002)⁻¹ • b.1) = b.1 := by
        rw [← map_natCast (algebraMap w340002 T.R), ← map_pow, ← Algebra.smul_def, smul_inv_smul₀ (by simp [hp.ne_zero])]
      refine ⟨⟨_, m.w708764.2 ⟨(w409063 A).smul_mem (m.w708764.1 b.2).1 _, h.w733006 fun v o => ?_⟩⟩, Subtype.ext (by simpa using p0.symm)⟩
      have : (∏ g, t g).1 ^ j * ((p ^ n : w340002)⁻¹ • b.1) = d.1 := mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.2 hp.ne_zero)) (by
        rw [w517037, map_natCast] at w; rw [mul_left_comm, p0]; exact congrArg Subtype.val w)
      have := (v.valuation_le_one_iff _).2 (this ▸ o.int (m.w708764.1 d.2).2)
      rwa [map_mul, map_mul, map_pow, map_pow, o.v791575 w823203, one_pow, one_mul, v.valuation_le_one_iff] at this)
    (Ideal.span_mono fun b ⟨d, v, w⟩ => ⟨⟨b.1, d, ⟨(V.valuation_le_one_iff _).1 v.le, trivial⟩, w.symm⟩, Ideal.mem_comap.1 (sq (w891931 v b w)), rfl⟩) (by
      rintro ⟨_, d, v, rfl⟩ w
      exact w891931 (h.w631680 d v.1 (q.under _) (Ideal.comap_ne_top _ hq.ne_top) (Ideal.mem_comap.2 w)) _ rfl)
  exact n (u' ⟨g, r⟩ y w223984 y2 (w501625 (MulSemiringAction.toAlgEquiv _ _ (κ ⟨g, r⟩)) fun b => by
    rw [MulSemiringAction.toAlgEquiv_apply, w942729]; exact i b))
theorem w731500 (l : m.v080436 A) (a : g ∈ m.Γ) (e : ∀ b ∈ m.B V A, T.ρ g b = b) : g ∈ A := by_contra fun n => by
  obtain ⟨x, -, c, k, u⟩ := h.w344779
  have := l.v456095 a n k ⊥ fun b t => by
    obtain ⟨N, d⟩ := h.w356739 hp t
    simpa [hp.ne_zero, sub_eq_zero] using e _ d
  simp [show m.v454453 c = 0 from this] at u
theorem split (le : A ≤ m.Γ) (u : m.v878938 V w) (b : f ∈ m.B V A) (n : f ≠ 0) : ∃ c : w340002, (c : ℂ) ∈ V ∧ ∃ s ∈ m.B V A, ∃ r ∈ m.B V A,
    w.valuation (T.ι s) = 1 ∧ w.valuation (T.ι r) = 1 ∧ s * f = algebraMap w340002 T.R c * r := by
  obtain ⟨c, e⟩ := h.val u (T.ι f)
  have c0 := e ▸ (map_ne_zero w.valuation).2 ((map_ne_zero_iff _ w644635).2 n)
  obtain ⟨s, s1, r, r1, v, q⟩ := h.v807956 le u (m.w708764.1 b).1 ((w409063 A).algebraMap_mem c) (fun z => c0 (by simp [z]))
    ((w.valuation_le_one_iff _).1 (by rw [map_div₀, e, div_self c0]))
  refine ⟨c, (u.w220534 c).1 ((w.valuation_le_one_iff _).1 (e ▸ (w.valuation_le_one_iff _).2 (u.int (m.w708764.1 b).2))), s, s1, r, r1, v,
    mul_right_cancel₀ c0 ?_, q.trans (mul_comm _ _)⟩
  rw [← map_mul, ← map_mul, ← q, map_mul, map_mul, v, e]
theorem w050328 (l : m.v080436 A) (n : ¬ p ∣ A.relIndex m.Γ) : m.w862183 V A := h.w699678 hp l fun g a w u i => h.w731500 hp l a fun b t => by
  letI := v784864 V l.le
  obtain ⟨G, _, _, _, _, _, _, κ, -, -, cd, w942729⟩ := l.w670872 fun _ => h.v308409
  obtain ⟨q, _, e⟩ := u.w481399 A
  refine congrArg Subtype.val ((w942729 ⟨g, a⟩ ⟨b, t⟩).symm.trans <| v974137.T.w050328 (G := q.inertia G) q (fun g b => g.2 b) (fun z => ((e _).1 z).ne
    ((congrArg _ (map_natCast (T.ι.comp (m.B V A).subtype) _)).trans (w290551 w hp (by simpa using (u p).2.2 h.w657953)
      fun d => n (cd ▸ d.trans (Subgroup.card_subgroup_dvd_card _))))) (fun b z => ?_)
    ⟨κ ⟨g, a⟩, fun b => by rw [w942729]; exact (e _).2 (i b.1 b.2)⟩ ⟨b, t⟩)
  obtain ⟨c, v, s, s1, r, r1, s2, r2, k⟩ := h.split hp l.le u b.2 fun q => z (Subtype.ext q)
  exact ⟨algebraMap (m.A V ⊤) _ ⟨_, m.w320738 v⟩, ⟨s, s1⟩, ⟨r, r1⟩, fun g => smul_algebraMap g.1 _, fun z => ((e _).1 z).ne s2,
    fun z => ((e _).1 z).ne r2, Subtype.ext k⟩
theorem star (l : m.v080436 A) (w368920 : m.w862183 V A) {σ : ℂ ≃+* ℂ} {Φ : T.R ≃+* T.R} (w302158 : T.w926396 σ Φ) (w711549 : w810138.w527224.w521768 V σ)
    (z : ∀ i, Φ (m.z i) = m.z i) (co : ∀ f ∈ T.v062926 A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) (c : m.w300491 V x) (r : m.v542217 w340002 x)
    (mv : T.w737117 σ Φ A x x) (b : f ∈ m.B V A) : Φ f ∈ m.B V A ∧ (∀ w, m.v878938 V w → w.valuation (T.ι (Φ f - f)) < 1) ∧
      ∀ x, m.w300491 V x → V.valuation (T.ev x (Φ f - f)) < 1 := by
  letI := v784864 V l.le
  obtain ⟨G, _, _, _, _, _, _, κ, w592866, o, -, w942729⟩ := l.w670872 fun _ => h.v308409
  have k : ∀ a : w340002, (a : ℂ) ∈ V → ∃ d : w340002, V.valuation (d : ℂ) < 1 ∧ Φ (algebraMap w340002 T.R a) = algebraMap w340002 T.R (a + d) := fun a v =>
    ⟨⟨σ a, mem_algebraicClosure_iff.2 (w810138.w557246.w068119 σ.toRingHom (mem_algebraicClosure_iff.1 a.2))⟩ - a,
      w711549 _ (mem_algebraicClosure_iff.1 a.2) v, w652441 fun x => by rw [w302158.1, add_sub_cancel, AlgHom.commutes]; rfl⟩
  have w500368 : ∀ a ∈ m.A V ⊤, Φ a ∈ m.A V ⊤ := m.w349825 (S := (m.A V ⊤).comap Φ.toRingHom) (fun a v => show Φ _ ∈ m.A V ⊤ by
    obtain ⟨d, l, e⟩ := k a v
    rw [e]; exact m.w320738 (add_mem v ((V.valuation_le_one_iff _).1 l.le))) fun i => show Φ _ ∈ m.A V ⊤ by rw [z]; exact m.w643224 V i
  have w044747 : ∀ f ∈ m.B V A, Φ f ∈ m.B V A := fun f b => m.w708764.2 ⟨fun g a => by
    rw [← co f (m.w708764.1 b).1 g (l.le a), (m.w708764.1 b).1 g a], m.w353934 Φ.toRingHom (fun a t =>
      isIntegral_algebraMap (x := (⟨_, w500368 a t⟩ : m.A V ⊤))) (m.w708764.1 b).2⟩
  obtain ⟨Ψ, w381964⟩ : ∃ Ψ : m.B V A →+* m.B V A, ∀ b, (Ψ b).1 = Φ b := ⟨Φ.toRingHom.restrict _ _ w044747, fun _ => rfl⟩
  obtain ⟨w, u⟩ := h.w290733
  obtain ⟨q, _, e⟩ := u.w481399 A
  obtain ⟨d, _, e'⟩ := w578265 (A := A) c.1
  have w456038 : ∀ (g : G) b, Ψ (g • b) = g • Ψ b := w592866.forall.2 fun g b => Subtype.ext (by
    simp only [w942729, w381964]; exact co _ (m.w708764.1 b.2).1 g g.2)
  have w475049 : ∀ a : m.A V ⊤, Ψ (algebraMap _ _ a) - algebraMap _ _ a ∈ q := fun a => by
    obtain ⟨a', t, v⟩ := m.w349825 (S := (((Ideal.Quotient.mk q).comp Ψ).eqLocus (Ideal.Quotient.mk q)).map (m.B V A).subtype)
      (fun a v => ⟨⟨_, m.w152723 l.le (m.w320738 v)⟩, Ideal.Quotient.eq.2 ((e _).2 (by
        obtain ⟨d, l, e⟩ := k a v
        simpa [w381964, e] using (u.w246155 d).2 l)), rfl⟩)
      (fun i => ⟨⟨_, m.w152723 l.le (m.w643224 V i)⟩, congrArg (Ideal.Quotient.mk q) (Subtype.ext ((w381964 _).trans (z i))), rfl⟩) a.2
    rw [← (Subtype.ext v : a' = algebraMap _ _ a)]
    exact Ideal.Quotient.eq.1 t
  have w303567 : ∀ g : G, (∀ b, g • b - b ∈ d) → g = 1 := w592866.forall.2 fun g i => (o g).2 (A.inv_mem_iff.1 (h.v456095 hp l.op l.le w368920
    (inv_mem g.2) ⟨c.smul (inv_mem g.2), c, fun b t => by simpa [w942729, w001073] using (e' _).1 (i ⟨b, t⟩)⟩))
  have w824431 : ∀ b, Ψ b - b ∈ d := fun b => (e' _).2 (by
    simpa [w381964, mv _ (m.w708764.1 b.2).1] using w711549 _ (w873009 r _) (w263381 c.1 b.2))
  have key : ∀ y : Ideal (m.B V A), y.IsPrime → m.v657442 V ⊤ ≤ y.under _ → ⟨_, sub_mem (w044747 f b) b⟩ ∈ y := fun y _ t => by
    rw [show (⟨_, sub_mem (w044747 f b) b⟩ : m.B V A) = Ψ ⟨f, b⟩ - ⟨f, b⟩ from Subtype.ext (by simp [w381964])]
    exact v974137.T.star (A := m.A V ⊤) q d y (fun a t => (w479249 l.le).2 ((e' _).2 (w992355 c.1 ((u a).2.1 ((e _).1 ((w479249 l.le).1 t))))))
      (fun a v => t ((u a).2.1 ((e _).1 ((w479249 l.le).1 v)))) Ψ w456038 w475049 w303567 w824431 ⟨f, b⟩
  refine ⟨w044747 f b, fun w u => ?_, fun x c => ?_⟩
  · obtain ⟨y, i, e⟩ := u.w481399 A
    exact (e _).1 (key y i fun a t => (w479249 l.le).2 ((e _).2 ((u a).2.2 t)))
  · obtain ⟨y, i, e⟩ := w578265 (A := A) c.1
    exact (e _).1 (key y i fun a t => (w479249 l.le).2 ((e _).2 (w992355 c.1 t)))
end w767388

end w581521.w397618.w534253.w558391
