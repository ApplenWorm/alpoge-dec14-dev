import P.M00373
import P.M48009

set_option autoImplicit false
noncomputable section
namespace w581521.w397618.w534253
open w581521.v974137.T Matrix
variable {T : w534253} {f : T.R} {g : T.G} {A : Subgroup T.G} {m m' : T.w558391} {V : ValuationSubring ℂ} {K K' : IntermediateField ℚ ℂ}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {π' : Matrix (Fin (T.n + 1)) m'.κ ℤ} {s' : m'.κ → ℤ}
  {p : ℕ} {x : T.X} {z : T.R} {ε : T.R →+* T.F}

def w639696 (z : T.R) (ε : T.R →+* T.F) : Prop := z ≠ 0 ∧ ∀ j f, T.v593690 j f → T.φ (ε f) = T.ι f / T.ι z ^ j
theorem v874003 (w617143 : T.v593690 1 z) (z0 : z ≠ 0) : ∃ ε, w639696 z ε := by
  let e := (Polynomial.eval₂RingHom T.ι (T.ι z)⁻¹).comp (T.w868153 : T.R →+* _)
  have k : ∀ j f, T.v593690 j f → e f = T.ι f / T.ι z ^ j := fun j f h => by simp [e, w929262 h, div_eq_mul_inv]
  have r : ∀ f, e f ∈ T.φ.range := fun f => by
    obtain ⟨N, g, a, rfl⟩ := T.w779923 f
    rw [map_sum]
    exact sum_mem fun j _ => (T.w101846 _).2 ⟨j, g j, z ^ j, a j, by have := w524589 w617143 j; rwa [one_mul] at this, by rw [k j _ (a j), map_pow]⟩
  let q := RingEquiv.ofBijective T.φ.rangeRestrict ⟨fun _ _ h => T.φ.injective (congrArg Subtype.val h), T.φ.rangeRestrict_surjective⟩
  exact ⟨q.symm.toRingHom.comp (e.codRestrict _ r), z0, fun j f h => (congrArg Subtype.val (q.apply_symm_apply ⟨_, r f⟩)).trans (k j f h)⟩
theorem w639696.mul (e : w639696 z ε) {a b : T.R} {t : T.F} (h : T.ι a = T.φ t * T.ι b) : ε a = t * ε b := by
  obtain ⟨j, f, g, u, v, q⟩ := (T.w101846 _).1 ⟨t, rfl⟩
  by_cases c : g = 0
  · obtain rfl : t = 0 := by simpa [c] using q
    rw [w644635 (h.trans (by simp) : _ = T.ι 0), map_zero, zero_mul]
  have w586492 := (map_ne_zero_iff _ w644635).2 c
  have z0 := (map_ne_zero_iff _ w644635).2 e.1
  have := congrArg (fun y => T.φ (ε y)) (w644635 (show T.ι (a * g) = T.ι (f * b) by rw [map_mul, map_mul, h, q]; field_simp))
  simp only [map_mul, e.2 j f u, e.2 j g v] at this
  refine T.φ.injective (mul_right_cancel₀ (div_ne_zero w586492 (pow_ne_zero j z0)) ?_)
  rw [this, map_mul, q]; field_simp
theorem v455516 {a b : T.R} {j : ℕ} (u : T.v593690 j a) (v : T.v593690 j b) : ∃ t, T.φ t = T.ι a / T.ι b := (T.w101846 _).2 ⟨j, a, b, u, v, rfl⟩
theorem w213181 {F : Type} [Field F] (c : w340002 →+* F) (d : Derivation ℤ F F) (a : w340002) : d (c a) = 0 := by
  haveI := c.charZero_iff c.injective |>.1 inferInstance
  have i := (Algebra.IsIntegral.isIntegral (R := ℚ) a).map c.toRatAlgHom
  have := (Derivation.mk' d.toLinearMap.toAddMonoidHom.toRatLinearMap d.leibniz).map_aeval (minpoly ℚ (c.toRatAlgHom a)) (c.toRatAlgHom a)
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_zero] at this
  exact this.resolve_left ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ _))
theorem w442158 {F Ω S S' : Type} [Field F] [Field Ω] [CommRing S] [CommRing S'] (φ : F →+* Ω) (w : ValuationSubring Ω)
    (d : Derivation ℤ F F) (f : S →+* S') (e : S' →+* F) (r : S') (q : ∀ b, φ (e b) ∈ w)
    (w368920 : ((algebraMap S' (Localization.Away r)).comp f).Etale) (v : w.valuation (φ (e r)) = 1) (k : ∀ a, φ (d (e (f a))) ∈ w)
    (b : S') : φ (d (e b)) ∈ w := by
  have i : IsUnit (e.codRestrict (w.toSubring.comap φ) q r) := .of_mul_eq_one ⟨(e r)⁻¹, show φ _ ∈ w by
    rw [map_inv₀]; exact inv_mem' w v.not_lt⟩ (Subtype.ext (mul_inv_cancel₀ fun z : e r = 0 => by simp [z] at v))
  have := w831289 w368920 _ (IsLocalization.Away.lift r i) d (fun a => by rw [RingHom.comp_apply, IsLocalization.Away.lift_eq]; exact k a)
    (algebraMap _ _ b)
  rwa [IsLocalization.Away.lift_eq] at this

namespace w558391
theorem w223684 {L : Type} [Field L] (ψ : T.R →+* L) (W : ValuationSubring L) (h : ∀ i, ψ (m.z i) ∈ W) (c : m.κ →₀ ℕ) :
    W.valuation (ψ (m.v454453 c)) = 1 ↔ ∀ i ∈ c.support, W.valuation (ψ (m.z i)) = 1 := by
  simp only [v454453, Finsupp.prod, map_prod, map_pow]
  rw [Finset.prod_eq_one_iff_of_le_one fun i _ => pow_le_one₀ zero_le ((W.valuation_le_one_iff _).2 (h i))]
  exact forall₂_congr fun i a => pow_eq_one_iff_of_nonneg zero_le (Finsupp.mem_support_iff.1 a)
theorem w074953 : m.w300491 V x ↔ (∀ i, T.ev x (m.z i) ∈ V) ∧ ∃ c ∈ m.χ, ∀ i ∈ c.support, V.valuation (T.ev x (m.z i)) = 1 :=
  and_congr_right fun h => exists_congr fun c => and_congr_right fun _ => w223684 (T.ev x : T.R →+* ℂ) V h c
theorem v928440 {c : m.κ →₀ ℕ} (k : c ∈ m.χ) : c.support.Nonempty :=
  Finsupp.support_nonempty_iff.2 fun z => m.w872670.1.ne' (by rw [← m.w872670.2 c k, z, map_zero])
theorem w395293 (t : ℂˣ) (x : T.X) (i : m.κ) : T.ev (t • x) (m.z i) = t * T.ev x (m.z i) := (m.w617143 i t x).trans (by rw [pow_one])
theorem w096560 (m : T.w558391) (x : T.X) : ∃ i, T.ev x (m.z i) ≠ 0 :=
  let ⟨_, a, b⟩ := ((m.w715738 _).1 ⟨x, rfl⟩).1; (v928440 a).imp b
theorem w361497 : (∃ t : ℂˣ, m.w300491 V (t • x)) ↔ ∃ c ∈ m.χ, ∀ i ∈ c.support, ∀ j,
    V.valuation (T.ev x (m.z j)) ≤ V.valuation (T.ev x (m.z i)) := by
  simp only [w074953, w395293, ← V.valuation_le_one_iff, map_mul]
  refine ⟨fun ⟨t, a, c, k, b⟩ => ⟨c, k, fun i r j => le_of_mul_le_mul_left ((a j).trans_eq (b i r).symm) (by simp [zero_lt_iff])⟩,
    fun ⟨c, k, b⟩ => ?_⟩
  obtain ⟨i, r⟩ := v928440 k
  obtain ⟨j, n⟩ := m.w096560 x
  have n' : T.ev x (m.z i) ≠ 0 := fun z => n (by simpa [z] using b i r j)
  exact ⟨(Units.mk0 _ n')⁻¹, fun j => by simpa using inv_mul_le_one_of_le₀ (b i r j) zero_le, c, k, fun j q => by
    simp [le_antisymm (b i r j) (b j q i), n']⟩
theorem w300491.v791575 (a : m.w300491 V x) {t : ℂˣ} (u : V.valuation t.1 = 1) : m.w300491 V (t • x) := by
  simpa only [w074953, w395293, ← V.valuation_le_one_iff, map_mul, u, one_mul] using a
theorem w339342 (a : ∀ j, IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j))) (b : ∀ i, IsIntegral (m'.A V ⊤) (T.ρ g (m.z i))) (c : m.w300491 V x)
    {t : ℂˣ} (d : m'.w300491 V (t • g • x)) : m'.w300491 V (g • x) := by
  obtain ⟨_, k, u⟩ := (w074953.1 c).2
  obtain ⟨i, r⟩ := v928440 k
  obtain ⟨_, k', u'⟩ := (w074953.1 d).2
  obtain ⟨j, r'⟩ := v928440 k'
  have e := (V.valuation_le_one_iff _).2 (m'.w082776 (T.ev (t • g • x) : T.R →+* ℂ) V (m'.w321603 d.1) (b i))
  have e' := (V.valuation_le_one_iff _).2 (m.w082776 (T.ev x : T.R →+* ℂ) V (m.w321603 c.1) (a j))
  have v := u' j r'
  rw [RingHom.coe_coe, ← T.w067924, T.w231077, w395293, map_mul, u i r, mul_one] at e
  rw [RingHom.coe_coe, w001073, inv_inv] at e'
  rw [w395293] at v
  simpa using d.v791575 (t := t⁻¹) (by simp [(w810138.w557246.w613763 _ e e' v).1])
theorem w971319 (a : ∀ j, IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j))) (b : ∀ i, IsIntegral (m'.A V ⊤) (T.ρ g (m.z i)))
    (c : ∀ x, m.w300491 V x → m'.w300491 V (g • x)) (d : ∀ x, m'.w300491 V x → m.w300491 V (g⁻¹ • x)) : m.v463352 V m' g := by
  have k : ∀ (m m' : T.w558391) (g : T.G), (∀ i, IsIntegral (m'.A V ⊤) (T.ρ g (m.z i))) → ∀ f ∈ m.B V ⊥, T.ρ g f ∈ m'.B V ⊥ :=
    fun m m' g b f h => m'.w708764.2 ⟨fun t r => by simp [Subgroup.mem_bot.1 r], m.w353934 (T.ρ g : T.R →+* T.R) (m.w349825
      (S := (integralClosure (m'.A V ⊤) T.R).toSubring.comap (T.ρ g : T.R →+* T.R)) (fun c v => show IsIntegral _ (T.ρ g _) by
        rw [AlgEquiv.commutes]; exact isIntegral_algebraMap (x := (⟨_, m'.w320738 v⟩ : m'.A V ⊤))) b) (m.w708764.1 h).2⟩
  exact ⟨fun f => ⟨fun h => by simpa using k m' m g⁻¹ a _ h, k m m' g b f⟩, fun x => ⟨fun h => by simpa using d _ h, c x⟩⟩
theorem w312394 {i : m.κ} (e : w639696 (m.z i) ε) (hc : ∀ c : w340002, (c : ℂ) ∈ V → T.ι (algebraMap w340002 T.R c) ∈ w)
    (w382937 : ∀ j, w.valuation (T.ι (m.z j)) ≤ w.valuation (T.ι (m.z i))) : ∀ a ∈ m.A V K, T.φ (ε a) ∈ w :=
  m.w349825 (S := w.toSubring.comap (T.φ.comp ε)) (fun c v => show T.φ (ε _) ∈ w by simpa [e.2 0 _ (w185959 c)] using hc c v) fun j =>
    show T.φ (ε _) ∈ w by rw [e.2 1 _ (m.w617143 j), pow_one, ← w.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (w382937 j) zero_le
theorem w442186 (e : w639696 z ε) (I : Fin (T.n + 1) → m.κ) : T.φ (ε (m.J I)) = T.ι (m.J I) / T.ι z ^ (T.k * (T.n + 1) + 1) := by
  choose t ht using fun b : Fin T.n => v455516 (m.w617143 (I b.succ)) (m.w617143 (I 0))
  have q := (m.jac I t ht).trans (by rw [w907786, ← mul_assoc, mul_comm, ← map_pow, ← map_mul])
  have d := w288762 (w524589 (m.w617143 (I 0)) (T.k * (T.n + 1))) T.w450665.2
  rw [one_mul] at d
  rw [e.mul q, map_mul, e.2 _ _ d, q, mul_div_assoc]

namespace w767388
variable (h : m.w767388 V K π s p)
include h
theorem w291283 (u : m.v878938 V w) : ∃ c ∈ m.χ, w.valuation (T.ι (m.v454453 c)) = 1 :=
  let ⟨_, a, c, k, b⟩ := h.w344779; ⟨c, k, u.v791575 (a := ⟨_, m.w583846 V c⟩) fun z => (w992355 a z).ne b⟩
theorem w667821 (hc : ∀ c : w340002, (c : ℂ) ∈ V → T.ι (algebraMap w340002 T.R c) ∈ w) {c : m.κ →₀ ℕ} (k : c ∈ m.χ)
    (w382937 : ∀ i ∈ c.support, ∀ j, w.valuation (T.ι (m.z j)) ≤ w.valuation (T.ι (m.z i))) : ∃ (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F),
      (∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0))) ∧ m.z (I 0) ≠ 0 ∧
      (∀ j, w.valuation (T.ι (m.z j)) ≤ w.valuation (T.ι (m.z (I 0)))) ∧ w.valuation (T.w907786 t) = w.valuation (T.ι (m.z (I 0))) := by
  obtain ⟨i, r⟩ := v928440 k
  obtain ⟨j, n⟩ := m.w096560 h.w344779.choose
  have v0 : w.valuation (T.ι (m.z i)) ≠ 0 := fun z => n (by
    rw [show m.z j = 0 by simpa [z] using w382937 i r j, map_zero])
  obtain ⟨ε, e⟩ := v874003 (m.w617143 i) fun z => v0 (by simp [z])
  have a := w312394 (K := K) e hc (w382937 i r)
  have le := fun b q => (w.valuation_le_one_iff _).2 (a b q)
  have w337609 : ∀ j, w.valuation (T.φ (ε (m.z j))) = 1 ↔ w.valuation (T.ι (m.z j)) = w.valuation (T.ι (m.z i)) := fun j => by
    rw [e.2 1 _ (m.w617143 j), pow_one, map_div₀, div_eq_one_iff_eq v0]
  obtain ⟨N, b, w779527⟩ := h.gen.2 c k
  obtain ⟨I, hI⟩ : ∃ I, w.valuation (T.φ (ε (m.z (I 0))) * T.φ (ε (m.J I))) = 1 := by
    by_contra! q
    have := congrArg (fun y => w.valuation ((T.φ.comp ε) y)) w779527
    simp only [map_pow, (w223684 (T.φ.comp ε) w (fun j => a _ (m.w643224 V j)) c).2 fun j t => (w337609 j).2 (le_antisymm (w382937 i r j) (w382937 j t i)),
      one_pow, map_sum, map_mul (T.φ.comp ε)] at this
    exact (Valuation.map_sum_lt _ one_ne_zero fun I _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right (le _ (b I).2) zero_le
      (lt_of_le_of_ne ((w.valuation_le_one_iff _).2 (mul_mem (a _ (m.w643224 V _)) (a _ (h.gen.1 I)))) (q I)))).ne' this
  obtain ⟨u1, w780697⟩ := w810138.w557246.w613763 _ (le _ (m.w643224 V _)) (le _ (h.gen.1 I)) hI
  choose t ht using fun b : Fin T.n => v455516 (m.w617143 (I b.succ)) (m.w617143 (I 0))
  rw [w337609] at u1
  rw [w442186 e, m.jac I t ht, map_div₀, map_mul, map_pow, map_pow, u1, pow_succ, mul_div_mul_left _ _ (pow_ne_zero _ v0),
    div_eq_one_iff_eq v0] at w780697
  exact ⟨I, t, ht, fun z => v0 (by simp [← u1, z]), fun j => u1 ▸ w382937 i r j, w780697.trans u1.symm⟩
theorem w107538 (le : A ≤ m.Γ) (w368920 : m.w862183 V A) (u : m.v878938 V w) {I : Fin (T.n + 1) → m.κ} {t : Fin T.n → T.F}
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0))) (w617143 : w.valuation (T.ι (m.z (I 0))) = 1)
    (v1 : w.valuation (T.w907786 t) = 1) (d : Derivation ℤ T.F T.F) (dt : ∀ b, T.φ (d (t b)) ∈ w) {y : T.F} {a b : T.R}
    (ha : a ∈ T.v062926 A) (hb : b ∈ T.v062926 A) (w277002 : b ≠ 0) {j : ℕ} (a1 : T.v593690 j a) (w747348 : T.v593690 j b) (e : T.φ y = T.ι a / T.ι b)
    (w885804 : T.φ y ∈ w) : T.φ (d y) ∈ w := by
  obtain ⟨c, k, c1⟩ := h.w291283 u
  obtain ⟨l, w368920⟩ := w368920
  have z0 : T.ι (m.z (I 0)) ≠ 0 := fun z => by simp [z] at w617143
  obtain ⟨ε, f670928⟩ := v874003 (m.w617143 (I 0)) fun z => z0 (by simp [z])
  have eA := w312394 (K := ⊤) f670928 (fun c => (u.w220534 c).2) fun j => w617143 ▸ (w.valuation_le_one_iff _).2 (u ⟨_, m.w643224 V j⟩).1
  have ev : ∀ j f, T.v593690 j f → w.valuation (T.φ (ε f)) = w.valuation (T.ι f) := fun j f q => by
    rw [f670928.2 j f q, map_div₀, map_pow, w617143, one_pow, div_one]
  have key : ∀ {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (j : S' →+* T.R) (r : S'), (∀ b, T.φ (ε (j b)) ∈ w) →
      ((algebraMap S' (Localization.Away r)).comp f).Etale → w.valuation (T.φ (ε (j r))) = 1 → (∀ a, T.φ (d (ε (j (f a)))) ∈ w) →
      ∀ b, T.φ (d (ε (j b))) ∈ w := fun f j => w442158 T.φ w d f (ε.comp j)
  have w500368 := key _ (m.A V ⊤).subtype _ (fun b => eA _ b.2) (h.w368920 ⊤ le_top c k I ⟨_, mul_mem (m.w583846 V c) (mul_mem (m.w643224 V _)
    (m.w236120 (h.gen.1 I)))⟩ (m.w133489 V) (fun b => ⟨_, m.w643224 V (I b)⟩) rfl fun _ => rfl) (by
      simp only [Subring.subtype_apply, map_mul, ev _ _ (m.w037928 c), ev _ _ (m.w617143 _), w442186 f670928, m.jac I t ht, map_div₀, map_pow, c1, w617143, v1]
      simp) fun P => by
    induction P using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨_, a, -, rfl⟩ := a
      rw [MvPolynomial.eval₂Hom_C]
      exact (congrArg T.φ (w213181 (ε.comp (algebraMap w340002 T.R)) d a)).symm.subst (motive := (· ∈ w)) (by simp)
    | add a b i j => simpa only [map_add] using add_mem i j
    | mul_X a i j =>
      simp only [map_mul, d.leibniz, map_add, smul_eq_mul, MvPolynomial.eval₂Hom_X']
      refine add_mem (mul_mem (eA _ (Subtype.property _)) ?_) (mul_mem (eA _ (m.w643224 V _)) j)
      refine i.cases ?_ fun b => ?_
      · rw [Subring.subtype_apply, T.φ.injective ((f670928.2 1 _ (m.w617143 _)).trans (by simp [z0] : _ = T.φ 1))]; simp
      · rw [Subring.subtype_apply, T.φ.injective ((f670928.2 1 _ (m.w617143 _)).trans (by rw [pow_one, ht]))]; exact dt b
  have w044747 := key _ (m.B V A).subtype _ (fun b => m.w082776 (T.φ.comp ε) w eA (m.w708764.1 b.2).2)
    (w183867 (w368920 c k ⟨_, m.w583846 V c⟩ rfl).1) ((ev _ _ (m.w037928 c)).trans c1) fun a => by
      rw [w250947]; exact (show T.φ (d (ε a.1)) ∈ w from w500368 a)
  obtain ⟨s, s1, r, r1, v, q⟩ := h.v807956 le u ha hb w277002 (e ▸ w885804)
  obtain ⟨i, hi⟩ : ∃ i, w.valuation (T.ι ((T.w868153 s).coeff i)) = 1 := by
    by_contra! n
    rw [← w858263 s, Polynomial.eval_eq_sum_range, map_sum] at v
    exact (Valuation.map_sum_lt _ one_ne_zero fun i _ => by
      simpa using lt_of_le_of_ne ((w.valuation_le_one_iff _).2 (u.int (m.w708764.1 (w064678 s1 i)).2)) (n i)).ne v
  have q' := congrArg (fun y => T.ι ((T.w868153 y).coeff (i + j))) q
  simp only [map_mul, w929262 a1, w929262 w747348, Polynomial.coeff_mul_monomial] at q'
  have w475049 : T.φ (d (ε ((T.w868153 s).coeff i))) ∈ w := w044747 ⟨_, w064678 s1 i⟩
  have w456038 := w044747 ⟨_, w064678 r1 i⟩
  rw [Subring.subtype_apply, f670928.mul (t := y) (b := (T.w868153 s).coeff i) (by
    rw [e, div_mul_eq_mul_div, eq_div_iff ((map_ne_zero_iff _ w644635).2 w277002), ← q', mul_comm]), d.leibniz, map_add, smul_eq_mul,
    smul_eq_mul, map_mul, map_mul, add_mem_cancel_left (mul_mem w885804 w475049), ← w.valuation_le_one_iff, map_mul,
    ev _ _ (w279595 s i), hi, one_mul] at w456038
  exact (w.valuation_le_one_iff _).1 w456038
theorem w578897 (can : T.w878729) (h' : m'.w767388 V K' π' s' p) (le : A ≤ m.Γ) (w368920 : m.w862183 V A) (w391106 : ∀ a ∈ A, g * a * g⁻¹ ∈ m'.Γ)
    (ce : ∀ w, m.v878938 V w → ∃ c ∈ m'.χ, ∀ i ∈ c.support, ∀ j,
      w.valuation (T.ι (T.ρ g⁻¹ (m'.z j))) ≤ w.valuation (T.ι (T.ρ g⁻¹ (m'.z i)))) (j : m'.κ) :
    IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j)) := h.w733006 fun w u => by
  classical
  have w174216 := fun i => (u ⟨_, m.w643224 V i⟩).1
  obtain ⟨c, k, c1⟩ := h.w291283 u
  rw [w223684 T.ι w w174216] at c1
  obtain ⟨I, t, ht, -, w382937, v⟩ := h.w667821 (fun c => (u.w220534 c).2) k fun i r j => c1 i r ▸ (w.valuation_le_one_iff _).2 (w174216 j)
  have w617143 := le_antisymm ((w.valuation_le_one_iff _).2 (w174216 (I 0))) (let ⟨i, r⟩ := v928440 k; c1 i r ▸ w382937 i)
  let E := (T.ext (T.ρ g⁻¹).toRingEquiv).toRingHom
  have w038366 : ∀ f, E (T.ι f) = T.ι (T.ρ g⁻¹ f) := w584038 _
  obtain ⟨c', k', w404413⟩ := ce w u
  obtain ⟨I', t', ht', n', w404413, v'⟩ := h'.w667821 (w := w.comap E) (fun c r => show E _ ∈ w by
    rw [w038366, AlgEquiv.commutes]; exact (u.w220534 c).2 r) k' fun i r j => by rw [w810138.w557246.w042375, w038366, w038366]; exact w404413 i r j
  simp only [w810138.w557246.w042375, w810138.w557246.v930350, w038366] at w404413 v'
  choose y hy using fun b : Fin T.n => v455516 (w230087 (g := g⁻¹) (m'.w617143 (I' b.succ))) (w230087 (g := g⁻¹) (m'.w617143 (I' 0)))
  have e1 : T.w907786 y = E (T.w907786 t') := (can g⁻¹).2.2 t' y fun b => (hy b).trans (by rw [← w038366, ← w038366, ← map_div₀, ← ht']; rfl)
  have fx : ∀ i, T.ρ g⁻¹ (m'.z i) ∈ T.v062926 A := fun i a r => by
    rw [← w735624, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, w735624, m'.w053239 i _ (w391106 a r)]
  have d0 : IsUnit (of fun a b => T.d a (t b)).det := Ne.isUnit fun z => by simp [w907786, z, T.kpos.ne', w617143] at v
  have ap : ∀ a b (y : Fin T.n → T.F), (∑ c, (of fun a b => T.d a (t b))⁻¹ a c • T.d c) (y b) =
      ((of fun a b => T.d a (t b))⁻¹ * of fun a b => T.d a (y b)) a b := fun a b y =>
    (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := T.F) (M := T.F)) _ _) _).trans (Finset.sum_apply _ _ _)
  have w080424 : T.φ ((of fun a b => T.d a (t b))⁻¹ * of fun a b => T.d a (y b)).det ∈ w := by
    rw [det_apply', map_sum]
    refine sum_mem fun σ _ => ?_
    rw [map_mul, map_prod, map_intCast]
    refine mul_mem (intCast_mem _ _) (prod_mem fun b _ => ?_)
    rw [← ap]
    refine h.w107538 le w368920 u ht w617143 (v.trans w617143) _ (fun b => ?_) (fx _) (fx _) ((map_ne_zero_iff _ (T.ρ g⁻¹).injective).2 n')
      (w230087 (m'.w617143 _)) (w230087 (m'.w617143 _)) (hy b) ?_
    · rw [ap, nonsing_inv_mul _ d0, one_apply]; split_ifs <;> simp
    · rw [hy, ← w.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (w404413 _) zero_le
  refine (w.valuation_le_one_iff _).1 ((w404413 j).trans ?_)
  rw [← v', ← e1, w907786, ← mul_nonsing_inv_cancel_left _ (of fun a b => T.d a (y b)) d0, det_mul, mul_pow, ← mul_assoc, map_mul T.φ,
    ← mul_assoc, ← w907786, map_mul, v, w617143, one_mul, map_pow, w.valuation_le_one_iff]
  exact pow_mem w080424 _
theorem w481399 (hp : p.Prime) (k : ∀ x, m.v542217 w340002 x → m.w300491 V x → ∃ t : ℂˣ, m'.w300491 V (t • g • x)) {L : Type} [Field L] (ψ : T.R →+* L)
    (W : ValuationSubring L) (hc : ∀ c : w340002, ψ (algebraMap w340002 T.R c) ∈ W ↔ (c : ℂ) ∈ V) (hz : ∀ i, ψ (m.z i) ∈ W)
    (u : ∃ c ∈ m.χ, W.valuation (ψ (m.v454453 c)) = 1) : ∃ c ∈ m'.χ, ∀ i ∈ c.support, ∀ j,
      W.valuation (ψ (T.ρ g⁻¹ (m'.z j))) ≤ W.valuation (ψ (T.ρ g⁻¹ (m'.z i))) := by
  letI := (ψ.comp (algebraMap w340002 T.R)).toAlgebra
  replace hc : ∀ c : w340002, algebraMap w340002 L c ∈ W ↔ (c : ℂ) ∈ V := hc
  have hl : ∀ c : w340002, W.valuation (algebraMap w340002 L c) < 1 ↔ V.valuation (c : ℂ) < 1 := fun c => by
    rw [v599491, v599491, ← map_inv₀, hc, map_eq_zero]; simp
  obtain ⟨v, w573381⟩ : ∃ v : m'.κ → T.R, ∀ j, T.ρ g⁻¹ (m'.z j) = v j := ⟨_, fun _ => rfl⟩
  simp only [w573381]
  obtain ⟨i₀, -, w382937⟩ := Finset.exists_max_image Finset.univ (fun j => W.valuation (ψ (v j)))
    ⟨(m'.w096560 h.w344779.choose).choose, Finset.mem_univ _⟩
  choose N hN using fun j => h.den hp (v j)
  let r : m.κ ⊕ m'.κ → T.R := Sum.elim m.z fun j => p ^ N j * v j
  have w885804 : ∀ j, ψ (v j) / ψ (v i₀) ∈ W := fun j => by
    rw [← W.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (w382937 j (Finset.mem_univ j)) zero_le
  obtain ⟨y, w223984, y2⟩ := w680777 (K := w340002) W hp.ne_zero (by simpa using (hl p).2 (by simpa using h.w420516.1))
    (Sum.elim (fun a => ψ (r a)) fun j => ψ (v j) / ψ (v i₀)) (Sum.forall.2 ⟨Sum.forall.2 ⟨hz, fun j =>
      m.w082776 ψ W (m.w349825 (S := W.toSubring.comap ψ) (fun c => (hc c).2) hz) (hN j)⟩, w885804⟩)
  simp only [hc, hl] at y2
  obtain ⟨c, w484959, u⟩ := u
  have u' : ∀ i ∈ c.support, V.valuation (y (.inl (.inl i)) : ℂ) = 1 := fun i q =>
    (w626910 V (y2 _).1).2 (mt (y2 _).2.1 ((w223684 ψ W hz c).1 u i q).not_lt)
  obtain ⟨A, l, fx⟩ := m.w668241 r
  obtain ⟨x, e⟩ := m.w809121 (MvPolynomial.aeval r) ((Algebra.ofId w340002 ℂ).comp (MvPolynomial.aeval (y ∘ .inl))) l.op (fun P =>
    (Algebra.adjoin_le (S := w409063 A) (Set.range_subset_iff.2 fx)) ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨P, rfl⟩)) (fun P z => by
      have := MvPolynomial.comp_aeval_apply (f := r) (⟨ψ, fun _ => rfl⟩ : T.R →ₐ[w340002] L) P
      rw [z, map_zero] at this
      rw [AlgHom.comp_apply, ← MvPolynomial.aeval_rename, w223984 _ (by rw [MvPolynomial.aeval_rename]; exact this.symm), map_zero]) (fun i => .X (.inl i))
    (fun i => MvPolynomial.aeval_X _ _) ⟨c, w484959, fun i q z => by have := u' i q; simp_all⟩
  replace e : ∀ a, T.ev x (r a) = y (.inl a) := fun a => by simpa using (e (.X a)).symm
  have w337609 : ∀ i, T.ev x (m.z i) = y (.inl (.inl i)) := fun i => e (.inl i)
  obtain ⟨c', k', b⟩ := w361497.1 (k x (fun i => w337609 i ▸ Subtype.property _) (w074953.2 ⟨fun i => w337609 i ▸ (y2 _).1, c, w484959, fun i q => w337609 i ▸ u' i q⟩))
  refine ⟨c', k', fun i q j => (w382937 j (Finset.mem_univ j)).trans ?_⟩
  by_cases z0 : ψ (v i₀) = 0
  · simp [z0]
  have rel := congrArg Subtype.val (w223984 (p ^ N i₀ * .X (.inl (.inr i)) - p ^ N i * .X (.inr i) * .X (.inl (.inr i₀))) (by
    simp only [map_sub, map_mul, map_pow, map_natCast, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, r, sub_eq_zero]
    field_simp))
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have w638117 : T.ev (g • x) (m'.z i) = y (.inr i) * T.ev (g • x) (m'.z i₀) := by
    have e1 := e (.inr i)
    have e2 := e (.inr i₀)
    simp only [r, Sum.elim_inr, map_mul, map_pow, map_natCast, ← w573381, w001073, inv_inv] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (N i) p0) (pow_ne_zero (N i₀) p0)) ?_
    simp at rel
    linear_combination rel + p ^ N i₀ * e1 - p ^ N i * y (.inr i) * e2
  obtain ⟨j₀, n⟩ := m'.w096560 (g • x)
  have n' : T.ev (g • x) (m'.z i₀) ≠ 0 := fun z => n (by simpa [w638117, z] using b i q j₀)
  have := b i q i₀
  rw [w638117, map_mul, le_mul_iff_one_le_left (by simpa [zero_lt_iff] using n'), ← not_lt, (y2 _).2, not_lt, Sum.elim_inr, map_div₀,
    one_le_div₀ (by simpa [zero_lt_iff] using z0)] at this
  exact this
end w767388

end w558391
end w581521.w397618.w534253
