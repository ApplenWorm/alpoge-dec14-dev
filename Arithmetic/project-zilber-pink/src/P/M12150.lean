import P.M15888
import P.M81209

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.v169275.P
open MvPowerSeries w581521.w397618 IsLocalRing Matrix
open w581521.w397618.w534253 hiding X ext

section
variable {Ω : Type} [Field Ω] {K L : Subfield Ω} {w : ValuationSubring Ω} {N N' : ℕ} (e : Ω ≃+* Ω)
theorem w946431 (h : w943908 K L N) (l : N ≤ N') : w943908 K L N' := ⟨h.1, h.2.elim fun b hb => ⟨fun i => if h : i.1 < N then b ⟨i, h⟩ else 0,
  fun y a => Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castLE l, by simp⟩) (hb y a)⟩⟩
theorem w504205 (h : w943908 K L N) : w943908 (K.map e.toRingHom) (L.map e.toRingHom) N := by
  obtain ⟨l, b, hb⟩ := h
  refine ⟨Set.image_mono l, e ∘ b, ?_⟩
  rintro _ ⟨y, a, rfl⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hb y a)
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => ⟨e (c i), c i, (c i).2, rfl⟩,
    (Finset.sum_congr rfl fun i _ => (map_mul e _ _).symm).trans (map_sum e _ _).symm⟩
theorem w412706 (a b : Ω) : (w.comap e.toRingHom).valuation a ≤ (w.comap e.toRingHom).valuation b ↔ w.valuation (e a) ≤ w.valuation (e b) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  exact ⟨fun ⟨c, h⟩ => ⟨⟨e c, c.2⟩, by rw [← h, map_mul]⟩, fun ⟨c, h⟩ => ⟨⟨e.symm c, by simp⟩, e.injective (by simpa using h)⟩⟩
theorem w045893 {p : ℕ} {π : Ω} {ι : Type} {t : ι → Ω} (h : w022940 K L (w.comap e.toRingHom) p π t) :
    w022940 (K.map e.toRingHom) (L.map e.toRingHom) w p (e π) (e ∘ t) := by
  obtain ⟨a, b, i, c⟩ := h
  refine ⟨?_, ?_, i, ?_⟩ <;> rintro _ ⟨y, k, rfl⟩
  · exact fun l => (w412706 e _ _).1 (a y k ((v974137.T.w308652 w _ y).2 l))
  · exact fun l => (b y k l).elim fun x q => ⟨_, ⟨x, q.1, rfl⟩, by simpa using (v974137.T.w308652 w _ _).1 q.2⟩
  · exact not_lt.1 fun l => (c y k).not_gt ((v974137.T.w308652 w _ _).2 (by simpa using l))
theorem w505741 {π : Ω} (h : w322545 K (w.comap e.toRingHom) π) : w322545 (K.map e.toRingHom) w (e π) :=
  ⟨⟨π, h.1, rfl⟩, by simpa using h.2.1, (v974137.T.w308652 w _ π).1 h.2.2.1, by
    rintro _ ⟨y, k, rfl⟩ l
    exact (w412706 e _ _).1 (h.2.2.2.1 y k ((v974137.T.w308652 w _ y).2 l)), fun y => (h.2.2.2.2 (e.symm y)).imp fun j a => by simpa using a⟩
theorem w078504 {a b : Ω} (x : a ∈ w) (y : b ∈ w) (h : w.valuation (a * b) = 1) : w.valuation a = 1 ∧ w.valuation b = 1 :=
  ⟨by_contra fun n => (small (w891295 x n) y).ne h, by_contra fun n => (small (w891295 y n) x).ne (mul_comm a b ▸ h)⟩
theorem v058612 {a b : Ω} (x : w.valuation a = 1) (h : a * b ∈ w) : b ∈ w :=
  inv_mul_cancel_left₀ (w626910.1 x).1 b ▸ mul_mem (w626910.1 x).2.2 h
def w840833 {σ : Type} (Θ : Ω →+* MvPowerSeries σ Ω) (c0 : ∀ y, constantCoeff (Θ y) = y) (i : σ) : Derivation ℤ Ω Ω :=
  .mk' (AddMonoidHom.mk' (fun y => constantCoeff (pderiv i (Θ y))) fun x y => by simp only [map_add]).toIntLinearMap fun x y => by
    simp [c0]
theorem w511814 {σ : Type} {Θ : Ω →+* MvPowerSeries σ Ω} (c0) (i : σ) (y : Ω) : w840833 Θ c0 i y = coeff (.single i 1) (Θ y) :=
  (coeff_pderiv _ 0).trans (by simp)
end

variable {T : w534253} {m m' : T.w558391} {V : ValuationSubring ℂ} {p : ℕ} {w : ValuationSubring T.Ω} {s : ℂˣ} {g : T.G}
  {Φ : T.R ≃ₐ[w340002] T.R} {P Q : IntermediateField ℚ ℂ → w340002 → Prop} {f : T.R}
theorem w360901 (h : w435135 V P) (k : ∀ K π, P K π → Q K π) : w435135 V Q := h.imp fun _ a => ⟨a.1, fun K b c π d e f g => k K π (a.2 K b c π d e f g)⟩
theorem w150951 (h : w435135 V P) (k : w435135 V Q) : w435135 V fun K π => P K π ∧ Q K π := by
  obtain ⟨⟨A, a, b⟩, B, c, d⟩ := h, k
  exact ⟨A ⊔ B, inferInstance, fun K l x π e f g h => ⟨b K (le_sup_left.trans l) x π e f g h, d K (le_sup_right.trans l) x π e f g h⟩⟩
theorem w991681 (G : w161820 m V p) : V.valuation p < 1 := G.2.elim fun _ ⟨_, _, h⟩ => h.2.w420516.1
abbrev ex (Φ : T.R ≃ₐ[w340002] T.R) := T.ext Φ.toRingEquiv
theorem w923091 (f : T.R) : ex Φ (T.ι f) = T.ι (Φ f) := w584038 _ f
theorem w738233 (a : w340002) : ex Φ (v990159 T a) = v990159 T a := (w923091 _).trans (congrArg _ (Φ.commutes a))
theorem w613064 : T.ι f ∈ w601501 Φ w ↔ T.ι (Φ f) ∈ w := w923091 (Φ := Φ) f ▸ Iff.rfl
theorem w512988 : (w601501 Φ w).valuation (T.ι f) < 1 ↔ w.valuation (T.ι (Φ f)) < 1 := w923091 (Φ := Φ) f ▸ v974137.T.w308652 w _ _
theorem w379065 : w601501 Φ.symm (w601501 Φ w) = w := ValuationSubring.ext _ _ fun y => iff_of_eq (congrArg (· ∈ w) (RingHom.congr_fun
  (IsLocalization.ringHom_ext (nonZeroDivisors T.R) (j := (ex Φ).toRingHom.comp (ex Φ.symm).toRingHom) (k := .id _)
    (RingHom.ext fun f => (congrArg (ex Φ) (w923091 f)).trans ((w923091 _).trans (congrArg T.ι (Φ.apply_symm_apply f))))) y))
theorem w880139 (K) (u : Set T.R) : (w925012 T K u).map (ex Φ).toRingHom = w925012 T K (Φ '' u) := by
  rw [w925012, w925012, RingHom.map_field_closure, Set.image_image, Set.image_union, Set.image_union, Set.image_image]
  refine congrArg _ (congrArg₂ _ (Set.image_congr ?_) (Set.image_congr fun f _ => w923091 f))
  rintro _ ⟨a, -, rfl⟩
  exact w738233 a
theorem w389526 {K} {u : Set T.R} (h : f ∈ u) : T.ι f ∈ w925012 T K u := Subfield.subset_closure ⟨f, .inr h, rfl⟩
theorem w815030 (h : w497977 s g Φ) : w497977 s⁻¹ g⁻¹ Φ.symm := fun x f => by
  rw [← Φ.apply_symm_apply f, h, Φ.symm_apply_apply, T.w067924, smul_inv_smul, smul_inv_smul]
theorem w621458 : w497977 1 (1 : T.G) .refl := fun x f => by simp
theorem w995280 (h : w497977 s g Φ) {γ : T.G} (k : g * γ * g⁻¹ ∈ m'.Γ) (a : f ∈ T.v062926 m'.Γ) : T.ρ γ (Φ f) = Φ f := w652441 fun x => by
  rw [w001073, h, h, ← T.w231077 (g * γ * g⁻¹), a _ k, T.w067924, ← mul_smul, ← mul_smul, inv_mul_cancel_right, mul_inv_cancel_right]
theorem w737418 (g : T.G) : m'.Γ.comap (MulAut.conj g).toMonoidHom ∈ T.Op :=
  (T.up _ ((T.up _ m'.op.1).2.2 g⁻¹)).1 _ (by rintro _ ⟨a, b, rfl⟩; simpa [mul_assoc] using b)
theorem w707656 {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ V) {a : m.A V ⊤} (k : a ∈ m.v657442 V ⊤) : V.valuation (T.ev x a.1) < 1 := by
  obtain ⟨q, -, e⟩ := v974137.T.v903378 ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) V fun a => m.w321603 h a a.2
  have : m.v657442 V ⊤ ≤ q := Ideal.span_le.2 fun b ⟨c, l, k⟩ => (e b).2 (show V.valuation (T.ev x b.1) < 1 by
    rw [k, AlgHom.commutes]; exact l)
  exact (e a).1 (this k)
theorem w165163 (s : ℂˣ) (x : T.X) (i : m.κ) : T.ev (s • x) (m.z i) = s * T.ev x (m.z i) := (m.w617143 i s x).trans (by rw [pow_one])
theorem w663301 {x : T.X} (h : m.w300491 V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := by
  classical
  obtain ⟨c, hc, u⟩ := h.2
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by
    rintro rfl; exact m.w872670.1.ne ((map_zero _).symm.trans (m.w872670.2 _ hc)))
  rw [w558391.v454453, Finsupp.prod, map_prod, ← Finset.mul_prod_erase _ _ hi, map_pow] at u
  have := (w078504 (pow_mem (h.1 i) _) (prod_mem fun j _ => by rw [map_pow]; exact pow_mem (h.1 j) _) u).1
  exact ⟨i, (pow_eq_one_iff_of_nonneg zero_le (Finsupp.mem_support_iff.1 hi)).1 ((map_pow _ _ _).symm.trans this)⟩
theorem w196996 (G : w161820 m V p) (u : m.v878938 V w) : ∃ c ∈ m.χ, ∃ I, w.valuation (T.ι (v674267 m c I)) = 1 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨x, h, c, hc, k⟩ := g.w344779
  exact ⟨c, hc, (w667821 G (T.ι.comp (m.A V ⊤).subtype) fun a => (u a).1).1 c hc (u.v791575 (a := ⟨_, m.w583846 V c⟩) fun n => (w707656 h n).ne k)⟩
theorem w206821 (u : m.v878938 V w) {a : w340002} (h : V.valuation a.1 = 1) : w.valuation (v990159 T a) = 1 :=
  (w389279 ((u.w220534 a).2 (w626910.1 h).2.1)).eq_of_not_lt (mt (u.w246155 a).1 h.not_lt)

theorem w608327 : v990159 T 0 = 0 := by simp only [v990159, map_zero]
theorem w287393 : v990159 T 1 = 1 := by simp only [v990159, map_one]
theorem v752736 (G : w161820 m V p) (u : m.v878938 V w) : w.valuation p < 1 := by simpa using (u.w246155 p).2 (by simpa using w991681 G)
theorem w866842 (ge : w802107) (G : w161820 m V p) (ψ : m.A V ⊤ →+* T.Ω) (hψ : ∀ a, ψ a ∈ w) (I : w529675 m)
    (c : ∀ a (b : w340002), V.valuation b.1 < 1 → a.1 = algebraMap w340002 T.R b → w.valuation (ψ a) < 1)
    (h : ∀ P : MvPolynomial _ ℤ, w.valuation (MvPolynomial.aeval (fun b => ψ (w470140 m V (I b))) P) < 1 → ∀ μ, (p : ℤ) ∣ P.coeff μ)
    (a : m.A V ⊤) : w.valuation (ψ a) < 1 ↔ a ∈ m.v657442 V ⊤ := by
  let χ := (residue w).comp (ψ.codRestrict w hψ)
  have r : ∀ a, χ a = 0 ↔ w.valuation (ψ a) < 1 := fun a => w768150 _
  have sp : m.v657442 V ⊤ ≤ RingHom.ker χ := Ideal.span_le.2 fun b ⟨a, l, k⟩ => (r b).2 (c b a l k)
  exact (r a).symm.trans ⟨ge T m V p G _ χ (w470140 m V ∘ I) I (fun _ => rfl) sp (fun P k => h P (lt_of_eq_of_lt
    (congrArg w.valuation (MvPolynomial.comp_aeval_apply (w470140 m V ∘ I) ψ.toIntAlgHom P).symm) ((r _).1 k))) a, fun k => sp k⟩

theorem v537254 (ge : w802107) (ja : w412175) (le : w681056) (can : T.w878729) (G : w161820 m V p) (G' : w161820 m' V p) (cp : m.w388782 V) (l : w899098 m' m g ≤ p + 1)
    (b : w497977 s g Φ) {a : w340002} (ha : a.1 = s.1) (u : m'.v878938 V w) (h1 : ∀ i, T.ι (Φ (m.z i)) ∈ w)
    (h2 : ∃ i, w.valuation (T.ι (Φ (m.z i))) = 1) : ∃ d, w.valuation (v990159 T a * d ^ T.k) = 1 ∧ w435135 V fun K π =>
      w.valuation (p * d) ≤ 1 ∧ (w.valuation (p * d) = 1 → m.v878938 V (w601501 Φ w) ∧ w022940 (w925012 T K (.range m'.z))
        (w925012 T K (.range m'.z ∪ w476996 m Φ)) w p (v990159 T π) fun i => T.ι (Φ (m.z i))) := by
  obtain ⟨c', hc', I', u'⟩ := w196996 G' u
  obtain ⟨Θ, θ⟩ := w456816 T m' V p G' c' hc' I' fun e => by simp [e] at u'
  let ψ := (T.ι.comp (Φ : T.R →+* T.R)).comp (m.A V ⊤).subtype
  have hψ : ∀ a, ψ a ∈ w := fun a => m.w349825 (S := w.toSubring.comap (T.ι.comp (Φ : T.R →+* T.R)))
    (fun c k => show T.ι (Φ _) ∈ w by rw [Φ.commutes]; exact (u.w220534 c).2 k) h1 a.2
  obtain ⟨i, h2⟩ := h2
  obtain ⟨c, hc, k⟩ := (w667821 G ψ hψ).2 i cp h2
  obtain ⟨I, k⟩ := (w667821 G ψ hψ).1 c hc k
  have j : ∀ {m : T.w558391} (G : w161820 m V p) {ψ : m.A V ⊤ →+* T.Ω} {c I}, (∀ a, ψ a ∈ w) → w.valuation (ψ ⟨_, w705612 G c I⟩) = 1 →
      w.valuation (ψ ⟨_, v904923 G I⟩) = 1 := fun {m} G ψ c I h e => (w078504 (h (⟨_, m.w583846 V c⟩ * w470140 m V (I 0))) (h _) (by
    rw [← map_mul, mul_assoc]; exact e)).2
  have e := congrArg w.valuation (ja T m' m 1 1 .refl s g Φ 1 a can w621458 b rfl ha I' I (w840833 Θ θ.c0) (Matrix.ext fun i j => by
    simp [w511814, θ.co, coeff_C, coeff_X, one_apply, Finsupp.single_left_inj]))
  rw [w287393, one_mul, mul_right_comm, map_mul, show w.valuation (T.ι (Φ (m.J I))) = 1 from j G hψ k,
    show w.valuation (T.ι ((AlgEquiv.refl : T.R ≃ₐ[w340002] T.R) (m'.J I'))) = 1 from
      j G' (ψ := T.ι.comp (m'.A V ⊤).subtype) (fun a => (u a).1) u', mul_one] at e
  have w015032 : ∀ i (a : m'.A V ⊤), w840833 Θ θ.c0 i (T.ι a.1) ∈ w := fun i a => by
    obtain ⟨N, g, e, q⟩ := θ.reg a (.single i 1)
    exact v058612 (a := T.ι (v674267 m' c' I' ^ N)) (by rw [map_pow, map_pow, u', one_pow]) (by rw [w511814, e]; exact (u ⟨g, q a.2⟩).1)
  refine ⟨_, e.symm, w360901 (le.2 T m' V p G' _ (w737418 (m' := m) g) (w476996 m Φ) (by rintro _ ⟨i, rfl⟩ γ q; exact w995280 b q (m.w053239 i))
    (Set.finite_range _)) fun K π ⟨d, q⟩ => ?_⟩
  obtain ⟨H, H'⟩ := w301269 T.Ω _ _ w _ p G.1 (w946431 d l) (q w u).1 (v752736 G' u) _ (w840833 Θ θ.c0) (fun b => T.ι (Φ (m.z (I b))))
    fun i => ⟨by simp [w511814, θ.cs, coeff_C], w389526 (.inr ⟨I i, rfl⟩), h1 _, fun y w223984 y2 => by
      obtain ⟨a, b, w747348, w583709⟩ := (q w u).2 y w223984 y2
      have := w015032 i a
      rw [← w583709, Derivation.leibniz] at this
      exact v058612 (u.v791575 w747348) (by simpa using sub_mem this (mul_mem y2 (w015032 i b)))⟩
  refine ⟨H, fun e => ?_⟩
  obtain ⟨⟨r1, r2, b, w080042⟩, w773159⟩ := H' e
  exact ⟨fun a => ⟨w613064.2 (hψ a), w512988.trans (w866842 ge G ψ hψ I (fun b c l k => show w.valuation (T.ι (Φ b.1)) < 1 by
    rw [k, Φ.commutes]; exact (u.w246155 c).2 l) w773159 a)⟩, r1, r2, I b, w080042⟩

theorem v955376 (w779923 : w681509) (w733006 : w211167) (ge : w802107) (ja : w412175) (le : w681056) : w569763 := by
  intro T m m' V p s g Φ ⟨⟨can, G, G', cp⟩, ⟨b, s1, s2⟩, l⟩
  have b' := w815030 b
  have w720762 : ∀ {P}, w435135 V P → ∃ K π, P K π := fun h =>
    (le.1 T V p _ G.1 (w991681 G) h 0 Fin.elim0 Fin.elim0 fun i => i.elim0).imp fun _ a => a.imp fun _ => And.left
  have w743629 : ∀ {w}, m'.v878938 V w → ∀ (c : w340002) d, w.valuation (v990159 T (c * ⟨_, s1⟩)⁻¹ * d ^ T.k) = 1 →
      w.valuation (v990159 T c) = w.valuation (p * d) ^ T.k := fun {w} u c d e => by
    have := w206821 u (a := ⟨_, s1⟩ * p ^ T.k) (by simpa using s2)
    simp only [v990159, ← RingHom.comp_apply, map_inv₀, map_mul, map_pow, map_natCast] at e this ⊢
    have k : ∀ a b c d : w.ValueGroup, (a * b)⁻¹ * d = 1 → b * c = 1 → a = c * d := fun a b c d e f => by
      rw [← (inv_mul_eq_one₀ (a := a * b) fun z => by simp [z] at e).1 e, mul_left_comm, mul_comm c, f, mul_one]
    exact (k _ _ _ _ e this).trans (mul_pow _ _ _).symm
  have int : ∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i)) := fun i => ((w733006 T m' V p G').2.1 _).2.1 fun w u => by
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image .univ (fun i => w.valuation (T.ι (Φ.symm (m.z i)))) ⟨i, Finset.mem_univ _⟩
    obtain ⟨c, hc⟩ := (w733006 T m' V p G').2.2 w u (T.ι (Φ.symm (m.z j)))
    refine (w.valuation_le_one_iff _).1 ((hj i (Finset.mem_univ _)).trans (hc.trans_le ?_))
    obtain rfl | c0 := eq_or_ne c 0
    · simp [w608327]
    have c1 : c.1 ≠ 0 := by simpa using c0
    obtain ⟨Ξ, ξ⟩ := (w779923 T).2.2 (Units.mk0 c.1 c1 * s)⁻¹ g⁻¹ (by simpa using mul_mem (inv_mem s1) (inv_mem c.2))
    have c2 : v990159 T c ≠ 0 := (map_ne_zero (T.ι.comp (algebraMap w340002 T.R))).2 c0
    have e : ∀ i, T.ι (Ξ (m.z i)) = T.ι (Φ.symm (m.z i)) / v990159 T c := fun i => eq_div_of_mul_eq c2 ((map_mul _ _ _).symm.trans
      (congrArg _ (w652441 fun x => by
        rw [map_mul, ξ, b', mul_inv, mul_smul, w165163, AlgHom.commutes, mul_right_comm]
        exact (congrArg (· * _) (inv_mul_cancel₀ c1)).trans (one_mul _))))
    obtain ⟨d, d1, d2⟩ := v537254 ge ja le can G G' cp l ξ (a := (c * ⟨_, s1⟩)⁻¹) (by simp) u
      (fun i => e i ▸ w269440 ((hj i (Finset.mem_univ _)).trans_eq hc)) ⟨j, by rw [e, map_div₀, hc, div_self (by simpa using c2)]⟩
    obtain ⟨_, _, d2, -⟩ := w720762 d2
    exact (w743629 u c d d1).trans_le (pow_le_one' d2 _)
  refine ⟨int, fun w u ⟨i, hi⟩ => ?_, fun x h => by_contra fun H => ?_⟩
  · obtain ⟨d, d1, d2⟩ := v537254 ge ja le can G G' cp l b' (a := (1 * ⟨_, s1⟩)⁻¹) (by simp) u (fun i => u.int (int i))
      ⟨i, (w389279 (u.int (int i))).eq_of_not_lt (by rw [w512988, Φ.apply_symm_apply, hi]; simp)⟩
    have d3 := (pow_eq_one_iff_of_nonneg zero_le T.kpos.ne').1 ((w743629 u 1 d d1).symm.trans (by rw [w287393, map_one]))
    refine ⟨(w720762 d2).elim fun _ ⟨_, a⟩ => w379065 (Φ := Φ) (w := w) ▸ (a.2 d3).1, w360901 d2 fun K π a => ?_⟩
    have := w045893 (ex Φ) (a.2 d3).2
    simp only [w880139, Φ.commutes, Set.image_union, ← Set.range_comp, Function.comp_def, w923091, Φ.apply_symm_apply] at this
    exact this
  obtain ⟨i, hi⟩ := w663301 h.1
  obtain ⟨N, hN⟩ := ((w733006 T m' V p G').2.1 _).2.2 (int i)
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  have := m'.w082776 (T.ev (s • g • x) : T.R →+* ℂ) V (m'.w321603 h.2.1) (((w733006 T m' V p G').2.1
    (algebraMap w340002 T.R (p : w340002)⁻¹ * Φ.symm (m.z i) ^ N)).2.1 fun w u => by
      rw [map_mul, ← RingHom.comp_apply, map_inv₀, map_natCast, map_pow, ← div_eq_inv_mul]
      refine w269440 ((map_pow _ _ N).trans_le (hN w u (w891295 (u.int (int i)) fun e => H ⟨w601501 Φ.symm w, ?_, i, ?_⟩)))
      · exact (w379065 (Φ := Φ.symm) (w := w)).symm ▸ u
      · exact (w389279 (w613064.2 (u.int (int i)))).eq_of_not_lt (mt w512988.1 e.not_lt))
  rw [← V.valuation_le_one_iff, RingHom.coe_coe, ← b, map_mul, map_pow, Φ.apply_symm_apply, Φ.commutes, map_mul, map_pow,
    AlgHom.commutes, map_mul, map_pow, hi, one_pow, mul_one, map_inv₀, map_natCast, map_inv₀,
    inv_le_one₀ (V.valuation.pos_iff.2 p0)] at this
  exact this.not_gt (w991681 G)

end w581521.v169275.P
