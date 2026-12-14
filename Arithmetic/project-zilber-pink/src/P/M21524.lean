import P.M85744
import P.M07024

set_option autoImplicit false
noncomputable section
namespace w581521.w030224
open w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.v169275.P w581521.w243304 MvPowerSeries IsLocalRing
open scoped Classical
variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {y : T.X} {p : ℕ} {I : w529675 m} {τ : w213904 T} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ}
  {φ : κ →+* κ} {Φ : w509195 T} {t t' : m.A V ⊤ →+* v071449 T (w433707 V)}

variable (m) in
def w364621 (w : w376745 V) : m.A V ⊤ := ⟨_, m.w320738 (c := w.1) w.2⟩
theorem w370625 {Ω : Type} [CommRing Ω] [Algebra (w433707 V) Ω] (β : m.A V ⊤ →+* Ω) (h : ∀ w, β (w364621 m w) = algebraMap _ Ω (residue _ w)) (c : Ω) :
    c ∈ Algebra.adjoin (w433707 V) (.range fun i => β (w470140 m V i)) ↔ ∃ a, β a = c := by
  refine ⟨fun q => Algebra.adjoin_le (S := ⟨β.range.toSubsemiring, fun r => (residue_surjective r).elim fun w e =>
    ⟨_, (h w).trans (congrArg _ e)⟩⟩) (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩) q, ?_⟩
  rintro ⟨a, rfl⟩
  obtain ⟨b, q, e⟩ := m.w349825 (S := ((Algebra.adjoin (w433707 V) (.range fun i => β (w470140 m V i))).toSubring.comap β).map (m.A V ⊤).subtype)
    (fun c o => ⟨w364621 m ⟨c, o⟩, show β _ ∈ Algebra.adjoin _ _ from (h _).symm ▸ Subalgebra.algebraMap_mem _ _, rfl⟩)
    (fun i => ⟨w470140 m V i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ q
variable (τ r φ Φ t t') in
structure w878712 : Prop where
  co : ∀ a μ, coeff μ (t a) = v040221 V (coeff μ (τ a.1)) ∧ coeff μ (t' a) = v040221 V (coeff μ (τ (Φ a.1)))
  w836701 : ∀ a : m.A V ⊤, τ a.1 ∈ w501058 V _ ∧ τ (Φ a.1) ∈ w501058 V _
  ker : ∀ a, r a = 0 ↔ t a = 0
  rel : ∀ a b c d, φ (r a) * r b = φ (r c) * r d ↔ t' a * t b = t' c * t d
  int : ∀ a, IsIntegral (m.A V ⊤) (Φ.symm a.1) → (φ.comp r).IsIntegralElem (r a)
theorem w566004 (w842588 : w256031) (w684822 : w885918) (G : w161820 m V p) (R : w583508 r) (c : w082618 m V y I τ) (q : m.v542217 w340002 y) (k : w478512 Φ r r φ τ) :
    ∃ t t', w878712 τ r φ Φ t t' := by
  have i := (w842588 T m V p G y).2 I τ c
  let o := ((τ : T.R →+* v071449 T ℂ).comp (m.A V ⊤).subtype).codRestrict (w501058 V _) fun a => w836701 w684822 G c q (i a).1
  let ψ : T.R →+* v071449 T ℂ := (τ : T.R →+* v071449 T ℂ).comp (Φ : T.R →+* T.R)
  let o' := (ψ.comp (m.A V ⊤).subtype).codRestrict (w501058 V _) fun a => w836701 w684822 G c q (k a).1
  have z : ∀ a, r a = 0 ↔ w398963 (o a) = 0 := fun a => (R.1 a).trans ((i a).2.symm.trans (w832098 (o a)).symm)
  have j := IsFractionRing.injective (v071449 T (w433707 V)) (FractionRing (v071449 T (w433707 V)))
  generalize algebraMap (v071449 T (w433707 V)) (FractionRing (v071449 T (w433707 V))) = ι at j
  obtain ⟨θ, e⟩ := v602423 r R.2 (ι.comp (w398963.comp o)) fun a => (z a).trans (map_eq_zero_iff ι j).symm
  have e' : ∀ a, θ (φ (r a)) = ι.comp (w398963.comp o') a := fun a => (w348245 R (φ (r a))).elim fun b ⟨d, n, u⟩ =>
    mul_right_cancel₀ ((map_ne_zero θ).2 n) (by
      have := (w832098 (o' a * o d - o b)).2 (show w943200 V (τ (Φ a.1) * τ d.1 - τ b.1) by
        simpa only [map_sub, map_mul] using (k a).2 b d u)
      rw [map_sub, map_mul, sub_eq_zero] at this
      rw [← map_mul, u, e, e]
      exact (congrArg ι this.symm).trans (map_mul ι _ _))
  refine ⟨w398963.comp o, w398963.comp o', fun a μ => ⟨w905139 _ μ, w905139 _ μ⟩, fun a => ⟨(o a).2, (o' a).2⟩, z, fun a b c d => by
    rw [← θ.injective.eq_iff, ← j.eq_iff, map_mul, map_mul, map_mul, map_mul, e, e, e', e']; rfl,
    fun a ⟨P, u, v⟩ => ⟨P, u, θ.injective ?_⟩⟩
  rw [Polynomial.hom_eval₂, e, show θ.comp (φ.comp r) = (ι.comp w398963).comp o' from RingHom.ext e', map_zero]
  refine (Polynomial.hom_eval₂ P o' (ι.comp w398963) (o a)).symm.trans ((congrArg _ (Subtype.ext ((Polynomial.hom_eval₂ P o' (w501058 V _).subtype
    (o a)).trans ?_))).trans (map_zero _))
  have := (Polynomial.hom_eval₂ P _ ψ _).symm.trans ((congrArg ψ v).trans (map_zero ψ))
  rwa [show ψ (Φ.symm a.1) = τ a.1 from congrArg τ (Φ.apply_symm_apply _)] at this
theorem w878712.v182749 (h : w878712 τ r φ Φ t t') {a : m.A V ⊤} {H} (e : τ a.1 = map (w542547 V) H) : t a = map (residue _) H :=
  MvPowerSeries.ext fun μ => (h.co a μ).1.trans ((congrArg (v040221 V <| coeff μ ·) e).trans (w142716 _))
theorem w878712.v015092 (h : w878712 τ r φ Φ t t') (w : w376745 V) : t (w364621 m w) = C (residue _ w) :=
  (h.v182749 (H := C w) ((τ.commutes w.1).trans (map_C (w542547 V) w).symm)).trans (map_C _ _)
theorem w878712.v157470 (h : w878712 τ r φ Φ t t') (c : w082618 m V y I τ) (q : m.v542217 w340002 y) (b) : ∃ a, t (w470140 m V (I b)) = C a + X b :=
  (w795843 q (c.1.1 (I b))).elim fun w e => ⟨_, (h.v182749 (H := C w + X b) ((c.2.2.2 b).trans (by rw [map_add, map_C, map_X, e]))).trans
    (by rw [map_add, map_C, map_X])⟩
theorem w878712.w107538 (h : w878712 τ r φ Φ t t') (G : w161820 m V p) (c : w082618 m V y I τ) (q : m.v542217 w340002 y) (δ : m.A V ⊤ →+ w433707 V)
    (l : ∀ f g, δ (f * g) = constantCoeff (t f) * δ g + constantCoeff (t g) * δ f) (z : ∀ w, δ (w364621 m w) = 0) (f : m.A V ⊤) :
    δ f = ∑ b, δ (w470140 m V (I b)) * coeff (.single b 1) (t f) := by
  obtain ⟨d, e, u⟩ := c.2.1
  let _ := Module.compHom (w433707 V) (constantCoeff.comp t)
  obtain ⟨N, s⟩ := (v514491 T m V p G d e I (w433707 V)).2 (.mk' (fun f => δ f - ∑ b, δ (w470140 m V (I b)) * coeff (.single b 1) (t f)) fun f g => by
      simp only [map_add, mul_add, Finset.sum_add_distrib]; ring) (fun f g => by
      change _ = constantCoeff (t f) * _ + constantCoeff (t g) * _
      simp only [AddMonoidHom.mk'_apply, l, map_mul, v452230, mul_add, Finset.sum_add_distrib, mul_left_comm _ (constantCoeff _), ← Finset.mul_sum]
      ring) (by
      rintro ⟨_, k⟩ (⟨w, ⟨o, -⟩, rfl⟩ | ⟨b, rfl⟩)
      · change δ (w364621 m ⟨w, o⟩) - ∑ b, _ * coeff _ (t (w364621 m ⟨w, o⟩)) = 0
        simp [z, h.v015092, coeff_C]
      · change δ (w470140 m V (I b)) - ∑ b', _ * coeff _ (t (w470140 m V (I b))) = 0
        obtain ⟨a, o⟩ := h.v157470 c q b
        simp only [o, v799816]
        simp) f ⟨_, w705612 G d I⟩ rfl
  refine sub_eq_zero.1 ((mul_eq_zero.1 (show constantCoeff (t (_ ^ N)) * (_ - _) = 0 from s)).resolve_left ?_)
  rw [map_pow, map_pow]
  exact pow_ne_zero N fun o => u.not_lt (c.2.2.1 _ ▸ (w224608 (w180723.1 (h.w836701 _).1 0)).1 ((h.co _ 0).1.symm.trans o))
theorem w878712.v675756 (h : w878712 τ r φ Φ t t') (G : w161820 m V p) (R : w583508 r) (c : w082618 m V y I τ) (q : m.v542217 w340002 y) (a : m.A V ⊤) :
    ∃ e d, constantCoeff (t e) ≠ 0 ∧ t' a * t e = t' 1 * t d := by
  have g := w370625 t h.v015092
  have := Algebra.FiniteType.adjoin_of_finite (R := w433707 V) (Set.finite_range fun i => t (w470140 m V i))
  have := Algebra.FiniteType.isNoetherianRing (w433707 V) (Algebra.adjoin (w433707 V) (.range fun i => t (w470140 m V i)))
  obtain ⟨b, d, n, u⟩ := w348245 R (φ (r a))
  obtain ⟨e, e1, e2, w694113⟩ := w062418 (F := t' a) _ (fun b => (h.v157470 c q b).elim fun s o => eq_sub_of_add_eq' o.symm ▸
    sub_mem ((g _).2 ⟨_, rfl⟩) (Subalgebra.algebraMap_mem _ s)) (fun μ l z f o => by
      obtain ⟨f, rfl⟩ := (g f).1 o
      have k : ∀ s, μ (C s) = 0 := fun s => by
        rw [← mul_one (C s), ← smul_eq_C_mul, map_smul, show μ 1 = 0 by simpa using l 1 (one_mem _) 1 (one_mem _), smul_zero]
      exact (h.w107538 G c q (μ.toAddMonoidHom.comp t) (fun f f' => (congrArg μ (map_mul t f f')).trans (l _ ((g _).2 ⟨_, rfl⟩) _ ((g _).2 ⟨_, rfl⟩)))
        (fun w => (congrArg μ (h.v015092 w)).trans (k _)) f).trans (Finset.sum_eq_zero fun b _ => mul_eq_zero_of_left ((h.v157470 c q b).elim
          fun s o => (congrArg μ o).trans (by rw [map_add, k, z, add_zero])) _)) ((g _).2 ⟨d, rfl⟩) (mt (h.ker d).2 n)
    ((g _).2 ⟨b, by simpa [mul_comm] using ((h.rel a d 1 b).1 (by simpa using u)).symm⟩)
  obtain ⟨e, rfl⟩ := (g _).1 e1
  obtain ⟨d, o⟩ := (g _).1 w694113
  exact ⟨e, d, e2, by rw [map_one, one_mul, o, mul_comm]⟩

theorem w481729 (w842588 : w256031) (w684822 : w885918) (w368920 : w158891) (eg : w251610) (w398810 : w303082) (nm : v169275.w876214) : w724498 := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' x s δ Φ φ Δ w357546 w022064 w374330 le w557745
  refine or_iff_not_imp_left.2 fun nd => ?_
  have pt := w357546.fix.1
  obtain ⟨I, τ, c⟩ := (w842588 T m V p G x).1 pt
  obtain ⟨j, f, f1, f2, w207706, w816711, w337210⟩ : ∃ j, ∃ f ∈ m.B V ⊥, T.v593690 j f ∧ (∀ y I τ, w082618 m V y I τ → w387077 V (τ f)) ∧ w929671 V Δ x f ∧
      ¬ ∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1 :=
    by_contra fun n => nd (w398810 T m V p G Δ x I τ w374330 c fun j f a b d e => by_contra fun o => n ⟨j, f, a, b, d, e, o⟩)
  obtain ⟨i, ja⟩ := w756643 G w357546 c f2 (w207706 _ _ _ c) (by simpa using w816711 1 (one_mem _) 1 (map_one _)) w337210
  have pf := w357546.pf i
  have fx := (w357546.fix.2 i).1
  have w557745 := w557745 i
  refine ⟨i, ?_⟩
  generalize δ i = g, s i = s, Φ i = Φ, φ i = φ at pf fx w557745 ja ⊢
  have := Fact.mk G.1
  obtain ⟨_, _, _, -, w113447⟩ := G.2
  obtain ⟨_, _⟩ := w092895 w113447.w420516.1
  have := charP_of_injective_algebraMap (algebraMap (ZMod p) (w433707 V)).injective p
  let un : (w376745 V)ˣ →* ℂˣ := Units.map (w542547 V)
  have w654060 : ∀ t, V.valuation (un t).1 = 1 := fun t => ((V.valuation_le_one_iff _).2 t.1.2).eq_of_not_lt
    (mt (w620971 t.1).2 (t.isUnit.map (residue _)).ne_zero)
  have w337609 : ∀ t y i, T.ev (un t • y) (m.z i) = w542547 V t.1 * T.ev y (m.z i) := fun t y i => (m.w617143 i _ y).trans (congrArg (· * _) (pow_one _))
  have P : ∀ t, ∀ η ∈ Δ, m.w300491 V (un t • η • x) ∧ m.v542217 w340002 (un t • η • x) := fun t η a =>
    ⟨w199244 (w654060 t) (((w374330 η a).1.2 x).2 pt), fun i => (w337609 t _ i).symm ▸ mul_mem t.1.1.2 (w949402 w022064 η i)⟩
  have gy : ∀ t η, s • g • un t • η • x = un t • (g * η * g⁻¹) • x := fun t η => by rw [T.w067924, smul_comm, w081481 fx]
  choose E hE using fun t η a => w156232 ((T.ev (un t • η • x) : T.R →+* ℂ).comp (integralClosure (m.A V ⊤) T.R).val.toRingHom)
    fun f => w795843 (P t η a).2 (m.w082776 _ V (m.w321603 (P t η a).1.1) f.2)
  let 𝒢 := {a : (w376745 V)ˣ × T.G // a.2 ∈ Δ ∧ g * a.2 * g⁻¹ ∈ Δ}
  obtain ⟨α, hα⟩ : ∃ α : m.A V ⊤ →+* 𝒢 → w433707 V, ∀ b a, α b a = v040221 V (T.ev (un a.1.1 • a.1.2 • x) b.1) :=
    ⟨(RingHom.pi fun a : 𝒢 => E a.1.1 _ a.2.1).comp (algebraMap _ _), fun _ _ => hE _ _ _ _⟩
  obtain ⟨β, hβ, it⟩ : ∃ β : m.A V ⊤ →+* 𝒢 → w433707 V, (∀ b a, β b a = v040221 V (T.ev (un a.1.1 • (g * a.1.2 * g⁻¹) • x) b.1)) ∧
      ∀ i, β.IsIntegralElem (α (w470140 m V i)) := ⟨(RingHom.pi fun a : 𝒢 => E a.1.1 _ a.2.2).comp (algebraMap _ _), fun _ _ => hE _ _ _ _,
    fun i => by
      convert RingHom.IsIntegralElem.map (integralClosure.isIntegral ⟨_, pf.int i⟩) (RingHom.pi fun a : 𝒢 => E a.1.1 _ a.2.2) using 1
      exact funext fun a => (hα _ a).trans ((hE _ _ _ _).trans (congrArg (v040221 V) (show T.ev _ (Φ.symm _) = _ by
        rw [← gy, ← pf.pb, Φ.apply_symm_apply]; rfl))).symm⟩
  have w032096 : ∀ w, α (w364621 m w) = algebraMap _ _ (residue _ w) := fun w => funext fun a =>
    (hα _ a).trans ((congrArg (v040221 V) (AlgHom.commutes _ _)).trans (w142716 w))
  have w425014 := w370625 α w032096
  have w744003 := w370625 β fun w => funext fun a => (hβ _ a).trans ((congrArg (v040221 V) (AlgHom.commutes _ _)).trans (w142716 w))
  have w846178 : ∀ t, ∀ η ∈ Δ, ∀ t' i, v040221 V (T.ev (un (t' * t) • η • x) (m.z i)) = residue _ t'.1 * v040221 V (T.ev (un t • η • x) (m.z i)) :=
    fun t η a t' i => (w795843 (P t η a).2 ((P t η a).1.1 i)).elim fun w e => by rw [map_mul, mul_smul, w337609, ← e, ← map_mul, w142716, w142716, map_mul]
  have w683415 : ∀ t η, ∀ γ ∈ m.Γ, ∀ b : m.A V ⊤, T.ev (un t • (γ * η) • x) b.1 = T.ev (un t • η • x) b.1 := fun t η γ a b => by
    rw [mul_smul, ← T.w067924, w060802 a (m.w887954 b.2)]
  have D : ∀ a : 𝒢, ∃ I τ t t', w082618 m V (un a.1.1 • a.1.2 • x) I τ ∧ w878712 τ r φ Φ t t' ∧
      ∀ b, constantCoeff (t b) = α b a ∧ constantCoeff (t' b) = β b a := fun a => by
    obtain ⟨I, τ, c⟩ := (w842588 T m V p G _).1 (P a.1.1 _ a.2.1).1
    obtain ⟨t, t', d⟩ := w566004 w842588 w684822 G R c (P _ _ a.2.1).2 (w096400 pf c ((gy _ _).symm ▸ (P _ _ a.2.2).1))
    exact ⟨I, τ, t, t', c, d, fun b => ⟨(d.co b 0).1.trans ((congrArg (v040221 V) (c.2.2.1 _)).trans (hα b a).symm),
      (d.co b 0).2.trans ((congrArg (v040221 V) ((c.2.2.1 _).trans ((pf.pb _ _).trans (by rw [gy])))).trans (hβ b a).symm)⟩⟩
  have tr : ∀ a b c d, φ (r a) * r b = φ (r c) * r d → β a * α b = β c * α d := fun a b c d e => funext fun y => by
    obtain ⟨_, _, t, t', -, h, k⟩ := D y
    simpa only [map_mul, k, Pi.mul_apply] using congrArg constantCoeff ((h.rel a b c d).1 e)
  obtain ⟨C, hC⟩ : ∃ C, C = Algebra.adjoin (w433707 V) (.range fun i => β (w470140 m V i)) := ⟨_, rfl⟩
  rw [← hC] at w744003
  have w912599 : ∀ i, IsIntegral C (α (w470140 m V i)) := fun i => (it i).elim fun Q q =>
    ⟨Q.map (β.codRestrict C fun a => (w744003 _).2 ⟨a, rfl⟩), q.1.map _, (Polynomial.eval₂_map _ _ _).trans q.2⟩
  have : Algebra.FiniteType (w433707 V) C := hC ▸ Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  have := Algebra.FiniteType.isNoetherianRing (w433707 V) C
  have w570589 : ∀ (a : 𝒢) i, ∃ e ∈ C, e a ≠ 0 ∧ e * α (w470140 m V i) ^ p ∈ C := fun a i => by
    obtain ⟨_, _, t, t', -, h, -⟩ := D a
    obtain ⟨b, e⟩ := pf.ins.1 (r (w470140 m V i))
    obtain ⟨I', _, -, ⟨d, d1, d2⟩, -⟩ := (w842588 T m V p G _).1 (P a.1.1 _ a.2.2).1
    obtain ⟨Q, w087246, w105579⟩ : r.IsIntegralElem b := RingHom.IsIntegralElem.of_map φ.injective
      (e ▸ @IsIntegral.pow _ _ _ _ (φ.comp r).toAlgebra _ (h.int _ (pf.int i)) p)
    obtain ⟨N, u, o⟩ := nm T m m' V p κ κ' r r' G G' R R' d d1 I' ⟨_, w705612 G d I'⟩ rfl b fun O o _ _ =>
      (IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O b from ⟨Q.map (r.codRestrict O o), w087246.map _,
        (Polynomial.eval₂_map _ _ _).trans w105579⟩)).elim fun w e => e ▸ w.2
    refine ⟨β (⟨_, w705612 G d I'⟩ ^ (N + 1)), (w744003 _).2 ⟨_, rfl⟩, ?_, (w744003 _).2 ⟨u, ?_⟩⟩
    · rw [map_pow]
      exact pow_ne_zero _ fun z => d2.not_lt ((w224608 (w795843 (P _ _ a.2.2).2 ((V.valuation_le_one_iff _).1 d2.le))).1 ((hβ _ a).symm.trans z))
    · rw [← map_pow α, tr _ _ u 1 (by rw [map_one, mul_one, ← o, map_mul, e, map_pow r, map_pow r]), map_one, mul_one]
  have w136914 : ∀ η (h : η ∈ Δ ∧ g * η * g⁻¹ ∈ Δ) i, ∃ e ∈ C, e (⟨(1, η), h⟩ : 𝒢) ≠ 0 ∧ e * α (w470140 m V i) ∈ C := fun η h =>
    w920518 p C _ (Pi.evalAlgHom (w433707 V) (fun _ => w433707 V) (⟨(1, η), h⟩ : 𝒢)) w912599 (w570589 _) fun F μ l u lb z i => by
      obtain ⟨I', τ', t, t', c', d, k⟩ := D ⟨(1, η), h⟩
      have q := (P 1 η h.1).2
      have w020604 : ∀ b, α b ∈ F := fun b => Algebra.adjoin_le (Set.range_subset_iff.2 u) ((w425014 _).2 ⟨b, rfl⟩)
      have de : ∀ b, μ (α b) = ∑ n, μ (α (w470140 m V (I' n))) * coeff (.single n 1) (t b) := d.w107538 G c' q (μ.toAddMonoidHom.comp α)
        (fun a b => (congrArg μ (map_mul α a b)).trans ((lb _ (w020604 a) _ (w020604 b)).trans (by rw [(k a).1, (k b).1]; rfl)))
        fun w => (congrArg μ (w032096 w)).trans (z _ (C.algebraMap_mem _))
      choose w hw using fun n => residue_surjective (μ (α (w470140 m V (I' n))))
      obtain ⟨v1, v2⟩ := w106168 c'.2.2 fun n => w542547 V (w n)
      have w942729 : ∀ f H, τ' f ∈ w501058 V _ → (∀ ν, coeff ν H = v040221 V (coeff ν (τ' f))) → (V.valuation (w514042 τ' (fun n => w542547 V (w n)) f) < 1 ↔
          ∑ n, μ (α (w470140 m V (I' n))) * coeff (.single n 1) H = 0) := fun f H ⟨J, e⟩ o => by
        simp only [w421925, o, ← e, coeff_map, w142716, ← hw, ← map_mul, ← map_sum, w620971]
      rw [map_one, one_smul] at c' v1 q
      refine (de _).trans ((w942729 _ _ (d.w836701 (w470140 m V i)).1 fun ν => (d.co _ ν).1).1 (w420516 w842588 w368920 eg G w374330 le w022064 ⟨f1, w207706, w816711⟩ c pf.pb fx ja h.1 h.2 c' v1
        (fun n => (v2 n).symm ▸ (w n).2) (fun b o n => (w942729 _ _ (d.w836701 ⟨b, o⟩).1 fun ν => (d.co _ ν).1).2 ((de _).symm.trans ?_))
        (fun n => (w942729 _ _ (d.w836701 (w470140 m V n)).2 fun ν => (d.co _ ν).2).2 ?_) i))
      · rw [show α ⟨b, o⟩ = 0 from funext fun a => (hα _ a).trans ((w224608 (w795843 (P _ _ a.2.1).2 (m.w321603 (P _ _ a.2.1).1.1 b o))).2
          (n _ a.2.1 _ (w654060 _))), map_zero]
      · obtain ⟨e, b, e1, e2⟩ := d.v675756 G R c' q (w470140 m V n)
        have := congrArg μ (tr _ _ _ _ ((d.rel _ _ _ _).2 e2))
        rw [map_one, one_mul] at this e2
        rw [lb _ (l ((w744003 _).2 ⟨_, rfl⟩)) _ (w020604 e), z _ ((w744003 _).2 ⟨_, rfl⟩), mul_zero, add_zero, de b, de e, ← e2] at this
        simp only [v452230, mul_add, Finset.sum_add_distrib, mul_left_comm _ (constantCoeff _), ← Finset.mul_sum] at this
        rw [(k _).2] at this
        exact (mul_eq_zero.1 (left_eq_add.1 this)).resolve_left e1
  obtain ⟨N, n0, h⟩ := w590779 (p := p) (u := fun a i => α (w470140 m V i) a) (u' := fun a i => β (w470140 m V i) a) hC (Set.Subset.antisymm (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨γ, b, d⟩ := (w557745 _ a.2.1).2
      have e : g * (g⁻¹ * (γ * a.1.2) * g) * g⁻¹ = γ * a.1.2 := by group
      exact ⟨⟨(a.1.1, _), d, e.symm ▸ mul_mem (le b) a.2.1⟩, funext fun i => by simp only [hα, hβ, e, w683415 _ _ _ b]⟩) (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨γ, b, d⟩ := (w557745 _ a.2.2).1
      exact ⟨⟨(a.1.1, _), mul_mem (le b) a.2.2, d⟩, funext fun i => by simp only [hα, hβ, w683415 _ _ _ b]⟩)) (fun t z a => by
      obtain ⟨w, rfl⟩ := residue_surjective t
      obtain ⟨w, rfl⟩ := (residue_ne_zero_iff_isUnit w).1 z
      exact ⟨⟨(w * a.1.1, a.1.2), a.2⟩, funext fun i => (hα _ _).trans ((w846178 _ _ a.2.1 w i).trans (congrArg (_ * ·) (hα (w470140 m V i) a).symm)),
        funext fun i => (hβ _ _).trans ((w846178 _ _ a.2.2 w i).trans (congrArg (_ * ·) (hβ (w470140 m V i) a).symm))⟩) w912599
    fun a => ⟨⟨(1, a.1.2), a.2⟩, residue _ a.1.1⁻¹.1, (a.1.1⁻¹.isUnit.map (residue _)).ne_zero, funext fun i => (hβ _ _).trans
      ((inv_mul_cancel a.1.1 ▸ w846178 _ _ a.2.2 a.1.1⁻¹ i).trans (congrArg (_ * ·) (hβ (w470140 m V i) a).symm)), w136914 _ a.2⟩
  refine ⟨N, n0, fun η a k => ⟨((w374330 _ (k N).1).1.2 x).2 pt, ((w374330 _ (k 0).1).1.2 x).2 pt, fun b q => ?_⟩⟩
  have := h (fun n => ⟨(1, a n * η n), mul_mem (le (k n).2.1) (k n).1, (k n).2.2 ▸ (k (n + 1)).1⟩) fun n => funext fun i => by
    simp only [hα, hβ, w683415 _ _ _ (k _).2.1, (k n).2.2]
  have q' := w113447.v308409 (m.w708764.1 q).1 (m.w708764.1 q).2
  have := (hα _ _).symm.trans ((Algebra.adjoin_le (S := AlgHom.equalizer (Pi.evalAlgHom (w433707 V) (fun _ => w433707 V) _)
    (Pi.evalAlgHom (w433707 V) (fun _ => w433707 V) _)) (Set.range_subset_iff.2 (congrFun this)) ((w425014 _).2 ⟨⟨b, q'⟩, rfl⟩)).trans (hα _ _))
  simp only [map_one, one_smul, mul_smul, w060802 (k _).2.1 (m.w708764.1 q).1] at this
  exact (w374367 (w795843 (w949402 w022064 _) (w558391.w263381 (((w374330 _ (k N).1).1.2 x).2 pt).1 q))
    (w795843 (w949402 w022064 _) (w558391.w263381 (((w374330 _ (k 0).1).1.2 x).2 pt).1 q))).1 this

end w581521.w030224
