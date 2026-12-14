import P.M84948
import P.M60160
import P.M15888

set_option autoImplicit false
noncomputable section
namespace w581521.w030224
open w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.v169275.P w581521.w243304 MvPowerSeries IsLocalRing
open scoped Classical
variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {A : Subgroup T.G} {x y : T.X} {g : T.G} {p : ℕ} {f : T.R} {a b : ℂ}
  {I : w529675 m} {τ : w213904 T} {σ : Type} {F : MvPowerSeries σ ℂ} {v : T.R →+ ℂ}

theorem v602423 {A κ L : Type} [CommRing A] [Field κ] [Field L] (r : A →+* κ) (h : ∀ b, ∃ a a', b = r a / r a') (t : A →+* L)
    (z : ∀ a, r a = 0 ↔ t a = 0) : ∃ θ : κ →+* L, ∀ a, θ (r a) = t a := by
  let _ := r.kerLift.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective _ κ).2 r.kerLift_injective
  have := IsFractionRing.of_field (A ⧸ RingHom.ker r) κ fun b => (h b).elim fun a ⟨a', e⟩ => ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ a', e⟩
  exact ⟨_, fun a => IsFractionRing.lift_algebraMap (K := κ) (RingHom.lift_injective_of_ker_le_ideal (RingHom.ker r)
    (fun a => (z a).1) fun a => (z a).2) (Ideal.Quotient.mk _ a)⟩
theorem w332985 {K : Type} [Field K] [IsAlgClosed K] (O : ValuationSubring K) : IsAlgClosed (ResidueField O) := .of_exists_root _ fun f u i => by
  obtain ⟨g, rfl, d, q⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.mem_lifts_of_surjective residue_surjective f) u
  obtain ⟨x, e⟩ := IsAlgClosed.exists_aeval_eq_zero K g (d.trans_ne (Polynomial.degree_pos_of_irreducible i).ne')
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O x from ⟨g, q, e⟩)
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_eq_zero_iff _ (IsFractionRing.injective O K)] at e
  exact ⟨_, (Polynomial.eval_map_apply _ y).trans ((congrArg _ e).trans (map_zero _))⟩
variable (V)
abbrev w376745 := V.comap (algebraMap w340002 ℂ)
abbrev w433707 := ResidueField (w376745 V)
def w542547 : w376745 V →+* ℂ := (algebraMap w340002 ℂ).comp (w376745 V).subtype
def v040221 (a : ℂ) : w433707 V := if h : a ∈ V ∧ a ∈ w340002 then residue _ ⟨⟨a, h.2⟩, h.1⟩ else 0
def w501058 (σ : Type) : Subring (MvPowerSeries σ ℂ) := (map (w542547 V)).range
instance : IsAlgClosed (w433707 V) := have := IsAlgClosure.isAlgClosed ℚ (K := w340002); w332985 _
variable {V}
theorem w142716 (w : w376745 V) : v040221 V (w542547 V w) = residue _ w := dif_pos ⟨w.2, w.1.2⟩
theorem w551538 : a ∈ (w542547 V).range ↔ a ∈ V ∧ a ∈ w340002 := ⟨fun ⟨w, e⟩ => e ▸ ⟨w.2, w.1.2⟩, fun h => ⟨⟨⟨a, h.2⟩, h.1⟩, rfl⟩⟩
theorem w620971 (w : w376745 V) : residue _ w = 0 ↔ V.valuation (w542547 V w) < 1 :=
  (residue_eq_zero_iff w).trans (((w376745 V).valuation_lt_one_iff w).trans (by rw [v974137.T.w308652]; rfl))
theorem w224608 (h : a ∈ (w542547 V).range) : v040221 V a = 0 ↔ V.valuation a < 1 := by obtain ⟨w, rfl⟩ := h; rw [w142716, w620971]
theorem w374367 (h : a ∈ (w542547 V).range) (k : b ∈ (w542547 V).range) : v040221 V a = v040221 V b ↔ V.valuation (a - b) < 1 := by
  obtain ⟨w, rfl⟩ := h
  obtain ⟨w', rfl⟩ := k
  rw [w142716, w142716, ← map_sub, ← w620971, map_sub, sub_eq_zero]
theorem w092895 [Fact p.Prime] (l : V.valuation p < 1) : ∃ _ : Algebra (ZMod p) (w433707 V), Algebra.IsAlgebraic (ZMod p) (w433707 V) := by
  have := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast (residue (w376745 V)) p).symm.trans ((w620971 _).2 (by rwa [map_natCast])))
  let _ := ZMod.algebra (w433707 V) p
  refine ⟨_, ⟨fun b => ?_⟩⟩
  obtain ⟨w, rfl⟩ := residue_surjective b
  obtain ⟨f, z, e⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 w.1.2)
  refine ⟨f.primPart.map (algebraMap ℤ _), fun o => (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).not_unit (f.isPrimitive_primPart _
    ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
      ((Polynomial.coeff_map (algebraMap ℤ (ZMod p)) i).symm.trans (by rw [o]; rfl)))), ?_⟩
  have := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := ZMod p) (A := w433707 V) (RingHom.ext_int _ _)
  rw [Polynomial.aeval_map_algebraMap]
  refine (Polynomial.aeval_algHom_apply (residue (w376745 V)).toIntAlgHom w _).trans ((w620971 _).2 ?_)
  exact (congrArg _ ((Polynomial.aeval_algHom_apply (w542547 V).toIntAlgHom w _).symm.trans
    (Polynomial.aeval_primPart_eq_zero z e))).trans_lt ((map_zero _).trans_lt zero_lt_one)
theorem w156232 {R : Type} [CommRing R] (φ : R →+* ℂ) (h : ∀ a, φ a ∈ (w542547 V).range) : ∃ t : R →+* w433707 V, ∀ a, t a = v040221 V (φ a) :=
  (v236714 (w542547 V) (Subtype.val_injective.comp Subtype.val_injective) φ).elim fun e q => ⟨(residue _).comp (e.comp ((RingHom.id R).codRestrict _ h)),
    fun a => (w142716 _).symm.trans (congrArg _ (q ⟨a, h a⟩))⟩
theorem w180723 : F ∈ w501058 V σ ↔ ∀ μ, coeff μ F ∈ (w542547 V).range :=
  ⟨fun ⟨G, e⟩ μ => ⟨coeff μ G, congrArg (coeff μ) e⟩, fun h => ⟨fun μ => (h μ).choose, MvPowerSeries.ext fun μ => (h μ).choose_spec⟩⟩
theorem w313663 : ∃ t : w501058 V σ →+* MvPowerSeries σ (w433707 V), ∀ F μ, coeff μ (t F) = v040221 V (coeff μ F.1) :=
  (v236714 (map (σ := σ) (w542547 V)) (fun _ _ e => MvPowerSeries.ext fun μ => Subtype.ext (Subtype.ext (congrArg (coeff μ) e))) (.id _)).elim
    fun e q => ⟨(map (residue _)).comp e, fun F μ => (w142716 _).symm.trans (congrArg (v040221 V <| coeff μ ·) (q F))⟩
def w398963 : w501058 V σ →+* MvPowerSeries σ (w433707 V) := w313663.choose
theorem w905139 (F : w501058 V σ) (μ : σ →₀ ℕ) : coeff μ (w398963 F) = v040221 V (coeff μ F.1) := w313663.choose_spec F μ
theorem w832098 (F : w501058 V σ) : w398963 F = 0 ↔ w943200 V F.1 := MvPowerSeries.ext_iff.trans (forall_congr' fun μ => by
  rw [w905139, map_zero, w224608 (w180723.1 F.2 μ)])
theorem w836701 (w684822 : w885918) (G : w161820 m V p) (c : w082618 m V y I τ) (r : m.v542217 w340002 y) (h : w387077 V (τ f)) : τ f ∈ w501058 V _ :=
  w180723.2 fun μ => w551538.2 ⟨h μ, (w684822 T m V p G y I τ c).1 r f μ⟩
theorem w795843 (r : m.v542217 w340002 y) (h : T.ev y f ∈ V) : T.ev y f ∈ (w542547 V).range := w551538.2 ⟨h, mem_algebraicClosure_iff.2 (w558391.w873009 r f)⟩
theorem w199244 {t : ℂˣ} (u : V.valuation t.1 = 1) (h : m.w300491 V y) : m.w300491 V (t • y) :=
  ⟨fun i => (show T.ev (t • y) (m.z i) = t.1 ^ 1 * T.ev y (m.z i) from m.w617143 i t y).symm ▸
    mul_mem (pow_mem ((V.valuation_le_one_iff _).1 u.le) 1) (h.1 i), h.2.imp fun c q => ⟨q.1, by
    rw [show T.ev (t • y) _ = _ from m.w037928 c t y, map_mul, map_pow, u, one_pow, one_mul, q.2]⟩⟩
theorem w702315 (h : V.valuation a < 1) (k : b ∈ V) : V.valuation (a * b) < 1 :=
  (map_mul _ _ _).trans_lt ((mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 k)).trans_lt h)
theorem w425797 {s : ℂˣ} {Φ : w509195 T} (h : w497977 s g Φ) (a : T.G) (f : T.R) : Φ (T.ρ a f) = T.ρ (g⁻¹ * a * g) (Φ f) := w652441 fun x => by
  rw [h, w001073, w001073, h, T.w067924, ← mul_smul, ← mul_smul g, show g * (g⁻¹ * a * g)⁻¹ = a⁻¹ * g by group]
theorem w096400 {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {s Φ φ} (h : w727035 p s g Φ r r φ) (c : w082618 m V y I τ) (q : m.w300491 V (s • g • y)) :
    w478512 Φ r r φ τ := h.reg 1 (one_mem _) 1 (one_mem _) Φ y I τ (by simpa using h.pb) c (by simpa using q)

theorem v651521 (h : f ∈ T.v062926 A) (γ : m.Γ) : T.ρ (QuotientGroup.mk γ : m.w309457 A).out.1 f = T.ρ γ.1 f := by
  obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) γ
  rw [e, Subgroup.coe_mul, w735624, h a.1.1 a.2]
theorem w632206 [Fintype (m.w309457 A)] (h : f ∈ T.v062926 A) : ∑ q : m.w309457 A, T.ρ q.out.1 f ∈ T.v062926 m.Γ ∧ ∏ q : m.w309457 A, T.ρ q.out.1 f ∈ T.v062926 m.Γ := by
  have k : ∀ (γ : m.Γ) (q : m.w309457 A), T.ρ γ.1 (T.ρ q.out.1 f) = T.ρ (γ • q).out.1 f := fun γ q => by
    rw [← MulAction.Quotient.mk_smul_out, v651521 h, ← w735624]; rfl
  exact ⟨fun γ a => (map_sum _ _ _).trans (Fintype.sum_equiv (MulAction.toPerm (⟨γ, a⟩ : m.Γ)) _ _ (k ⟨γ, a⟩)),
    fun γ a => (map_prod _ _ _).trans (Fintype.prod_equiv (MulAction.toPerm (⟨γ, a⟩ : m.Γ)) _ _ (k ⟨γ, a⟩))⟩
theorem w941449 (G : w161820 m V p) (l : v080436 m A) (e : m.w862183 V A) (h : m.w300491 V y) (r : m.v542217 w340002 y) : ∃ u ∈ m.B V A, V.valuation (T.ev y u) = 1 ∧
    ∀ γ ∈ m.Γ, γ ∉ A → V.valuation (T.ev y (T.ρ γ u)) < 1 := by
  obtain ⟨_, _, _, -, w113447⟩ := G.2
  have := m.w836007 l.1
  have := Fintype.ofFinite (m.w309457 A)
  choose u u1 w780697 w991243 using fun q : m.w309457 A => show ∃ u ∈ m.B V A, V.valuation (T.ev y u) = 1 ∧ (q.out.1 ∉ A → T.ev y (T.ρ q.out.1 u) = 0) from
    (em (q.out.1 ∈ A)).elim (fun a => ⟨1, one_mem _, by simp, absurd a⟩) fun a => by
      have s := h.smul (inv_mem q.out.2)
      obtain ⟨f, b⟩ := not_forall.1 fun c => a (inv_mem_iff.1 (w113447.v456095 G.1 l.1 l.2.1 e (inv_mem q.out.2) (w125699 ⟨h, s, c⟩)))
      obtain ⟨b, c⟩ := Classical.not_imp.1 b
      obtain ⟨w, d⟩ := w795843 (w949402 r _) (w558391.w263381 s.1 b)
      have k : ∀ x, T.ev x (f - algebraMap w340002 T.R w.1) = T.ev x f - T.ev (q.out.1⁻¹ • y) f := fun x => by
        rw [map_sub, AlgHom.commutes, ← d]; rfl
      exact ⟨_, sub_mem b (m.w152723 l.2.1 (m.w320738 w.2)), (k y).symm ▸ ((V.valuation_le_one_iff _).2
        (sub_mem (w558391.w263381 h.1 b) (w558391.w263381 s.1 b))).eq_of_not_lt c, fun _ => by rw [w001073, k, sub_self]⟩
  refine ⟨∏ q, u q, prod_mem fun q _ => u1 q, by simp only [map_prod, w780697, Finset.prod_const_one], fun γ a b => ?_⟩
  rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk ⟨γ, a⟩)) ((congrArg _ (v651521 (m.w708764.1 (u1 _)).1
    ⟨γ, a⟩).symm).trans (w991243 _ fun c => b ((A.mul_mem_cancel_left (inv_mem c)).1 
      ((QuotientGroup.eq (s := A.subgroupOf m.Γ) (b := ⟨γ, a⟩)).1 (QuotientGroup.out_eq' _))))), map_zero]
  exact zero_lt_one
theorem w708351 (G : w161820 m V p) (o : A ∈ T.Op) {ι : Type} [Fintype ι] (u : ι → T.R) (h : ∀ i, u i ∈ T.v062926 A)
    (l : A.relIndex m.Γ < Fintype.card ι) : ∃ c : ι → m.A V ⊤, ∑ i, (c i).1 * u i = 0 ∧ ∃ i, c i ∉ m.v657442 V ⊤ := by
  obtain ⟨_, _, _, -, w113447⟩ := G.2
  have := m.w836007 o
  have := Fintype.ofFinite (m.w309457 A)
  obtain ⟨c, e, i, z⟩ := Fintype.not_linearIndependent_iff.1 fun q : LinearIndependent T.R fun i (q : m.w309457 A) => T.ρ q.out.1 (u i) =>
    l.not_ge (q.fintype_card_le_finrank.trans_eq ((Module.finrank_fintype_fun_eq_card _).trans Nat.card_eq_fintype_card.symm))
  obtain ⟨B, w747348, w583709⟩ := m.w668241 c
  have := m.w836007 w747348.op
  have := Fintype.ofFinite (m.w309457 B)
  obtain ⟨n, q⟩ := Finset.dvd_prod_of_mem (fun q : m.w309457 B => T.ρ q.out.1 (c i)) (Finset.mem_univ (QuotientGroup.mk 1))
  have n1 := (w632206 (m := m) (w583709 i)).2
  have n0 : c i * n ≠ 0 := by
    simpa [v651521 (w583709 i)] using q.symm.trans_ne (Finset.prod_ne_zero_iff.2 fun q _ => (map_ne_zero_iff _ (T.ρ _).injective).2 z)
  rw [q, v651521 (w583709 i), OneMemClass.coe_one, map_one, AlgEquiv.one_apply] at n1
  have w570428 : n ∈ T.v062926 B := fun γ a => mul_left_cancel₀ z (by rw [← n1 γ (w747348.le a), map_mul, w583709 i γ a])
  choose s t t1 t2 using fun j => w113447.v046139 (w632206 (m := m) ((w409063 B).mul_mem (w583709 j) w570428)).1
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, k⟩ := Finite.exists_max fun j => V.valuation (s j).1
  have s0 : (s j).1 ≠ 0 := fun o => by
    have := t2 i
    rw [show s i = 0 from Subtype.ext (V.valuation.zero_iff.1 (le_zero_iff.1 ((k i).trans_eq (by rw [o, map_zero])))), zero_smul,
      Finset.sum_congr rfl fun q _ => n1 _ q.out.2, Finset.sum_const, nsmul_eq_mul] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) n0 this
  have s1 : s j ≠ 0 := fun o => s0 (congrArg Subtype.val o)
  refine ⟨fun i => ⟨_, m.w320738 (c := s i / s j) ((V.valuation_le_one_iff _).1 ((map_div₀ V.valuation (s i).1 (s j).1).trans_le
    (div_le_one_of_le₀ (k i) zero_le')))⟩ * t i, ?_, j, fun o => t1 j (Set.mem_of_eq_of_mem (Subtype.ext (by simp [div_self s1])) o)⟩
  simp only [Subring.coe_mul, ← Algebra.smul_def, div_eq_inv_mul, mul_smul, ← t2, smul_mul_assoc, ← Finset.smul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_zero fun q _ => ?_, smul_zero]
  have := congrArg (T.ρ q.out.1 <| n * · (QuotientGroup.mk q.out⁻¹)) e
  simp only [Finset.sum_apply, Pi.smul_apply, v651521 (h _), smul_eq_mul, Finset.mul_sum, map_sum, map_mul, Subgroup.coe_inv, v074746,
    Pi.zero_apply, mul_zero, map_zero] at this
  exact (Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring).trans this

theorem v452230 {R : Type} [CommRing R] (i : σ) (F G : MvPowerSeries σ R) : coeff (.single i 1) (F * G) =
    constantCoeff F * coeff (.single i 1) G + constantCoeff G * coeff (.single i 1) F := by
  simpa [← coeff_zero_eq_constantCoeff_apply (pderiv i _), coeff_pderiv, -Derivation.leibniz] using
    congrArg constantCoeff ((pderiv i).leibniz F G)
theorem v799816 {R : Type} [CommRing R] (i j : σ) (a : R) : coeff (.single i 1) (C a + X j) = if i = j then 1 else 0 := by
  simp [coeff_C, coeff_X, Finsupp.single_left_inj]
variable (y v) in
def w544874 : Prop := (∀ f g, v (f * g) = T.ev y f * v g + T.ev y g * v f) ∧ ∀ a, v (algebraMap w340002 T.R a) = 0
variable (τ) in
def w514042 (ξ : Fin (T.n + 1) → ℂ) : T.R →+ ℂ := .mk' (fun f => ∑ b, ξ b * coeff (.single b 1) (τ f)) fun f g => by
  simp only [map_add, mul_add, Finset.sum_add_distrib]
theorem w421925 (ξ : Fin (T.n + 1) → ℂ) (f : T.R) : w514042 τ ξ f = ∑ b, ξ b * coeff (.single b 1) (τ f) := rfl
theorem w106168 (h : w268332 m y I τ) (ξ : Fin (T.n + 1) → ℂ) : w544874 y (w514042 τ ξ) ∧ ∀ b, w514042 τ ξ (m.z (I b)) = ξ b := by
  refine ⟨⟨fun f g => ?_, fun a => (w421925 ξ _).trans (Finset.sum_eq_zero fun b _ => by
    rw [AlgHom.commutes, w033049, coeff_C, if_neg (by simp), mul_zero])⟩, fun b => ?_⟩
  · simp only [w421925, map_mul, v452230, h.1, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  · simp only [w421925, h.2, v799816]
    simp
theorem w544874.comp (h : w544874 y v) (Φ : w509195 T) (e : ∀ f, T.ev y (Φ f) = T.ev x f) : w544874 x (v.comp Φ) :=
  ⟨fun f g => (congrArg v (map_mul Φ f g)).trans (by rw [h.1, e, e]; rfl), fun a => (congrArg v (Φ.commutes a)).trans (h.2 a)⟩
theorem w107538 (G : w161820 m V p) (c : w082618 m V y I τ) (h : w544874 y v) (f : T.R) : v f = ∑ b, v (m.z (I b)) * coeff (.single b 1) (τ f) := by
  obtain ⟨d, e, u⟩ := c.2.1
  obtain ⟨k, k'⟩ := w106168 c.2.2 fun b => v (m.z (I b))
  let _ := Module.compHom ℂ (T.ev y : T.R →+* ℂ)
  obtain ⟨N, q⟩ := (v514491 T m V p G d e I ℂ).1 (v - w514042 τ fun b => v (m.z (I b))) (fun f g => by
    simp only [AddMonoidHom.sub_apply]
    change _ = T.ev y f * _ + T.ev y g * _
    rw [h.1, k.1]; ring) (fun a => sub_eq_zero.2 ((h.2 a).trans (k.2 a).symm)) (fun b => sub_eq_zero.2 (k' b).symm) f
  exact (sub_eq_zero.1 ((mul_eq_zero.1 (show T.ev y (v674267 m d I ^ N) * (v f - w514042 τ _ f) = 0 from q)).resolve_left
    ((map_pow _ _ _).trans_ne (pow_ne_zero N (w713276 u).1)))).trans (w421925 _ f)
theorem w380100 (G : w161820 m V p) (c : w082618 m V y I τ) (h : w544874 y v) (i : w387077 V (τ f)) : ((∀ b, v (m.z (I b)) ∈ V) → v f ∈ V) ∧
    ((∀ b, V.valuation (v (m.z (I b))) < 1) → V.valuation (v f) < 1) := by
  rw [w107538 G c h f]
  exact ⟨fun q => sum_mem fun b _ => mul_mem (q b) (i _), fun q => V.valuation.map_sum_lt one_ne_zero fun b _ => w702315 (q b) (i _)⟩

end w581521.w030224
