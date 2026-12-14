import P.M22116

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.J
open Matrix Complex Filter Topology Metric w174642.B w581521.w964983 w581521.w964983.P w581521.w234091.Ab w581521.w624951.P
open w581521.W (v592540 v426578 Int v658437 v699051 w748115 w137743 w053045 v200799 w225675 w739545 w056596 w409063 w945785 w278384 w039537 w093127 w921278)
open w581521.v783488 (w122178)
open w581521.w234091.w801962 (w636601 w047497)
open w581521.N.w019269 (w356276)
open MvPolynomial (eval aeval IsHomogeneous)
open w810138.w250134
variable {D : w063846} {w k c δ Y : ℕ} {s : w295602 D.n ℝ → Fin (v426578 D + 1) → ℂ} {f g : w295602 D.n ℝ → ℂ} {Γ : Subgroup (w473129 D.n)}
abbrev w119390 (D : w063846) := MvPolynomial (Fin (v426578 D + 1)) ℂ

theorem w750787 {G : Type} [Group G] {Γ Λ : Subgroup G} (h : 0 < Γ.relIndex Λ) :
    ∃ Δ : Finset G, Δ.card ≤ Γ.relIndex Λ ∧ (∀ δ ∈ Δ, δ ∈ Λ) ∧ ∀ γ ∈ Λ, ∃ δ ∈ Δ, γ * δ⁻¹ ∈ Γ := by
  classical
  have := Subgroup.index_ne_zero_iff_finite.1 h.ne'
  haveI := Fintype.ofFinite (Λ ⧸ Γ.subgroupOf Λ)
  refine ⟨Finset.univ.image fun q : Λ ⧸ Γ.subgroupOf Λ => (q.out⁻¹).1, Finset.card_image_le.trans_eq Nat.card_eq_fintype_card.symm,
    Finset.forall_mem_image.2 fun q _ => (q.out⁻¹).2, fun γ a =>
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨γ, a⟩⁻¹)), ?_⟩⟩
  simpa [Subgroup.mem_subgroupOf] using
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := Γ.subgroupOf Λ) ⟨γ, a⟩⁻¹)).symm
theorem w370546 {k' : ℕ} (a : w380327 D Γ 1 k f) (b : w380327 D Γ 1 k' g) : w380327 D Γ 1 (k + k') fun x => f x * g x :=
  w484330.2 ⟨(w902096 D).mul_mem (w484330.1 a).1 (w484330.1 b).1, fun γ i y m => by
    simp only [(w484330.1 a).2 γ i y m, (w484330.1 b).2 γ i y m]; ring⟩
theorem w637111 (a : w380327 D Γ 1 k f) (n : ℕ) : w380327 D Γ 1 (n * k) fun x => f x ^ n :=
  w484330.2 ⟨(w902096 D).pow_mem (w484330.1 a).1 n, fun γ i y m => by simp only [(w484330.1 a).2 γ i y m]; ring⟩
theorem w724403 {ι : Type} [Fintype ι] {F : ι → w295602 D.n ℝ → ℂ} (a : ∀ i, w380327 D Γ 1 k (F i)) (u : ι → ℂ) :
    w380327 D Γ 1 k fun x => ∑ i, u i * F i x :=
  w484330.2 ⟨w473002 _ fun i => (w902096 D).smul_mem (w484330.1 (a i)).1 _, fun γ i y m => by
    simp only [fun j => (w484330.1 (a j)).2 γ i y m, Finset.mul_sum, mul_left_comm]⟩
theorem w430874 (l : Γ ≤ D.w499190 3) (h : D.w387038 3 k f) : w380327 D Γ 1 k f := w484330.2 ⟨h.1, fun γ i => h.2 γ (l i)⟩
theorem w007183 (cn : w731612) (l : Γ ≤ D.w499190 3) (a : w380327 D Γ 1 k f) {γ β : w473129 D.n} (i : β ∈ D.w499190 3) (q : γ * β⁻¹ ∈ Γ) {x} (m : x ∈ D.X) :
    w964983.v276258 D γ k f x = w964983.v276258 D β k f x := by
  have m' := w893910 (v783488.w851393.w206181 i) m
  rw [← inv_mul_cancel_right γ β, ← w240050.K.w056069 cn _ i m, w964983.v276258, w964983.v276258, w964983.v276258, (w484330.1 a).2 _ q _ m',
    mul_div_cancel_left₀ _ (pow_ne_zero _ (w733844 cn (v783488.w851393.w206181 (l q)) m').1)]

theorem w780255 (fs : ∀ i, D.w387038 3 w (s · i)) {C : ℕ} (d0 : ∀ k j (f : Fin j → w295602 D.n ℝ → ℂ), (∀ i, D.w387038 3 k (f i)) →
    LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ^ 2 ≤ C * (k + 1) ^ (2 * v426578 D + 1))
    (hδ : δ = C * (w * (c + v426578 D) + 1) ^ (2 * v426578 D + 1)) (h : D.w387038 3 (w * c) f) : ∃ P : Polynomial (w119390 D), P ≠ 0 ∧ P.natDegree ≤ δ ∧
      ∀ x ∈ D.X, ∀ u : ℂ, P.eval₂ (eval (u • s x)) (u ^ c * f x) = 0 := by
  let t : Fin (δ + 1) × (Fin (v426578 D) → Fin (δ + 1)) → Fin (v426578 D + 1) →₀ ℕ := fun α =>
    Finsupp.equivFunOnFinite.symm (Fin.cons ((c + v426578 D) * δ - (∑ i, (α.2 i : ℕ) + c * α.1)) fun i => α.2 i)
  have w684822 : ∀ α, (t α).degree + c * α.1 = (c + v426578 D) * δ := fun α => by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, add_assoc]
    exact Nat.sub_add_cancel ((add_le_add ((Finset.sum_le_card_nsmul _ _ δ fun i _ => Nat.lt_succ_iff.1 (α.2 i).2))
      (Nat.mul_le_mul_left c (Nat.lt_succ_iff.1 α.1.2))).trans_eq (by simp; ring))
  have hm := fun α (a : ℂ) => MvPolynomial.isHomogeneous_monomial (d := t α) a rfl
  obtain ⟨a, ha, α₀, h0⟩ := Fintype.not_linearIndependent_iff.1 fun li : LinearIndependent ℂ fun α (x : D.X) =>
      eval (s x) (MvPolynomial.monomial (t α) 1) * f x ^ (α.1 : ℕ) => by
    have := d0 (w * ((c + v426578 D) * δ)) _ (fun i x => eval (s x) (MvPolynomial.monomial (t ((Fintype.equivFin _).symm i)) 1) *
      f x ^ (((Fintype.equivFin _).symm i).1 : ℕ)) (fun i => by
        rw [← w684822 ((Fintype.equivFin _).symm i), mul_add, ← mul_assoc, mul_comm (w * c)]
        exact w186267 (w029398 fs (hm _ 1)) (w233756 h _)) (li.comp _ (Fintype.equivFin _).symm.injective)
    have a : w * ((c + v426578 D) * δ) + 1 ≤ (w * (c + v426578 D) + 1) * (δ + 1) := by nlinarith [Nat.zero_le (w * (c + v426578 D))]
    have b := this.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left a _))
    rw [mul_pow, ← mul_assoc, ← hδ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      show ((δ + 1) * (δ + 1) ^ v426578 D) ^ 2 = (δ + 1) * (δ + 1) ^ (2 * v426578 D + 1) by generalize δ + 1 = u; ring] at b
    exact absurd (Nat.le_of_mul_le_mul_right b (by positivity)) (by omega)
  refine ⟨∑ α, Polynomial.monomial α.1 (MvPolynomial.monomial (t α) (a α)), fun z => h0 ?_, Polynomial.natDegree_sum_le_of_forall_le _ _
    fun α _ => (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 α.1.2), fun x m u => ?_⟩
  · have := congrArg (fun P => (P.coeff α₀.1).coeff (t α₀)) z
    simp only [Polynomial.finset_sum_coeff, MvPolynomial.coeff_sum] at this
    rw [Finset.sum_eq_single α₀ (fun α _ n => ?_) (by simp)] at this
    · simpa using this
    rw [Polynomial.coeff_monomial]
    split_ifs with q
    · exact (MvPolynomial.coeff_monomial _ _ _).trans (if_neg fun r => n (Prod.ext (Fin.ext q) (funext fun i =>
        Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective r) i.succ))))
    · rfl
  · have := congrFun ha ⟨x, m⟩
    rw [Finset.sum_apply] at this
    rw [Polynomial.eval₂_finset_sum, ← mul_zero (u ^ ((c + v426578 D) * δ)), ← show _ = (0 : ℂ) from this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Polynomial.eval₂_monomial, w406886.w145791 (hm α _), ← w684822 α, Pi.smul_apply, smul_eq_mul, MvPolynomial.eval_monomial,
      MvPolynomial.eval_monomial]
    ring

section
variable {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra (w119390 D) B] [IsScalarTower ℂ (w119390 D) B] [Algebra.IsIntegral (w119390 D) B]
  [FaithfulSMul (w119390 D) B] {ev : D.X → ℂ → B →ₐ[ℂ] ℂ} (e1 : ∀ a b, (∀ x t, ev x t a = ev x t b) → a = b)
  (e2 : ∀ Q x t, ev x t (algebraMap (w119390 D) B Q) = eval (t ^ w • s x) Q) (w579066 : 0 < w)
  (w694113 : ∀ k f, w380327 D Γ 1 k f → ∃ b, ∀ x t, ev x t b = t ^ k * f x) (l : w816164 D Γ Y)
include e2 in
theorem w750584 {b : B} (h : ∀ x t, ev x t b = t ^ (w * k) * f x) (P : Polynomial (w119390 D)) (x : D.X) (t : ℂ) :
    ev x t (Polynomial.aeval b P) = P.eval₂ (eval (t ^ w • s x)) ((t ^ w) ^ k * f x) :=
  (Polynomial.hom_eval₂ P _ (ev x t).toRingHom _).trans (congrArg₂ P.eval₂ (RingHom.ext fun Q => e2 Q x t) (pow_mul t w k ▸ h x t))
include e1 e2 w579066 w694113 l
theorem v892529 (w022695 : ∀ y ∈ D.X, ∃ f, D.w387038 3 (w * c) f ∧ f y = 1 ∧ ∀ x ∈ D.X, w810138.w478944 (s x) (s y) → f x = 0 ∨ ∃ γ ∈ D.w499190 3, x = v089970 γ y)
    (re : ∀ f, D.w387038 3 (w * c) f → ∃ P : Polynomial (w119390 D), P ≠ 0 ∧ P.natDegree ≤ δ ∧
      ∀ x ∈ D.X, ∀ u : ℂ, P.eval₂ (eval (u • s x)) (u ^ c * f x) = 0) (v : Fin (v426578 D + 1) → ℂ) (T : Finset ℂ) (x : ℂ → D.X) (u : ℂ → ℂ)
    (h : ∀ a ∈ T, u a ≠ 0 ∧ v = u a • s (x a) ∧ ∀ b ∈ T, ∀ γ ∈ D.w499190 3, (x b).1 = v089970 γ (x a) → b = a) : T.card ≤ δ := by
  classical
  choose F f1 f2 w207706 using fun a : T => w022695 _ (x a).2
  have o := w484330.1 (w724403 (fun a => w430874 le_rfl (f1 a)) fun a => a / u a ^ c)
  obtain ⟨b, hb⟩ := w694113 _ _ (w430874 l.1 o)
  obtain ⟨P, p0, p1, p2⟩ := re _ o
  have i := Algebra.IsIntegral.isIntegral (R := (w119390 D)) b
  refine (Finset.card_le_card (t := ((minpoly (w119390 D) b).map (eval v)).roots.toFinset) fun a m => Multiset.mem_toFinset.2
    ((Polynomial.mem_roots ((minpoly.monic i).map _).ne_zero).2 ?_)).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans ((Polynomial.natDegree_le_of_dvd
        (minpoly.isIntegrallyClosed_dvd i (e1 _ _ fun y t =>
          (w750584 (f := fun x => ∑ a : T, a / u a ^ c * F a x) e2 hb P y t).trans ((p2 _ y.2 _).trans (map_zero _).symm))) p0).trans p1))))
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (u a) w579066
  have := w750584 (f := fun x => ∑ a : T, a / u a ^ c * F a x) e2 hb (minpoly (w119390 D) b) (x a) t
  rw [minpoly.aeval, map_zero, ht, ← (h a m).2.1, Finset.sum_eq_single ⟨a, m⟩ (fun a' _ n => mul_eq_zero_of_right _
    ((w207706 a' _ (x a).2 ⟨(u a')⁻¹ * u a, mul_ne_zero (inv_ne_zero (h _ a'.2).1) (h a m).1, by
      rw [mul_smul, ← (h a m).2.1, (h _ a'.2).2.1, inv_smul_smul₀ (h _ a'.2).1]⟩).resolve_right fun ⟨γ, i, q⟩ =>
        n (Subtype.ext ((h _ a'.2).2.2 a m γ i q).symm))) (by simp), f2 ⟨a, m⟩, mul_one, mul_div_cancel₀ _ (pow_ne_zero _ (h a m).1)] at this
  exact (Polynomial.eval_map _ _).trans this.symm
theorem w319861 (lv : F.w249175) (cn : w731612) (w130284 : v783488.w832119) (w925231 : w006228) (w419095 : w624951.w190434) (fs : ∀ i, D.w387038 3 w (s · i))
    (fb : ∀ v (T : Finset ℂ) (x : ℂ → D.X) (u : ℂ → ℂ), (∀ a ∈ T, u a ≠ 0 ∧ v = u a • s (x a) ∧
      ∀ b ∈ T, ∀ γ ∈ D.w499190 3, (x b).1 = v089970 γ (x a) → b = a) → T.card ≤ δ) (a : w380327 D Γ 1 (w * k) f) {b : B}
    (hb : ∀ x t, ev x t b = t ^ (w * k) * f x) : (minpoly (w119390 D) b).natDegree ≤ Y * δ := by
  classical
  obtain ⟨r, θ, 𝒯, bs⟩ := w925231 D 3 three_pos dvd_rfl
  obtain ⟨k₀, wt⟩ : ∃ k, v568754.w654877 D 3 θ k := bs.full
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero wt.1.ne'
  choose Θ hΘ using fun i => w694113 _ _ (w430874 l.1 (w854350 wt i))
  have w872913 : ∀ Q x t, ev x t (aeval Θ Q) = eval (t ^ (k₀ + 1) • θ x) Q := fun Q x t =>
    (w191094 (ev x t) _ Q).trans (congrArg (eval · Q) (funext fun i => hΘ _ _ _))
  obtain ⟨Δ, d1, d2, d3⟩ := w750787 l.2.1
  have a' : w380327 D Γ 1 ((k₀ + 1) * (w * k)) fun x => f x * s x 0 ^ (k₀ * k) := by
    rw [show (k₀ + 1) * (w * k) = w * k + k₀ * k * w by ring]; exact w370546 a (w637111 (w430874 l.1 (fs 0)) _)
  obtain ⟨p, -, -, p1, p2⟩ := w419095 D 3 _ (w * k) _ θ (Δ.image fun β => D.X.restrict (w964983.v276258 D β ((k₀ + 1) * (w * k))
    fun x => f x * s x 0 ^ (k₀ * k))) wt (Finset.forall_mem_image.2 fun β q => ⟨_, ((w042690 cn w130284 lv D).2.2 β _ _
      (v783488.w851393.w206181 (d2 β q))).1 (w484330.1 a').1, rfl, fun γ i => let ⟨β', q', r⟩ := d3 _ (mul_mem (d2 β q) i)
        Finset.mem_image.2 ⟨β', q', funext fun x => ((w240050.K.w056069 cn β i x.2).trans (w007183 cn l.1 a' (d2 _ q') r x.2)).symm⟩⟩)
  replace p1 := w443571 (P := p) fun m => mul_comm (w * k) _ ▸ p1 m
  have w042049 : p.eval₂ (aeval Θ).toRingHom (b * algebraMap (w119390 D) B (.X 0) ^ (k₀ * k)) = 0 := e1 _ _ fun x t => by
    obtain ⟨β, q, r⟩ := d3 1 (one_mem _)
    refine (Polynomial.hom_eval₂ p _ (ev x t).toRingHom _).trans (Eq.trans (congrArg₂ p.eval₂ (RingHom.ext fun Q => w872913 Q x t)
      ((map_mul (ev x t) _ _).trans ?_)) ((p1 (t ^ (k₀ + 1)) (f x * s x 0 ^ (k₀ * k)) _).trans ((mul_eq_zero_of_right _ ((p2 x _).trans
        (Finset.prod_eq_zero (Finset.mem_image_of_mem _ q) (sub_eq_zero.2 (Eq.trans ?_ (w007183 cn l.1 a' (d2 β q) r x.2)))))).trans
          (map_zero _).symm)))
    · rw [map_pow, hb, e2, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul]; ring
    · rw [w964983.v276258, v834731, show v930430 D 1 = 1 from w533388, w827375 cn x.2, one_pow, div_one]
  choose Q w087246 w105579 using fun i => (wt.2 w fun x => s x 0 ^ k₀ * s x i).1 (by rw [add_one_mul]; exact w186267 (w233756 (fs 0) _) (fs i))
  have w358612 : ∀ i, algebraMap (w119390 D) B (.X 0 ^ k₀ * .X i) = aeval Θ (Q i) := fun i => e1 _ _ fun x t => by
    rw [e2, w872913, w406886.w145791 (w087246 i), ← w105579 i x x.2]; simp; ring
  obtain ⟨T, hT, t0⟩ := bs.model.w344779 _ w350410
  obtain ⟨i₀, i0⟩ := Function.ne_iff.1 (bs.model.ne _ w350410)
  obtain ⟨v, S, s1, s2⟩ := w372124 (e := v426578 D) b (h := algebraMap (w119390 D) B (.X 0) * aeval Θ (.X i₀ * ∏ i ∈ T, .X i)) (mul_ne_zero
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 (MvPolynomial.X_ne_zero 0)) fun z => mul_ne_zero i0 t0 (by
      have := w872913 (.X i₀ * ∏ i ∈ T, .X i) ⟨_, w350410⟩ 1
      rw [z, map_zero] at this
      simpa using this.symm))
  have key : ∀ a ∈ S, ∃ (x : D.X) (u : ℂ), v 0 ≠ 0 ∧ v = u • s x ∧ ∃ γ ∈ D.w499190 3, a = u ^ k * w964983.v276258 D γ (w * k) f x := fun a m => by
    obtain ⟨ψ, n, rfl, c⟩ := s2 a m
    simp only [map_mul, map_prod, MvPolynomial.aeval_X, c, MvPolynomial.eval_X, mul_ne_zero_iff] at n
    obtain ⟨x, m, μ, -, e⟩ := bs.model.image (fun i => ψ (Θ i)) (fun z => n.2.1 (congrFun z i₀)) ⟨T, hT, n.2.2⟩ fun j P q z =>
      (w191094 ψ Θ P).symm.trans (by
        rw [e1 (aeval Θ P) 0 fun x t => by rw [w872913, w406886.w145791 q, z x x.2, mul_zero, map_zero], map_zero])
    have w208323 : ∀ P, ψ (aeval Θ P) = eval (μ • θ x) P := fun P => (w191094 ψ Θ P).trans (congrArg (eval · P) e)
    have n0 := n.1
    have w070244 : ∀ i, v 0 ^ k₀ * v i = μ ^ w * (s x 0 ^ k₀ * s x i) := fun i => by
      have := congrArg ψ (w358612 i)
      rw [c, w208323, w406886.w145791 (w087246 i), ← w105579 i x m] at this
      simpa using this
    have w310890 : μ ^ w ≠ 0 := left_ne_zero_of_mul ((w070244 0).symm.trans_ne (mul_ne_zero (pow_ne_zero _ n0) n0))
    have := (Polynomial.hom_eval₂ p _ ψ.toRingHom _).symm.trans ((congrArg ψ w042049).trans (map_zero ψ))
    rw [show ψ.toRingHom.comp (aeval Θ).toRingHom = eval (μ • θ x) from RingHom.ext w208323, show ψ.toRingHom _ =
      μ ^ (w * k) * (ψ b * v 0 ^ (k₀ * k) / μ ^ (w * k)) from (map_mul ψ _ _).trans (by
        rw [map_pow, c, MvPolynomial.eval_X, mul_div_cancel₀ _ (pow_mul μ w k ▸ pow_ne_zero _ w310890)]), p1, p2 ⟨x, m⟩,
      mul_comm p.natDegree, mul_assoc, pow_mul, mul_eq_zero_iff_left (pow_ne_zero _ w310890), Finset.prod_eq_zero_iff] at this
    obtain ⟨_, q', z⟩ := this
    obtain ⟨β, q, rfl⟩ := Finset.mem_image.1 q'
    have j := (w733844 cn (v783488.w851393.w206181 (d2 β q)) m).1
    refine ⟨⟨x, m⟩, μ ^ w * s x 0 ^ k₀ / v 0 ^ k₀, n0, funext fun i => ?_, β, d2 β q, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_assoc, ← w070244, mul_div_cancel_left₀ _ (pow_ne_zero _ n0)]
    · replace z : _ = f (v089970 β x) * s (v089970 β x) 0 ^ (k₀ * k) / D.w825404 (v930430 D β) x ^ ((k₀ + 1) * (w * k)) := sub_eq_zero.1 z
      rw [show s (v089970 β x) 0 = D.w825404 (v930430 D β) x ^ w * s x 0 from (fs 0).2 β (d2 β q) x m,
        pow_mul μ, div_eq_iff (pow_ne_zero _ w310890), ← eq_div_iff (pow_ne_zero _ n0)] at z
      change _ = _ * (f (v089970 β x) / D.w825404 (v930430 D β) x ^ (w * k))
      rw [z, div_pow]
      field_simp
      ring
  haveI : Nonempty D.X := ⟨⟨_, w350410⟩⟩
  choose! x u v0 w573381 γ g1 g2 using key
  have w354858 : ∀ y y', w059429 (D.w499190 3) {y'} = w059429 (D.w499190 3) {y} → ∃ γ ∈ D.w499190 3, y' = v089970 γ y := fun y y' q =>
    let ⟨γ, i, _, r, q⟩ := q.le (v286093.w828154 _ _ rfl); ⟨γ, i, r ▸ q⟩
  obtain ⟨T', t1, t2, w823203⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := fun a => w059429 (D.w499190 3) {(x a).1}) (S : Set ℂ)
    (S.image fun a => w059429 (D.w499190 3) {(x a).1}) (by simp [Set.SurjOn])
  rw [← s1]
  refine (Finset.card_le_mul_card_image (f := fun a => w059429 (D.w499190 3) {(x a).1}) S Y (Finset.forall_mem_image.2 fun a₀ m₀ =>
    (Finset.card_le_card (t := Δ.image fun β => u a₀ ^ k * w964983.v276258 D β (w * k) f (x a₀)) fun a₁ q => ?_).trans
      (Finset.card_image_le.trans (d1.trans l.2.2)))).trans (Nat.mul_le_mul_left _ (w823203 ▸ Finset.card_image_le.trans
        (fb v T' x u fun a m => ⟨fun z => v0 a (t1 m) (by rw [w573381 a (t1 m), z, zero_smul]; rfl), w573381 a (t1 m), fun b m' β i q =>
          t2 m' m (Set.ext fun y => ⟨?_, ?_⟩)⟩)))
  · obtain ⟨m₁, q⟩ := Finset.mem_filter.1 q
    obtain ⟨β, i, e⟩ := w354858 _ _ q
    obtain ⟨β', q', r⟩ := d3 _ (mul_mem (g1 a₁ m₁) i)
    have j := (w733844 cn (v783488.w851393.w206181 i) (x a₀).2).1
    have h1 : v 0 = u a₀ * s (x a₀) 0 := congrFun (w573381 a₀ m₀) 0
    have h2 : v 0 = u a₁ * s (x a₁) 0 := congrFun (w573381 a₁ m₁) 0
    rw [e, show s (v089970 β (x a₀)) 0 = D.w825404 (v930430 D β) (x a₀) ^ w * s (x a₀) 0 from (fs 0).2 β i _ (x a₀).2, ← mul_assoc] at h2
    refine Finset.mem_image.2 ⟨β', q', Eq.trans ?_ (g2 a₁ m₁).symm⟩
    rw [← w007183 cn l.1 a (d2 _ q') r (x a₀).2, ← w240050.K.w056069 cn _ i (x a₀).2, w964983.v276258, ← e,
      mul_right_cancel₀ (right_ne_zero_of_mul (h1.symm.trans_ne (v0 a₀ m₀))) (h1.symm.trans h2)]
    field_simp
    ring
  · rintro ⟨β', i', _, rfl, rfl⟩
    exact ⟨_, mul_mem i' i, _, rfl, by rw [q, w963817]⟩
  · rintro ⟨β', i', _, rfl, rfl⟩
    exact ⟨_, mul_mem i' (inv_mem i), _, rfl, by rw [q, ← w963817, inv_mul_cancel_right]⟩
end

theorem dim (lv : F.w249175) (w924829 : F.w311857) (cn : w731612) (w130284 : v783488.w832119) (w419095 : w624951.w190434) (w925231 : w006228) (bp : w412839) (fs : w569026.w219593) (w022695 : w078078)
    (d0 : w683901) (h0 : E.v019152) : w711017 := by
  intro D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := w022695 n
  obtain ⟨c₃, H₃⟩ := d0 D₀ s₀ n
  obtain ⟨e, he⟩ : w497977 fun W => W ^ c₃ * ((W + 3) ^ c₁ * (c₂ + n) + 1) ^ (2 * n + 1) := by pb
  refine ⟨e, fun D ι X Γ Y k j f w233073 hn w910061 l a li => ?_⟩
  obtain ⟨w, r, w579066, w247127, z, f₁, b₁⟩ := H₁ D X hn w233073 w910061.2.2.2.2.1 3 three_pos dvd_rfl
  obtain ⟨s, s1, s2, w624511, w886459⟩ := w234021 lv fs three_pos dvd_rfl w579066 f₁ b₁
  obtain ⟨B, _, _, _, _, _, _, _, ev, e1, e2, w694113⟩ := w318689 w924829 w579066 (fun i => (s1 i).1) s2
  replace w694113 := fun k f (q : w380327 D Γ 1 k f) => w694113 k f (w484330.1 q).1 (w624511 Γ Y k _ l (w637111 q w))
  have dg := fun f => @w319861 D w k _ Y s f Γ B _ _ _ _ _ _ _ ev e1 e2 w579066 w694113 l lv cn w130284 w925231 w419095 s1 (v892529 e1 e2 w579066 w694113 l (c := c₂) (fun y m =>
    (H₂ D X hn w233073 w910061.2.2.2.2.1 3 w s three_pos dvd_rfl w579066 s1 (fun k f => w886459 3 k f three_pos) _ (mul_comm _ _).le y m _
      ((w902096 D).one_mem).1).imp fun _ q => ⟨q.1, q.2.2.1, q.2.2.2.2⟩) fun _ => w780255 s1 (fun k j f => H₃ D ι X k j f w233073 hn w910061) rfl)
  have en : v426578 D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  rcases j.eq_zero_or_pos with rfl | w271445
  · exact Nat.zero_le _
  have a' : ∀ i, w380327 D Γ 1 (w * k) fun x => f i x * f ⟨0, w271445⟩ x ^ (w - 1) := fun i => by
    rw [w766485 w579066]; exact w370546 (a i) (w637111 (a _) _)
  choose b hb using fun i => w694113 _ _ (a' i)
  have w779527 : ∀ (u : Fin j → ℂ) x t, ev x t (∑ i, u i • b i) = t ^ (w * k) * ∑ i, u i * (f i x * f ⟨0, w271445⟩ x ^ (w - 1)) := fun u x t => by
    simp only [map_sum, map_smul, hb, smul_eq_mul, Finset.mul_sum, mul_left_comm (u _)]
  refine (w768924 h0 (x := b) (k := k) (Fintype.linearIndependent_iff.2 fun u q => Fintype.linearIndependent_iff.1 li u (funext fun x =>
    (Finset.sum_apply _ _ _).trans ((w403806 w924829 _ (w484330.1 (w724403 a u)).1 _ (w484330.1 (w637111 (a ⟨0, w271445⟩) (w - 1))).1 fun y m => by
      simpa [q, Finset.sum_mul, mul_assoc] using (w779527 u ⟨y, m⟩ 1).symm).resolve_right (fun z => li.ne_zero ⟨0, w271445⟩
        (funext fun y => pow_eq_zero_iff'.1 (z _ y.2) |>.1)) _ x.2))) fun u => ⟨?_, dg _ (w724403 a' u) (w779527 u)⟩).trans
    (Nat.mul_le_mul_right _ ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul (w247127.trans_eq (by ring)) (by omega))) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))) (he (X + 2) (by omega))))))
  obtain ⟨P, p1, p2, w042049⟩ := w624511 Γ Y k _ l (w724403 a' u)
  have := e1 _ 0 fun x t => (w750584 (f := fun x => ∑ i, u i * (f i x * f ⟨0, w271445⟩ x ^ (w - 1))) e2 (w779527 u) P x t).trans
    ((w443571 (fun m => (p2 m).1) _ _ _).trans
    ((mul_eq_zero_of_right _ (w042049 x x.2)).trans (map_zero _).symm))
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul, add_comm,
    Finset.sum_range] at this
  exact ⟨_, fun i => P.coeff i, fun i => mul_comm k _ ▸ (p2 i).1, this⟩

end w581521.w926680.J
