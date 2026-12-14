import P.M55008

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w243304.P
open MvPowerSeries w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 w581521.v169275 w581521.v169275.P w581521.v974137.T
variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : w529675 m} {τ : w213904 T}
variable {s : ℂˣ} {g : T.G} {Φ : w509195 T}

theorem w444376 (G : w161820 m V p) : V.valuation p < 1 := let ⟨_, _, _, _, _, h⟩ := G; h.w420516.1
theorem w425797 (b : w497977 s g Φ) (γ : T.G) (f : T.R) : T.ρ γ (Φ f) = Φ (T.ρ (g * γ * g⁻¹) f) := w652441 fun y => by
  rw [w001073, b, b, w001073, T.w067924]; simp [mul_smul]
theorem w995280 (b : w497977 s g Φ) {f : T.R} (h : f ∈ T.v062926 A) : Φ f ∈ T.v062926 (w391106 g A) := fun γ r => (w425797 b γ f).trans (congrArg Φ (h _ r))
theorem w765984 (b : w497977 s g Φ) {j : ℕ} {f : T.R} (h : T.v593690 j f) : T.v593690 j (Φ f) := fun t y => by
  simp only [b _ f, T.w067924, smul_smul, mul_comm s t]; simpa only [smul_smul] using h t (s • g • y)
theorem w170906 (o : A ∈ T.Op) (g : T.G) : w391106 g A ∈ T.Op := (T.up _ ((T.up A o).2.2 g⁻¹)).1 _ (by
  rintro _ ⟨a, r, rfl⟩; simpa [mul_assoc] using r)
theorem w731500 (x : T.X) (o : A ∈ T.Op) (le : A ≤ m.Γ) (a : g ∈ m.Γ) (h : ∀ f ∈ T.v062926 A, T.ρ g f = f) : g ∈ A :=
  m.w952731 (x := x) o le a fun f r => by rw [← T.w231077 g f x, h f r]
theorem v588094 {H : Subgroup T.G} (le : H ≤ m.Γ) (o : A ∈ T.Op) : ∃ (ι : Type) (_ : Fintype ι) (γ : ι → T.G), (∀ i, γ i ∈ H) ∧
    (∃ i, γ i ∈ A) ∧ ∀ f ∈ T.v062926 A, (∀ h ∈ H, ∃ i, T.ρ h f = T.ρ (γ i) f) ∧ ∑ i, T.ρ (γ i) f ∈ T.v062926 H ∧
      ∏ i, T.ρ (γ i) f ∈ T.v062926 H := by
  haveI : (A.subgroupOf H).FiniteIndex := ⟨mt (Subgroup.relIndex_eq_zero_of_le_right le) (m.op.2 A o)⟩
  haveI := Fintype.ofFinite (H ⧸ A.subgroupOf H)
  refine ⟨H ⧸ A.subgroupOf H, inferInstance, fun q => q.out, fun q => q.out.2, ⟨(1 : H), ?_⟩, fun f r => ?_⟩
  · obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf H) 1
    simp only [e, one_mul]; exact t.2
  have k : ∀ h : H, T.ρ (h : H ⧸ A.subgroupOf H).out f = T.ρ h f := fun h => by
    obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf H) h
    rw [e]; exact (w735624 _ _ _).trans (congrArg _ (r _ t.2))
  have k' : ∀ (h : H) (q : H ⧸ A.subgroupOf H), T.ρ h (T.ρ q.out f) = T.ρ (MulAction.toPerm h q).out f := fun h q => by
    rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out, k]; exact (w735624 _ _ f).symm
  exact ⟨fun h a => ⟨_, (k ⟨h, a⟩).symm⟩, fun h a => (map_sum _ _ _).trans (Fintype.sum_equiv _ _ _ (k' ⟨h, a⟩)),
    fun h a => (map_prod _ _ _).trans (Fintype.prod_equiv _ _ _ (k' ⟨h, a⟩))⟩
theorem w828618 : w051211 := by
  rintro T m V p ⟨-, _, _, _, -, h⟩ w u A o y t
  obtain ⟨B, i, l⟩ := m.w502688 o
  obtain ⟨ι, _, a, a1, ⟨i₀, a2⟩, a3⟩ := v588094 (m := m) le_rfl l.op
  obtain ⟨q, _, e⟩ := u.w481399 B
  choose R w588463 w678882 using fun j => w578265 (A := B) (t.smul (inv_mem (a1 j))).1
  obtain ⟨j, -, r⟩ := (Ideal.subset_union_prime (s := Finset.univ) (f := R) i₀ i₀ (fun i _ _ _ => w588463 i) (I := q)).1 fun b hb => by
    have n := (e (∏ i, ⟨_, l.w006465 V (a1 i) b.2⟩)).1 (q.mem_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀))
      ((Subtype.ext ((m.w708764.1 b.2).1 _ a2) : ⟨_, l.w006465 V (a1 i₀) b.2⟩ = b).symm ▸ hb))
    rw [SubmonoidClass.coe_finset_prod] at n
    by_contra z
    refine (w992355 t.1 ((u ⟨_, h.v308409 (a3 _ (m.w708764.1 b.2).1).2.2 (m.w708764.1 (prod_mem fun i _ => l.w006465 V (a1 i) b.2)).2⟩).2.1 n)).ne ?_
    rw [map_prod, map_prod]
    exact Finset.prod_eq_one fun i k => (w626910 V (w263381 t.1 (l.w006465 V (a1 i) b.2))).2 fun v =>
      z (Set.mem_biUnion k ((w678882 i b).2 (w001073 (a i) y b.1 ▸ v)))
  exact ⟨_, inv_mem (a1 j), t.smul (inv_mem (a1 j)), fun f k b => (w678882 j _).1 (r ((e ⟨f, w046100 i k⟩).2 b))⟩
def v568754 (m : T.w558391) (E : Set T.R) : Subgroup T.G where
  carrier := {γ | γ ∈ m.Γ ∧ ∀ e ∈ E, T.ρ γ e = e}
  mul_mem' a b := ⟨mul_mem a.1 b.1, fun e r => by rw [w735624, b.2 e r, a.2 e r]⟩
  one_mem' := ⟨one_mem _, fun e _ => by simp⟩
  inv_mem' {γ} a := ⟨inv_mem a.1, fun e r => (T.ρ γ).injective (by rw [v074746, a.2 e r])⟩
theorem w680404 (G : w161820 m V p) (c : w082618 m V x I τ) :
    V.valuation (T.ev x (m.z (I 0) * m.J I)) = 1 ∧ V.valuation (T.ev x (m.z (I 0))) = 1 := by
  obtain ⟨d, -, u⟩ := c.2.1
  have l := fun a h => (V.valuation_le_one_iff _).2 (m.w321603 (K := ⊤) c.1.1 a h)
  rw [v674267, map_mul, map_mul] at u
  have a := eq_one_of_one_le_mul_right (l _ (m.w583846 V d)) (l _ (mul_mem (m.w643224 V _) (v904923 G I))) u.ge
  exact ⟨a, eq_one_of_one_le_mul_left (l _ (m.w643224 V _)) (l _ (v904923 G I)) (by rw [← map_mul, ← map_mul, a])⟩
variable (inj : w256031) (G : w161820 m V p) (c : w082618 m V x I τ)
include inj G c
theorem w263753 {a : T.R} (h : a ∈ m.A V ⊤) : w387077 V (τ a) := ((inj T m V p G x).2 I τ c ⟨a, h⟩).1
theorem w547944 {f : T.R} (h : τ f = 0) : f = 0 := by
  obtain ⟨w, u, k⟩ := w430715 inj T m V p G x I τ c
  obtain ⟨-, _, _, _, -, w113447⟩ := G
  obtain ⟨a, e⟩ := w113447.val u (T.ι f)
  obtain rfl | a0 := eq_or_ne a 0
  · exact (map_eq_zero_iff _ w644635).1 (by simpa using e)
  have z : τ (algebraMap w340002 _ a⁻¹ * f) = 0 := by rw [map_mul, h, mul_zero]
  have := (k _ (by rw [z]; exact fun _ => zero_mem _)).2.2 (by rw [z]; exact fun _ => by simp)
  rw [map_mul, map_mul, e, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel₀ a0, map_one, map_one, map_one] at this
  exact absurd this (lt_irrefl _)
theorem w587821 (r : m.v542217 w340002 x) {E : Set T.R} (fin : E.Finite) (hE : ∀ e ∈ E, w387077 V (τ e)) {f : T.R} (h : f ∈ T.v062926 (v568754 m E))
    (i : IsIntegral (m.A V ⊤) f) : w387077 V (τ f) := by
  let S := (w738679 V _).comap (τ : T.R →+* v071449 T ℂ)
  have pS : ∀ n : ℕ, (p : T.R) ^ n ∈ S := fun n => pow_mem (natCast_mem S p) n
  have k : ∀ y ∈ Subring.closure (T.ι '' ((T.w220534 ⊤ ⊤ : Set T.R) ∪ (.range m.z ∪ E))), ∃ (n : ℕ) (a : T.R), p ^ n * a ∈ S ∧ T.ι a = y :=
    fun y t => Subring.closure_induction (by
      rintro _ ⟨_, ⟨a, -, rfl⟩ | ⟨j, rfl⟩ | t, rfl⟩
      · obtain ⟨n, q⟩ := w870250 V G.1 (w444376 G) (mem_algebraicClosure_iff.1 a.2)
        exact ⟨n, _, w973564.2 (w263753 inj G c (by simpa using m.w320738 (c := p ^ n * a) (by simpa using q))), rfl⟩
      · exact ⟨0, _, mul_mem (pS 0) (w973564.2 (w263753 inj G c (m.w643224 V j))), rfl⟩
      · exact ⟨0, _, mul_mem (pS 0) (w973564.2 (hE _ t)), rfl⟩) ⟨0, 0, by simp, map_zero _⟩ ⟨0, 1, by simp, map_one _⟩ (by
      rintro _ _ - - ⟨n, a, u, rfl⟩ ⟨n', a', u', rfl⟩
      exact ⟨n + n', a + a', by convert add_mem (mul_mem (pS n') u) (mul_mem (pS n) u') using 1; ring, map_add _ _ _⟩) (by
      rintro _ - ⟨n, a, u, rfl⟩
      exact ⟨n, -a, by simpa using u, map_neg _ _⟩) (by
      rintro _ _ - - ⟨n, a, u, rfl⟩ ⟨n', a', u', rfl⟩
      exact ⟨n + n', a * a', by convert mul_mem u u' using 1; ring, map_mul _ _ _⟩) t
  obtain ⟨y, hy, y', hy', e⟩ := Subfield.mem_closure_iff.1 (w433644 T m E f fin fun γ a b => h γ ⟨a, b⟩)
  obtain ⟨n, a, u, rfl⟩ := k y hy
  obtain ⟨n', b, u', rfl⟩ := k y' hy'
  obtain rfl | w277002 := eq_or_ne b 0
  · rw [map_zero, div_zero] at e
    rw [(map_eq_zero_iff _ w644635).1 e.symm, map_zero]; exact fun _ => zero_mem _
  obtain rfl : a = f * b := w644635 (by rw [map_mul, ← e, div_mul_cancel₀ _ ((map_ne_zero_iff _ w644635).2 w277002)])
  obtain ⟨Q, w828684, w413276, w565278⟩ : ∃ Q, Q ≠ 0 ∧ Q ∈ S ∧ Q * f ∈ S := ⟨p ^ n * (p ^ n' * b), by simp [G.1.ne_zero, w277002], mul_mem (pS n) u',
    by convert mul_mem (pS n') u using 1; ring⟩
  obtain ⟨P, w047994, w260135⟩ := i
  refine w261105 V _ _ (τ (Q ^ P.natDegree)) (fun z => pow_ne_zero _ w828684 (w547944 inj G c z)) (fun a => ⟨w272340 G c r _ a, w272340 G c r _ a⟩)
    fun n => w973564.1 ?_
  rw [← map_pow, ← map_mul]
  change _ * _ ∈ S
  rw [← Polynomial.aeval_X_pow (R := m.A V ⊤) (x := f), ← Polynomial.aeval_modByMonic_eq_self_of_root (q := P) w260135,
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ w047994)), Finset.mul_sum]
  refine sum_mem fun j t => ?_
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_lt_succ (Finset.mem_range.1 t))
  rw [Algebra.smul_def, mul_left_comm, e, pow_add, mul_assoc, ← mul_pow]
  exact mul_mem (w973564.2 (w263753 inj G c (Subtype.property _))) (mul_mem (pow_mem w413276 _) (pow_mem w565278 _))
omit inj G c
def w183923 (n : ℕ) : Fin (n + 1) → MvPowerSeries (Fin n) ℂ := Fin.cons 0 MvPowerSeries.X
theorem w134382 (n : ℕ) : ∀ b, constantCoeff (w183923 n b) = 0 := Fin.cases (map_zero _) fun _ => constantCoeff_X _
theorem w403276 (n : ℕ) : ∀ b, w183923 n b ∈ (map (w215264 V)).range := Fin.cases (zero_mem _) fun b => ⟨.X b, map_X _ _⟩
def w582664 {σ σ' : Type} [Finite σ] {a : σ → MvPowerSeries σ' ℂ} (z : ∀ b, constantCoeff (a b) = 0) (τ : T.R →ₐ[w340002] MvPowerSeries σ ℂ) :
    T.R →ₐ[w340002] MvPowerSeries σ' ℂ := ((substAlgHom (hasSubst_of_constantCoeff_zero z)).restrictScalars w340002).comp τ
section
variable {σ σ' : Type} [Finite σ] {a : σ → MvPowerSeries σ' ℂ} (z : ∀ b, constantCoeff (a b) = 0) (τ : T.R →ₐ[w340002] MvPowerSeries σ ℂ)
theorem w555267 (f : T.R) : w582664 z τ f = subst a (τ f) := substAlgHom_apply (hasSubst_of_constantCoeff_zero z) (τ f)
theorem w254760 {f : T.R} {y : ℂ} {F} (h : τ f = C y + F) : w582664 z τ f = C y + subst a F := by
  rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero z)]
  exact (congrArg (substAlgHom (R := ℂ) (hasSubst_of_constantCoeff_zero z)) h).trans ((map_add _ _ _).trans (congrArg (· + _)
    ((substAlgHom (R := ℂ) (hasSubst_of_constantCoeff_zero z)).commutes y)))
theorem w062850 (f : T.R) : constantCoeff (w582664 z τ f) = constantCoeff (τ f) := by
  rw [w254760 z τ (add_sub_cancel (C (constantCoeff (τ f))) _).symm, map_add, constantCoeff_C,
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero z) z (by simp), add_zero]
theorem w343631 {f : T.R} {y : ℂ} {b} (h : τ f = C y + .X b) : w582664 z τ f = C y + a b := by
  rw [w254760 z τ h, subst_X (hasSubst_of_constantCoeff_zero z)]
end
abbrev v276258 (τ : w213904 T) := w582664 (w134382 T.n) τ
theorem w655796 (t : w268332 m x I τ) : T.w169058 x (m.z (I 0)) (fun b => m.z (I b.succ)) (v276258 τ) :=
  ⟨fun f => (w062850 _ _ f).trans (t.1 f), (w343631 _ _ (t.2 0)).trans (add_zero _), fun b => w343631 _ _ (t.2 b.succ)⟩
theorem w773644 (G : w161820 m V p) (c : w082618 m V x I τ) (r : m.v542217 w340002 x) {f : T.R} (h : w387077 V (τ f)) : v276258 τ f ∈ (map (w215264 V)).range :=
  w555267 _ τ f ▸ w218813 w744416 (w134382 _) (w403276 _) (w228450.2 ⟨h, w272340 G c r f⟩)
theorem w259918 (G : w161820 m V p) (c : w082618 m V x I τ) (r : m.v542217 w340002 x) (f : T.R) (a) : coeff a (v276258 τ f) ∈ w340002 := by
  have k : ∀ {σ : Type} {F : MvPowerSeries σ ℂ}, F ∈ (map (algebraMap w340002 ℂ)).range ↔ ∀ a, coeff a F ∈ w340002 :=
    w672670.trans (forall_congr' fun _ => ⟨fun ⟨y, e⟩ => e ▸ y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩)
  exact k.1 (w555267 _ τ f ▸ w218813 Subtype.val_injective (w134382 _) (fun b => k.2 (w228450.1 (w403276 (V := V) _ b)).2)
    (k.2 (w272340 G c r f))) a
theorem w591269 (pu : w552517) (G : w161820 m V p) (c : w082618 m V x I τ) (r : m.v542217 w340002 x) (l : v080436 m A) (h : ∀ f ∈ m.B V A, w387077 V (v276258 τ f)) :
    m.w862183 V A := let ⟨hp, K, π, s, d, w113447⟩ := G
  pu T m V K π s p hp d w113447 A l.1 l.2.1 l.2.2 (.inr ⟨x, I, v276258 τ, c.1, r, (w680404 ⟨hp, K, π, s, d, w113447⟩ c).1, w655796 c.2.2, h⟩)
theorem w970721 (pu : w552517) (inj : w256031) : w251610 := by
  intro T m V p G x I τ c r E h
  obtain ⟨A, l, k⟩ := m.w668241 fun e : E => e.1
  obtain ⟨ι, _, γ, -, -, q⟩ := v588094 (m := m) le_rfl l.op
  let E' := {y | ∃ f ∈ E, ∃ g ∈ m.Γ, y = T.ρ g f}
  have L : v080436 m (v568754 m E') := ⟨(T.up A l.op).1 _ fun a t => ⟨l.le t, by
      rintro _ ⟨f, u, g, v, rfl⟩; exact (m.w708764.1 (l.w006465 ⊤ v (w480886 (k ⟨f, u⟩)))).1 a t⟩, fun _ a => a.1, ⟨fun a t b => ⟨(b * a * b⁻¹).2, by
      rintro _ ⟨f, u, g, v, rfl⟩
      change T.ρ (b.1 * a.1 * b.1⁻¹) _ = _
      rw [w735624, w735624, show T.ρ a.1 (T.ρ b.1⁻¹ (T.ρ g f)) = _ from t.2 _ ⟨f, u, _, mul_mem (inv_mem b.2) v, (w735624 _ _ _).symm⟩, v074746]⟩⟩⟩
  refine ⟨_, L, w591269 pu G c r L fun f t => (w228450.1 (w773644 G c r (w587821 inj G c r ((Set.finite_range fun i : ι × E =>
    T.ρ (γ i.1) i.2.1).subset ?_) ?_ (m.w708764.1 t).1 (m.w708764.1 t).2))).1, fun f u a t => t.2 f ⟨f, u, 1, one_mem _, by simp⟩⟩ <;>
    rintro _ ⟨f, u, g, v, rfl⟩
  exacts [let ⟨i, e⟩ := (q f (k ⟨f, u⟩)).1 g v; ⟨(i, ⟨f, u⟩), e.symm⟩, h f u g v]
theorem v951689 (G : w161820 m V p) (c : w082618 m V x I τ) (r : m.v542217 w340002 x) (fx : ∀ f, T.ev x (Φ f) = T.ev x f) (h : ∀ i, w387077 V (τ (Φ (m.z i)))) :
    ∃ (φ : Fin T.n → MvPowerSeries (Fin T.n) ℂ) (u u' : MvPowerSeries (Fin T.n) ℂ), (∀ b, constantCoeff (φ b) = 0 ∧ φ b ∈ (map (w215264 V)).range) ∧
      u ∈ (map (w215264 V)).range ∧ u' ∈ (map (w215264 V)).range ∧ u * u' = 1 ∧ constantCoeff u = 1 ∧
      (∀ j f, T.v593690 j f → v276258 τ (Φ f) * u ^ j = subst φ (v276258 τ f)) ∧ v276258 τ (Φ (m.z (I 0))) * u = C (T.ev x (m.z (I 0))) ∧
      ∀ b, v276258 τ (Φ (m.z (I b.succ))) * u = C (T.ev x (m.z (I b.succ))) + φ b := by
  obtain ⟨t1, t2, w823203⟩ := w655796 c.2.2
  have w752463 : ∀ i, (C (T.ev x (m.z i)) : MvPowerSeries (Fin T.n) ℂ) ∈ (map (w215264 V)).range := fun i => ⟨C ⟨⟨_, r i⟩, c.1.1 i⟩, map_C _ _⟩
  obtain ⟨h', a1, a2⟩ := w354852 (w773644 G c r (h (I 0))) (by rw [t1, fx, (w680404 G c).2])
  obtain ⟨u, w012213⟩ : ∃ u, u = C (T.ev x (m.z (I 0))) * h' := ⟨_, rfl⟩
  have w736026 : u ∈ (map (w215264 V)).range := w012213 ▸ mul_mem (w752463 _) a1
  have u1 : constantCoeff u = 1 := by rw [w012213, map_mul, constantCoeff_C, ← fx, ← t1, ← map_mul, a2, map_one]
  obtain ⟨u', w747348, w583709⟩ := w354852 w736026 (by rw [u1, map_one])
  let σ := (Polynomial.eval₂AlgHom ((v276258 τ).comp (Φ : T.R →ₐ[w340002] T.R)) u fun _ => Commute.all _ _).comp T.w868153
  have s1 : ∀ j f, T.v593690 j f → σ f = v276258 τ (Φ f) * u ^ j := fun j f d =>
    (congrArg (Polynomial.eval₂ _ u) (w929262 d)).trans (Polynomial.eval₂_monomial _ _)
  have s2 : ∀ f, constantCoeff (σ f) = T.ev x f := fun f => by
    rw [w415757 f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [s1 j _ (w279595 f j), map_mul, map_pow, u1, one_pow, mul_one, t1, fx]
  have z : ∀ b : Fin T.n, constantCoeff (σ (m.z (I b.succ)) - C (T.ev x (m.z (I b.succ)))) = 0 := fun b => by simp [s2]
  have e0 : v276258 τ (Φ (m.z (I 0))) * u = C (T.ev x (m.z (I 0))) := by rw [w012213, mul_left_comm, a2, mul_one]
  obtain ⟨d, k, n⟩ := w158240 c
  refine ⟨_, u, u', fun b => ⟨z b, sub_mem (s1 1 _ (m.w617143 _) ▸ mul_mem (w773644 G c r (h _)) (pow_mem w736026 1)) (w752463 _)⟩, w736026, w747348, w583709, u1,
    fun j f t => (s1 j f t).symm.trans ((w520274 G k n σ (w582664 z (v276258 τ)) s2 (fun f => (w062850 _ _ f).trans (t1 f)) (Fin.cases ?_ fun b => ?_) f).trans
      (w555267 _ _ f)), e0, fun b => by rw [add_sub_cancel, s1 1 _ (m.w617143 _), pow_one]⟩
  · rw [s1 1 _ (m.w617143 _), pow_one, e0, w254760 z _ (t2.trans (add_zero _).symm), ← substAlgHom_apply (hasSubst_of_constantCoeff_zero z),
      map_zero, add_zero]
  · rw [w343631 z _ (w823203 b), add_sub_cancel]

end w581521.w243304.P
