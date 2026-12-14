import P.M28074
import P.M88342

set_option autoImplicit false
noncomputable section
namespace w581521.w248003.B
open Matrix NumberField Module L w608183.w123324
open w692049 (w793557 w277309 w962158 v080436)
open E (w870640 w767836 v734540 w722121)
open w209888 hiding v921748 v893965 w565168
open w608183 (Val w779333 v921748 w972854)
open w926680 (w871141)
open Filter Topology
section
variable {n : ℕ} {L : w148367 n} {F : Type} [Field F]
theorem w449865 {W : w427199 n F} {S : Set (w427199 n F)} {𝒜 : Subalgebra F (w427199 n F)} (h : ∀ b ∈ S, ∃ a ∈ 𝒜, SemiconjBy W a b) :
    ∀ x ∈ Algebra.adjoin F S, ∃ a ∈ 𝒜, SemiconjBy W a x := fun x m => by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => exact ⟨_, 𝒜.algebraMap_mem r, (Algebra.commutes r W).symm⟩
  | add _ _ _ _ p q => exact p.elim fun a p => q.elim fun b q => ⟨_, add_mem p.1 q.1, p.2.add_right q.2⟩
  | mul _ _ _ _ p q => exact p.elim fun a p => q.elim fun b q => ⟨_, mul_mem p.1 q.1, p.2.mul_right q.2⟩
theorem w849978 {W A B : w427199 n F} (h : SemiconjBy W A B) (P : Polynomial F) : SemiconjBy W (Polynomial.aeval A P) (Polynomial.aeval B P) := by
  induction P using Polynomial.induction_on' with
  | add _ _ p q => rw [map_add, map_add]; exact p.add_right q
  | monomial k r => rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
                    exact SemiconjBy.mul_right (Algebra.commutes r W).symm (h.pow_right k)
theorem w684524 {g x : w427199 n F} {V : w579530 n F} (h : ∀ a ∈ V, g *ᵥ a ∈ V) (m : x ∈ Algebra.adjoin F {g}) : ∀ a ∈ V, x *ᵥ a ∈ V := by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact m ▸ h
  | algebraMap r => exact fun a p => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem r p
  | add _ _ _ _ p q => exact fun a u => by rw [add_mulVec]; exact add_mem (p a u) (q a u)
  | mul _ _ _ _ p q => exact fun a u => by rw [← mulVec_mulVec]; exact p _ (q a u)
theorem w344644 {V : w579530 n F} {a : w295602 n F} : a ∈ w831843 L V ↔ ∀ b ∈ V, ad L F a *ᵥ b ∈ V := by
  simp only [w831843, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, w605519 a, neg_mem_iff]
theorem w902460 {W A x x' : w427199 n ℂ} {P : Polynomial ℂ} (s : P.Separable) (e : Polynomial.aeval A P = 0) (m : x' ∈ Algebra.adjoin ℂ {A})
    (u : IsUnit W) (h : SemiconjBy W x' x) : (minpoly ℂ x).Separable := by
  have := (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (f := toLinAlgEquiv' A) s.squarefree (by
    rw [Polynomial.aeval_algHom_apply, e, map_zero])).of_mem_adjoin_singleton
      ((AlgHom.map_adjoin_singleton toLinAlgEquiv'.toAlgHom A).le ⟨x', m, rfl⟩)
  refine (PerfectField.separable_iff_squarefree.2 (minpoly.algEquiv_eq toLinAlgEquiv' x' ▸ this.minpoly_squarefree)).of_dvd
    (minpoly.dvd _ _ (u.mul_left_eq_zero.1 ?_))
  rw [← (w849978 h _).eq, minpoly.aeval, mul_zero]
theorem w444657 {J} (w513829 : J ∈ w715738 L) {g ε : w427199 n ℂ} {a : w295602 n ℂ} (m : g ∈ Algebra.adjoin ℂ {ad L ℂ a}) (h : w954675 L g) (u : IsUnit g)
    (e : ε * ε = ε) (c : Commute ε (ad L ℂ a)) : w214344 (ε * g + (1 - ε)) ≤ w214344 (ε * ad L ℂ a) := by
  obtain _ | n := n
  · exact (w277590 _).trans (Nat.zero_le _)
  obtain ⟨x, x0, hx⟩ : ∃ x, x ≠ 0 ∧ ad L ℂ a *ᵥ x = 0 :=
    (eq_or_ne a 0).elim (fun o => ⟨1, one_ne_zero, by rw [o, w611040, zero_mulVec]⟩) fun o => ⟨a, o, w567354 a⟩
  have f : g *ᵥ x = x := w304938 w513829 (u.mul_right_cancel ((h x).symm.trans (Algebra.commute_of_mem_adjoin_singleton_of_commute m
    (sub_eq_zero.1 (by rw [← w343292, hx, w611040]) : _ * _ = _).symm).eq.symm))
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨P, rfl : Polynomial.aeval _ P = g⟩ := m
  have t : ∀ A : w427199 (n + 1) ℂ, Polynomial.aeval A P = Polynomial.aeval A P.divX * A + P.coeff 0 • 1 := fun A => by
    conv_lhs => rw [← P.divX_mul_X_add]
    simp [Algebra.algebraMap_eq_smul_one]
  rw [t, add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, zero_add, smul_mulVec, one_mulVec] at f
  rw [smul_left_injective ℂ x0 (f.trans (one_smul _ x).symm), one_smul] at t
  have s : SemiconjBy ε (ad L ℂ a) (ε * ad L ℂ a) := by rw [SemiconjBy, mul_assoc, ← c.eq, ← mul_assoc, e]
  rw [show ε * _ + (1 - ε) = Polynomial.aeval (ε * ad L ℂ a) P by
      rw [t, t (ε * _), ← mul_assoc, ← (w849978 s _).eq, mul_add, mul_assoc, mul_one]; abel,
    w214344, spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _)]
  exact Set.ncard_image_le (finite_spectrum _)
theorem w426852 {V : w508236 n} {a : w295602 n ℂ} : a ∈ w831843 L (v015092 V) ↔ a ∈ v015092 (w831843 L V) := by
  refine ⟨fun h => w101330.2 fun φ => Submodule.mem_iInf _ |>.2 fun x => Submodule.mem_iInf _ |>.2 fun m => ?_, fun h =>
    Submodule.span_le.2 ?_ h⟩
  · have := w101330.1 (neg_mem (w344644.1 h (Rat.castHom ℂ ∘ x) (Submodule.subset_span ⟨x, m, rfl⟩))) φ
    rw [← w605519, ← w600122] at this
    exact (congrArg (· ∈ V) (funext fun i => by simp [mulVec, dotProduct, ← Rat.smul_def])).mp this
  · rintro _ ⟨a, p, rfl⟩
    refine w344644.2 (Submodule.span_le (p := (v015092 V).comap (mulVecLin _)).2 ?_)
    rintro _ ⟨b, q, rfl⟩
    exact Submodule.subset_span ⟨_, w344644.1 p b q, (v337269 (Rat.castHom ℂ) _ b).trans (by rw [w600122]; rfl)⟩
theorem w814998 {l m : ℕ} [Fact l.Prime] {g : w427199 n ℚ_[l]} {a} (h : w435135 L (g ^ m) a) (o : 0 < m) : w435135 L g a :=
  h.elim fun j h => ⟨m * j, mul_pos o h.1, by simpa only [← pow_mul, mul_assoc] using h.2⟩
end
theorem w630822 (w382937 : w447129) {n l : ℕ} [Fact l.Prime] (L : w148367 n) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (κ : ℚ_[l] →+* F)
    {ν : AbsoluteValue F ℝ} (c : ∀ x, ν (κ x) = ‖x‖) {ε : w427199 n F} (e : ε * ε = ε) (𝒯 : Submonoid (w427199 n ℚ_[l])) {m}
    (h : ∀ g ∈ 𝒯, Commute ε (g.map κ) ∧ (spectrum F (ε * g.map κ + (1 - ε))).ncard ≤ m) :
    ∀ A ∈ Submodule.span F {A | ∃ g ∈ 𝒯, ∃ a, w435135 L g a ∧ A = ε * ad L F (κ ∘ a)}, (spectrum F A).ncard ≤ m := fun A p => by
  let := ν.toNormedField
  replace c := (AddMonoidHomClass.isometry_of_norm κ c).continuous
  refine w382937 F n m ⟨⟨(fun g : w427199 n ℚ_[l] => ε * g.map κ + (1 - ε)) '' 𝒯, ?_⟩, 1, one_mem 𝒯, by simp⟩ (fun j => κ (l ^ j))
    (fun j => (map_ne_zero κ).2 (pow_ne_zero j (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)))
    (map_zero κ ▸ (c.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one))
    (by rintro _ ⟨g, a, rfl⟩; exact (h g a).2) A (Submodule.span_mono ?_ p)
  · rintro _ _ ⟨g, a, rfl⟩ ⟨g', b, rfl⟩
    exact ⟨g * g', mul_mem a b, by simp only [w529855 e (h g a).1, Matrix.map_mul]⟩
  rintro _ ⟨g, b, a, ⟨j, -, t⟩, rfl⟩
  rw [← w600122]
  refine ⟨_, fun i => ⟨g ^ (j * l ^ i), pow_mem b _, rfl⟩, ((((continuous_const (y := ε)).matrix_mul (continuous_id.matrix_map c)).tendsto _).comp t).congr
    fun i => ?_⟩
  have : ∀ (s : ℚ_[l]) (X : w427199 n ℚ_[l]), (s⁻¹ • (X - 1)).map κ = (κ s)⁻¹ • (X.map κ - 1) := fun s X =>
    Matrix.ext fun a b => by simp [one_apply, apply_ite κ]
  simp only [Function.comp, id, this, mul_smul_comm, mul_sub, mul_one]
  congr 1; abel
theorem w173502 (w485162 : F.w814132) {D : w063846} {U y} (t : D.v970510 U y) (u : U ≤ D.v804134 y) : w831843 D.L (D.v804134 y) ≤ w831843 D.L (v657442 D U) := fun a p => by
  have b : D.v804134 y ≤ w831843 D.L U := sInf_le ⟨fun x p x' q => w344644.2 fun b r => by
    rw [w343292, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (w344644.1 p _ (w344644.1 q b r)) (w344644.1 q _ (w344644.1 p b r)), w990276.2 fun φ => w344644.2 fun b r =>
      w194913 φ y b ▸ w990276.1 (t.1.2.2 b r) φ⟩
  have c : U ≤ U.comap (ad D.L ℚ a).mulVecLin := ((w485162 D U y).2 t).2.1.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨x, q, x', r, rfl⟩
    have := add_mem (w344644.1 (b (w344644.1 p x (u q))) x' r) (neg_mem (w344644.1 (b (w344644.1 p x' (u r))) x q))
    rwa [← w605519, w343292, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel] at this))
  refine w344644.2 (Submodule.span_le (p := (v657442 D U).comap (mulVecLin _)).2 ?_)
  rintro _ ⟨ω, q, x, r, rfl⟩
  exact Submodule.subset_span ⟨ω, q, _, c r, by simp only [mulVecLin_apply, mulVec_mulVec, q a]⟩
section
variable {D : w063846} {C : D.v410370} {k : w870640} {y : w295602 D.n ℝ} (R : w878481 C k y) {σ : w239167 k} {l : ℕ} [Fact l.Prime] {ε : w427199 D.n ℂ} {u}
theorem v104270 (h : C.w180751 σ.1 y y u) : w608183.w977758.w056814 (R.ϱ l σ) u := fun i j N o => by simpa [v734540, w277309] using (R.lim σ u h l).2 N o i j
theorem v054060 (h : C.w180751 σ.1 y y u) : w977758 u (R.ϱ l σ) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun m => by
    simpa [norm_sub_rev] using v104270 R (l := l) h i j _ (pow_pos (Fact.out : l.Prime).pos m))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := l))))
open w608183.w977758 in
theorem v959090 {n : ℕ} {U : w508236 n} {g : w427199 n ℚ_[l]} {u} (h : w056814 g u) (f : v743419 u U U) (i : ℚ_[l] →+* ℂ) : ∀ a ∈ v015092 U, g.map i *ᵥ a ∈ v015092 U :=
  w837870 (K := ℂ) (P := (v015092 U).comap (g.map i).mulVecLin) fun a m => by
    have k : g *ᵥ w011396 _ a ∈ Submodule.span ℚ_[l] ((fun x i => (x i : ℚ_[l])) '' (U : Set (w295602 n ℚ))) := by
      refine (Submodule.closed_of_finiteDimensional _).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
      obtain ⟨N, p, q⟩ := w750059 (l := l) e
      obtain ⟨b, w747348, w583709⟩ := f N p a m
      refine ⟨_, Submodule.subset_span ⟨w684624 b, w747348, rfl⟩, (dist_pi_lt_iff e).2 fun i => lt_of_le_of_lt ?_ q⟩
      rw [dist_eq_norm]
      exact w550453 (h.v821038 a i N p) (v253188 (w583709 i)) (by simp [w684624])
    show g.map i *ᵥ w011396 ℂ a ∈ v015092 U
    rw [w085035]
    exact w101330.2 fun φ => w395428.1 k (φ.comp i.toRatAlgHom.toLinearMap)
variable {R}
theorem w353201 (log : w938007) {a} (h : w435135 D.L (R.ϱ l σ) a) {m : ℕ} (o : 0 < m) :
    ∃ (a' : _) (q : ℚ_[l]), q ≠ 0 ∧ w435135 D.L (R.ϱ l (σ ^ m)) a' ∧ a = q • a' := by
  obtain ⟨a', p⟩ := (log _ _ l _ ⟨_, D.mem⟩ (w488808 R l (σ ^ m))).1
  obtain ⟨q, q0, e⟩ := ((log _ _ l _ ⟨_, D.mem⟩ (w488808 R l σ)).2 a' (w814998 (map_pow (R.ϱ l) σ m ▸ p) o)).2.1 a h
  exact ⟨a', q, Rat.cast_ne_zero.2 q0.ne', p, e⟩
theorem w443571 (w929797 : w813492) (e : v785893 D ε) {ω} (h : ω ∈ w581521.W.w137743 D) : ∃ z : ℂ, z • ε = ε * w871141 ω := by
  obtain ⟨s, a, -, b, c⟩ := (w929797 D).2
  refine Submodule.mem_span_singleton.1 (Submodule.span_le (p := (Submodule.span ℂ {ε}).comap (LinearMap.mulLeft ℂ ε)).2
    (fun ε' m => Submodule.mem_span_singleton.2 ?_) (b.ge (Submodule.subset_span ⟨ω, h, rfl⟩)))
  obtain rfl | d := eq_or_ne ε ε'
  exacts [⟨1, (one_smul _ _).trans e.1.symm⟩, ⟨0, (zero_smul _ _).trans ((c ε ((a ε).2 e)).2 ε' m d).symm⟩]
theorem w147135 (w382937 : w447129) (log : w938007) (w929797 : w813492) (v : v921748 l) (e : v785893 D ε) {m} (h : ∀ τ ∈ K R (l ^ 2), w733006 v.κ ε (R.ϱ l τ) ≤ m)
    {U} (r : ∀ x ∈ U, (fun i => (x i : ℚ_[l])) ∈ v056009 l C k y) {a} (p : w435135 D.L (R.ϱ l σ) a) :
    ∀ b ∈ v015092 (v657442 D U), w214344 (ε * ad D.L ℂ (v.κ ∘ a + b)) ≤ m := fun b q => by
  obtain ⟨T, hT⟩ : ∃ T : w579530 D.n ℂ, ∀ b, b ∈ T ↔ ε * ad D.L ℂ b ∈ Submodule.span ℂ {A | ∃ g ∈ (K R (l ^ 2)).toSubmonoid.map (R.ϱ l),
      ∃ a, w435135 D.L g a ∧ A = ε * ad D.L ℂ (v.κ ∘ a)} :=
    ⟨Submodule.comap (LinearMap.mulLeft ℂ ε ∘ₗ w447472 D.L ℂ) _, fun _ => Submodule.mem_comap⟩
  have w942729 : ∀ (c : ℚ_[l]) (x : w295602 D.n ℚ_[l]), v.κ ∘ (c • x) = v.κ c • v.κ ∘ x := fun c x => funext fun _ => map_mul _ _ _
  have t1 : ∀ σ a, w435135 D.L (R.ϱ l σ) a → v.κ ∘ a ∈ T := fun σ a p => by
    obtain ⟨j, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (w957964 R (pow_pos (Fact.out : l.Prime).pos 2)).1 σ
    obtain ⟨a', q, -, p', e'⟩ := w353201 log p o
    rw [e', w942729]
    exact T.smul_mem _ ((hT _).2 (Submodule.subset_span ⟨_, ⟨_, w, rfl⟩, a', p', rfl⟩))
  have t2 : ∀ ω ∈ w581521.W.w137743 D, ∀ b ∈ T, w871141 ω *ᵥ b ∈ T := fun ω c b m => by
    obtain ⟨z, f⟩ := w443571 w929797 e c
    rw [hT, w277943 (z := w871141 ω) (w639645 (Rat.castHom ℂ) c), ← mul_assoc, ← f, smul_mul_assoc]
    exact Submodule.smul_mem _ z ((hT b).1 m)
  have w823203 : ∀ x ∈ v056009 l C k y, v.κ ∘ x ∈ T := fun x m => by
    induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨ω, c, u, g, a, ⟨τ, f, w⟩, s, p, rfl⟩ := m
      rw [w608183.w123324.v337269, w154936]
      exact t2 ω c _ (t1 ⟨τ, w183225.2 f⟩ a (by rwa [← tendsto_nhds_unique s (v054060 R (σ := ⟨τ, w183225.2 f⟩) w)]))
    | zero => rw [show v.κ ∘ (0 : w295602 D.n _) = 0 from funext fun _ => map_zero v.κ]; exact T.zero_mem
    | add x z _ _ p q => rw [show v.κ ∘ (x + z) = v.κ ∘ x + v.κ ∘ z from funext fun _ => map_add v.κ _ _]; exact T.add_mem p q
    | smul c x _ p => rw [w942729]; exact T.smul_mem _ p
  have w748634 : v657442 D U ≤ (T.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _) := Submodule.span_le.2 (by
    rintro _ ⟨ω, c, x, m, rfl⟩
    change Rat.castHom ℂ ∘ _ ∈ T
    rw [w608183.w123324.v337269, show Rat.castHom ℂ ∘ x = v.κ ∘ (fun i => (x i : ℚ_[l])) from funext fun _ => (map_ratCast v.κ _).symm]
    exact t2 ω c _ (w823203 _ (r x m)))
  exact w630822 w382937 D.L v.κ v.nm e.1 _ (by rintro _ ⟨g, w, rfl⟩; exact ⟨w390663 v.κ log w e, h g w⟩) _
    ((hT _).1 (T.add_mem (t1 σ a p) (Submodule.span_le.2 (by rintro _ ⟨x, m, rfl⟩; exact w748634 m) q)))
end
variable {S : w911996}
theorem w728621 (w485162 : F.w814132) (w382937 : w447129) (w408590 : v512523) (log : w938007) (w929797 : w813492) (w665164 : w413910) (w319400 : w739779) (w481204 : w775030) (w646542 : w463601)
    (w479862 : Ext S → w784099 S) : w191393 S := fun x rk D U₀ s => by
  obtain ⟨r₀, _, r2, w641148⟩ := x.w265582.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, w265582⟩ := x.w265582.2.1 D (w909258 s) r₀ r2
  obtain ⟨c₁, w113447⟩ := x.ar.2.2.2.1 D
  obtain ⟨c₂, id⟩ := w319400 D
  refine ⟨c₁ + (c' + 3).factorial + 1 + (c' + c' + 1 + 1 + 1) * c₂, r₀, ζ, by omega, az, fun y hy k η R hi hh hz => ?_⟩
  obtain ⟨r, w575353, r1, w113447⟩ := w113447 y k η hi hh
  have w838305 : (2 : ℝ) ≤ finrank ℚ k + η + 2 := by have := hh.1; simp; positivity
  refine ⟨r * (c' + 3).factorial, by positivity, ?_, fun p w σ i w583709 w810668 w462446 m top => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact (w407332 w838305 r1 ((Real.log_le_self (by positivity)).trans (w693794 w838305 _))).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
  have w042049 := w090264 w w462446 (dvd_mul_left _ _)
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, w265582, -, ce, -⟩ := w265582 p w y γ w583709 (w641148 y hi.1 hy) ((w494461 (R := R) (by omega) mk).1 m) (by omega)
    (w810668 ▸ w183225.1 σ.2 _ hz) (w113447 p w (mt (·.mul_right _) w462446) (w810668 ▸ w183225.1 σ.2)) (w810668 ▸ mk)
  obtain ⟨θ, e1, e2, w694113, ⟨N, n1, j, w570428⟩, N', w074350, w809400, w888237⟩ := ce x.ar.1
  obtain ⟨w085608, -, d1, d2, ⟨_, -, d3⟩, -⟩ := w265582.frob
  have w001209 : w343542 δ *ᵥ z = z := w934931 (W := (w343542 δ).mulVecLin.eqLocus .id).2 (fun a h => (w506176 δ a).trans (congrArg w729349 (d2 a h))) w265582.tor.1.2.2
  obtain ⟨sep, d, d0, dl, id⟩ := id z w265582.tor.1.1 θ N N' (p ^ j) w694113.1 (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (w437417 (Rat.castHom ℝ) e1) ((w883293 (Rat.castHom ℝ) d1.1 z).trans (congrArg (ad D.L ℝ · * _) w001209)).symm).eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((w929797 D).1 𝔱 δ (Submodule.ext fun b =>
      w860166.trans (w265582.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 d3.2.1.isUnit, d1.1⟩ d2 ω h).symm).eq.symm) w570428 w809400 w888237
  have t := w665164 D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk w265582
  obtain ⟨W', -, w392929, w705478, w231367, -⟩ := t 3 (by omega)
  refine ⟨d, (dl.trans ?_).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)), d0, fun l _ v a o w553964 => ?_⟩
  · have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    exact_mod_cast w541109 (w407332 p2 (w407332 p2 (show (N : ℝ) ≤ p ^ c' by exact_mod_cast n1) (show (N' : ℝ) ≤ p ^ c' by exact_mod_cast w074350))
      (p2.trans_eq (pow_one _).symm)) c₂
  obtain ⟨W, -, w247127, w187560, w850106, -⟩ := t l o
  have u := w247127.1.1.map v.κ.mapMatrix
  obtain ⟨A, a1, a2⟩ : ∃ A ∈ Algebra.adjoin ℂ {w871141 θ}, SemiconjBy (W.map v.κ) A (ad D.L ℂ (v.κ ∘ a)) := by
    obtain ⟨a, q, -, w112488, rfl⟩ := w353201 log w553964 (mul_pos c0 w085608)
    rw [← w600122, w758509]
    refine w449865 ?_ _ (w437417 v.κ (Subalgebra.smul_mem _ ((log _ _ l _ ⟨_, D.mem⟩ (w488808 R l _)).2 a w112488).1 q))
    rintro _ rfl
    refine ⟨w871141 δ ^ f, pow_mem (w437417 (Rat.castHom ℂ) e2) f, ?_⟩
    rw [← w154936 v.κ, ← Matrix.map_pow, map_pow]
    exact SemiconjBy.map w850106 v.κ.mapMatrix
  refine ⟨fun π m e => ?_, fun U ex => w646542 D U y _ (w481204 D U y ex.1).1 (w426852.2 (Submodule.span_mono (Set.image_mono (w173502 w485162 ex.1 ex.2.1))
    (w426852.1 (w344644.2 (w684524 (v959090 (v104270 R mk) (x.w265582.2.2.2.2.1 D σ y γ _ mk (w958473 hi.1)) v.κ) (w600122 v.κ a ▸ w437417 v.κ
      ((log _ _ l _ ⟨_, D.mem⟩ (w488808 R l σ)).2 a w553964).1)))))) (w902460 (sep.map (f := Rat.castHom ℂ)) ((w149089 (Rat.castHom ℂ) θ _).symm.trans
        (by rw [minpoly.aeval]; simp)) a1 u a2) fun ε e b q => (w147135 w382937 log w929797 v e (fun τ => w479862 x D U₀ s y hy k η R i σ hi hh top l v ε τ e)
          (rk D y k U hi ex l) w553964 b q).trans ?_⟩
  · obtain ⟨π', m', e'⟩ := w449865 (W := W.map v.κ) (𝒜 := v784864 D (w871141 θ)) (by
      rintro _ (rfl | ⟨ω, h, rfl⟩)
      exacts [⟨A, Algebra.adjoin_mono (by simp) a1, a2⟩, ⟨_, Algebra.subset_adjoin (.inr ⟨ω, h, rfl⟩), (w769678 v.κ w187560 ω h).symm⟩]) π m
    have := (w779333.mul (A := W.map v.κ) (fun a b => (v.nm _).trans_le (w247127.2.1 a b)) (id v.toVal (by
      rw [← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out w.hp.1).2 o).pow_right j)) π' m'
      (u.mul_left_cancel ((e'.mul_right e').eq.trans (by rw [e]; exact e'.eq.symm)))) one_pos.le one_pos.le).mul (B := W⁻¹.map v.κ)
      (fun a b => (v.nm _).trans_le (w247127.2.2 a b)) (by positivity) one_pos.le
    rwa [mul_one, mul_one, mul_smul_comm, e'.eq, smul_mul_assoc, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 w247127.1.1), Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (w957964 R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  have o' := mul_pos (mul_pos c0 w085608) o
  rw [← pow_mul] at h
  rw [← w227850 i w408590 log (show σ ∈ K R (3 ^ 2) from top.1) e o', w851904 i w929797 w392929 w705478 w231367 e, ← w851904 v.κ w929797 w247127 w187560 w850106 e]
  obtain ⟨a', q, q0, w112488, e'⟩ := w353201 log w553964 o'
  refine w444657 D.mem (w600122 v.κ a ▸ w437417 v.κ (Algebra.adjoin_le ?_ (w289356 log h w112488))) (w883293 _ (w488808 R l _).1.2)
    ((w488808 R l _).1.1.map v.κ.mapMatrix) e.1 (e.2.1 _)
  rintro _ rfl
  rw [← (inv_smul_eq_iff₀ q0).2 e', w758509]
  exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
end w581521.w248003.B
