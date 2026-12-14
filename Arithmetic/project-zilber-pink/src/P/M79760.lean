import P.M59043

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w243304.P
open MvPowerSeries w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 w581521.v169275 w581521.v169275.P w581521.v974137.T
variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : w529675 m} {τ : w213904 T}
open scoped Classical
variable {s : ℂˣ} {g : T.G} {Φ : w509195 T} {q : ℕ}

theorem w855166 {S : Type} [CommRing S] [Algebra w340002 S] (a b : T.R →ₐ[w340002] S) (h : ∀ i, a (m.z i) = b (m.z i)) : ∀ f ∈ T.v062926 m.Γ, a f = b f :=
  fun f s => Algebra.adjoin_le (S := AlgHom.equalizer a b) (Set.range_subset_iff.2 h) ((m.full f).1 s)
theorem w033404 (x : T.X) (b : w497977 s g Φ) (l : m.v080436 A) (hy : ∀ γ ∈ m.Γ, (∀ f ∈ T.v062926 A, T.ρ (g * γ * g⁻¹) f = f) → γ ∈ A) {k : ℕ}
    {a a' : Fin k → T.R} {μ : T.R} (hb : ∀ i, a' i ∈ T.v062926 A) (e : ∀ γ ∈ m.Γ, ∑ i, a i * T.ρ γ (a' i) = if γ ∈ A then μ else 0)
    {f : T.R} (hf : f ∈ T.v062926 A) : ∃ t : Fin k → T.R, (∀ i, t i ∈ T.v062926 (v568754 m (w476996 m Φ))) ∧ Φ μ * f = ∑ i, t i * Φ (a i) := by
  obtain ⟨ι, _, γ, h1, ⟨i₀, h2⟩, h3⟩ := v588094 (m := m) (H := v568754 m (w476996 m Φ)) (fun _ a => a.1) ((T.up A l.op).2.1 _ (w170906 l.op g))
  choose γ' r q using fun i => (w966180 T m A l.op).1 T.R (T.ρ (g * γ i * g⁻¹) : T.R →+* T.R) (.id _) _ le_rfl
    (w855166 (T.ρ (g * γ i * g⁻¹) : T.R →ₐ[w340002] T.R) (.id _ _) fun j => Φ.injective ((w425797 b _ _).symm.trans ((h1 i).2 _ ⟨j, rfl⟩)))
  replace q : ∀ i, ∀ f ∈ T.v062926 A, T.ρ (g * γ i * g⁻¹) f = T.ρ (γ' i) f := q
  have key : ∀ i, ∑ j, T.ρ (γ i) (f * Φ (a' j)) * Φ (a j) = if γ' i ∈ A then Φ μ * f else 0 := fun i => by
    have : ∑ j, T.ρ (γ i) (f * Φ (a' j)) * Φ (a j) = T.ρ (γ i) f * Φ (∑ j, a j * T.ρ (γ' i) (a' j)) := by
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, w425797 b, q i _ (hb j), map_mul]; ring
    rw [this, e _ (r i)]
    split_ifs with c
    · rw [hf _ (hy _ (h1 i).1 fun y t => (q i y t).trans (t _ c)), mul_comm]
    · rw [map_zero, mul_zero]
  have n0 : ((Finset.univ.filter fun i => γ' i ∈ A).card : w340002) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2
    ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, w731500 x l.op l.le (r i₀) fun y t => (q i₀ y t).symm.trans (t _ h2.2)⟩⟩)
  refine ⟨fun j => ((Finset.univ.filter fun i => γ' i ∈ A).card : w340002)⁻¹ • ∑ i, T.ρ (γ i) (f * Φ (a' j)), fun j => (w409063 _).smul_mem
    (h3 _ ((w409063 _).mul_mem (w154429 inf_le_left hf) (w154429 inf_le_right (w995280 b (hb j))))).2.1 _, ?_⟩
  simp only [smul_mul_assoc, Finset.sum_mul]
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.sum_congr rfl fun i _ => key i, ← Finset.sum_filter, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul w340002, inv_smul_smul₀ n0]
theorem w077329 {σ : Type} {c : ℂ} (h : c ∈ V) : w387077 V (C c : MvPowerSeries σ ℂ) := w973564.1 ⟨C ⟨c, h⟩, map_C _ _⟩
theorem w727702 (B : w931005 m V q s g Φ x I τ) (f : T.R) : T.ev x (Φ f) = T.ev x f := by rw [B.pb.1, B.pb.2]
theorem w004800 (G : w161820 m V p) (B : w931005 m V q s g Φ x I τ) {f : T.R} (h : w387077 V (τ f)) : w387077 V (τ (Φ f)) := by
  obtain ⟨d, k, n⟩ := w158240 B.w219048.1
  have t := B.w219048.1.2.2
  have a : ∀ f, constantCoeff (τ (Φ f)) = T.ev x f := fun f => (t.1 _).trans (w727702 B f)
  exact w973564.1 ((v121055 T m V p G d k x I τ n t _ (τ.comp (Φ : T.R →ₐ[w340002] T.R)) a f).symm.subst (motive := (· ∈ w738679 V _))
    (w218813 Subtype.val_injective (fun b => by simp [a]) (fun b => sub_mem (w973564.2 (B.fr _).1) (w973564.2 (w077329 (B.w219048.1.1.1 _))))
      (w973564.2 h)))
theorem w425014 (pu : w552517) (inj : w256031) : w379299 := by
  intro T m V p G s g Φ x I τ A B l hy
  obtain ⟨c, r⟩ := B.w219048
  obtain ⟨φ, u, u', h1, h2, h3, h4, -, h5, w911673, h7⟩ := v951689 G c r (w727702 B) fun i => (B.fr i).1
  obtain ⟨d, k, un⟩ := c.1.2
  obtain ⟨N, n, dg, a, b, w085426, e⟩ := w767269 T m A l d k
  obtain ⟨t1, t2, -⟩ := w655796 c.2.2
  refine w591269 pu G c r l fun f hf => ?_
  choose t u1 w780697 using fun o : Option (Fin n) => w033404 x B.pb.1 (v836415 l) hy (fun i => (w085426 i).2.1) e (f := o.elim f a)
    (by cases o; exacts [(m.w708764.1 hf).1, (w085426 _).1])
  obtain ⟨μ, v1, v2⟩ := w354852 (w773644 G c r (w004800 G B (w263753 inj G c (pow_mem (m.w583846 V d) N))))
    (by rw [t1, w727702 B, map_pow, map_pow, un, one_pow])
  choose j hj using fun i : Option (Fin n) × Fin n => G.2.elim fun _ ⟨_, _, _, w113447⟩ => w113447.den G.1 (t i.1 i.2)
  obtain ⟨M, hM⟩ := Finite.bddAbove_range j
  have key : ∀ F : MvPowerSeries (Fin T.n) ℂ, p ^ M * F ∈ (map (w215264 V)).range → ∀ J, coeff J F ∈ w340002 ∧ p ^ M * coeff J F ∈ V := fun F h J => by
    rw [← map_natCast C, ← map_pow] at h
    have w247127 := (w228450.1 h).1 J
    have w187560 := mul_mem (inv_mem (pow_mem (natCast_mem w340002 p) M)) ((w228450.1 h).2 J)
    rw [coeff_C_mul] at w247127 w187560
    exact ⟨by rwa [inv_mul_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 G.1.ne_zero))] at w187560, w247127⟩
  obtain ⟨P, w047994, w260135⟩ := (m.w708764.1 hf).2
  refine w529453 G.1 (w444376 G) (fun b => (h1 b).1) (fun b => ⟨(h1 b).2, fun J w903079 => ?_⟩) (f := fun o : Option (Fin n) => v276258 τ (o.elim f a))
    (A := fun o o' => o'.elim 0 fun i => μ * v276258 τ (t o i) * u' ^ dg i) (fun _ => w259918 G c r _) (fun o o' => key _ ?_) (fun o => ?_) none
    ((v276258 τ).toRingHom.comp (m.A V ⊤).subtype) (fun y => w773644 G c r (w263753 inj G c y.2))
    ⟨P, w047994, (Polynomial.hom_eval₂ P _ (v276258 τ).toRingHom f).symm.trans ((congrArg _ w260135).trans (map_zero _))⟩
  · have := w047662 (w802456 (w134382 _) (fun b => (w228450.1 (w403276 _ b)).1) ((B.fr (I b.succ)).2 (I 0))) (w228450.1 h2).1
    rw [← w555267 (w134382 _), map_sub, map_mul, map_mul, map_pow, map_pow, sub_mul, mul_right_comm, h7, mul_right_comm, w911673, t2,
      ← map_pow C] at this
    replace this := this J
    rw [map_sub, coeff_mul_C, coeff_C_mul, map_add, coeff_C, if_neg (by rintro rfl; simp at w903079), zero_add] at this
    have w := V.valuation.map_add_lt this (show V.valuation (T.ev x (m.z (I 0)) * coeff J (v276258 τ (m.z (I b.succ)) ^ p)) < 1 by
      rw [map_mul, (w680404 G c).2, one_mul]; exact w092338 G.1 (w444376 G) (w228450.1 (w773644 G c r (w263753 inj G c (m.w643224 V _)))).1 w903079)
    rwa [sub_add_cancel, map_mul, map_pow, (w680404 G c).2, one_pow, mul_one] at w
  · cases o' with
    | none => exact mul_mem (pow_mem (natCast_mem _ p) M) (zero_mem _)
    | some i =>
      obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le (hM ⟨(o, i), rfl⟩)
      have := w773644 G c r (w587821 inj G c r (Set.finite_range _) (Set.forall_mem_range.2 fun i => (B.fr i).1)
        ((w409063 _).mul_mem (pow_mem (natCast_mem _ p) _) (u1 o i)) (hj (o, i)))
      rw [map_mul, map_pow, map_natCast] at this
      convert mul_mem (mul_mem (mul_mem (pow_mem (natCast_mem _ p) D) v1) this) (pow_mem h3 (dg i)) using 1
      simp only [Option.elim]; ring
  · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, zero_mul, zero_add]
    rw [← one_mul (v276258 τ _), ← v2, mul_comm _ μ, mul_assoc, ← map_mul, w780697, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h5 _ _ (w085426 i).2.2, map_mul, ← mul_one (μ * _), ← one_pow (dg i), ← h4]; ring
theorem w479638 {S : Type} [CommRing S] [Algebra w340002 S] (a : T.R →ₐ[w340002] S) (u : S) :
    ∃ σ : T.R →ₐ[w340002] S, ∀ j f, T.v593690 j f → σ f = a f * u ^ j :=
  ⟨(Polynomial.eval₂AlgHom a u fun _ => Commute.all _ _).comp T.w868153, fun _ _ d =>
    (congrArg (Polynomial.eval₂ _ u) (w929262 d)).trans (Polynomial.eval₂_monomial _ _)⟩
theorem w755315 {L : Type} [Field L] {O : ValuationSubring L} {a b : L} (h : O.valuation (a - b) < 1) (k : b ∈ O) : a ∈ O :=
  sub_add_cancel a b ▸ add_mem ((O.valuation_le_one_iff _).1 h.le) k
theorem v759357 {L : Type} [Field L] {O : ValuationSubring L} {a b : L} (h : O.valuation (a - b) < 1) (k : O.valuation b = 1) :
    O.valuation a = 1 := (Valuation.map_eq_of_sub_lt _ (h.trans_eq k.symm)).trans k
theorem w186614 {σ Ψ} (q0 : q ≠ 0) (F : w335949 V q σ) (S : w715144 m σ Ψ A x) (f : T.R) : Ψ f ∈ m.B V A ↔ f ∈ m.B V A := by
  have i : ∀ Θ : T.R →+* T.R, m.A V ⊤ ≤ (m.A V ⊤).comap Θ → ∀ f, IsIntegral (m.A V ⊤) f → IsIntegral (m.A V ⊤) (Θ f) :=
    fun Θ h f => m.w353934 Θ fun a r => isIntegral_algebraMap (x := (⟨_, h r⟩ : m.A V ⊤))
  rw [m.w708764, m.w708764, S.2.2.1]
  refine and_congr_right fun _ => ⟨fun h => Ψ.symm_apply_apply f ▸ i Ψ.symm.toRingHom (m.w349825 (fun c r => ?_) fun j => ?_) _ h,
    i Ψ.toRingHom (m.w349825 (fun c r => ?_) fun j => ?_) f⟩
  · have al := (mem_algebraicClosure_iff.1 c.2).algHom (σ.symm : ℂ →+* ℂ).toRatAlgHom
    obtain ⟨b, e, e'⟩ := w163770 S.1.1 ⟨σ.symm c, mem_algebraicClosure_iff.2 al⟩
    obtain rfl : b = c := Subtype.ext (e.trans (σ.apply_symm_apply _))
    refine (Ψ.symm_apply_eq.2 e'.symm).symm.subst (motive := (· ∈ m.A V ⊤)) (m.w320738 (by_contra fun n => ?_))
    have l : V.valuation (σ.symm b)⁻¹ < 1 := (v599491 V).2 (.inr (by rwa [inv_inv]))
    have := V.valuation.map_add_lt (F _ ((V.valuation_le_one_iff _).1 l.le) al.inv) (show V.valuation ((σ.symm b)⁻¹ ^ q) < 1 by
      rw [map_pow]; exact pow_lt_one₀ zero_le l q0)
    rw [sub_add_cancel, map_inv₀ σ, σ.apply_symm_apply, v599491, inv_inv, inv_eq_zero] at this
    exact this.elim (fun z => n (by simp [z])) fun z => z r
  · exact (Ψ.symm_apply_eq.2 (S.2.1 j).symm).symm.subst (motive := (· ∈ m.A V ⊤)) (m.w643224 V j)
  · obtain ⟨b, e, e'⟩ := w163770 S.1.1 c
    exact e'.symm.subst (motive := (· ∈ m.A V ⊤)) (m.w320738 (e ▸ w755315 (F _ r (mem_algebraicClosure_iff.1 c.2)) (pow_mem r q)))
  · exact (S.2.1 j).symm.subst (motive := (· ∈ m.A V ⊤)) (m.w643224 V j)
theorem w611785 {σ : Type} {c : ℂ} (h : V.valuation c < 1) : w943200 V (C c : MvPowerSeries σ ℂ) := fun a => by
  rw [coeff_C]; split_ifs; exacts [h, by simp]
theorem w811618 (inj : w256031) : w556136 := by
  intro T m V p G e s g Φ x I τ σ Ψ A B F S l w368920
  have w582664 := w186614 (pow_ne_zero e G.1.ne_zero) F S
  obtain ⟨c, r⟩ := B.w219048
  obtain ⟨e1, e2⟩ := w663136 inj T m V p G A l.1 l.2.1 w368920
  have w674330 : ∀ f ∈ m.B V A, w387077 V (τ (Φ (Ψ f))) := fun f h => w004800 G B (e1 x I τ c _ ((w582664 f).2 h))
  have w662402 := fun i => w973564.2 (w263753 inj G c (m.w643224 V i))
  have w617143 := (w680404 G c).2
  have z0 : T.ev x (m.z (I 0)) ^ p ^ e ≠ 0 := pow_ne_zero _ fun z => by simp [z] at w617143
  have mv : ∀ f ∈ m.B V A, V.valuation (T.ev x (Ψ f) - T.ev x f ^ p ^ e) < 1 := fun f h => by
    rw [S.2.2.2 f (m.w708764.1 h).1]; exact F _ (w263381 c.1.1 h) (w873009 r f)
  obtain ⟨u, u0, u1, w780697⟩ : ∃ u ∈ w738679 V _, constantCoeff u = 1 ∧ ∀ i, w943200 V (τ (Φ (m.z i)) * u - τ (m.z i) ^ p ^ e) := by
    obtain ⟨h, a1, a2⟩ := w354852 (w228450.2 ⟨(B.fr (I 0)).1, w272340 G c r _⟩) (by rw [c.2.2.1, w727702 B, w617143])
    have k : V.valuation (T.ev x (m.z (I 0)) / T.ev x (m.z (I 0)) ^ p ^ e - 1) < 1 := by
      have := mv _ (m.w152723 l.2.1 (m.w643224 V (I 0)))
      rwa [div_sub_one z0, map_div₀, map_pow, w617143, one_pow, div_one, ← congrArg (T.ev x · - _) (S.2.1 _)]
    have k' := w077329 (σ := Fin (T.n + 1)) (w755315 k (one_mem V))
    refine ⟨_, mul_mem (mul_mem (pow_mem (w662402 (I 0)) (p ^ e)) (w973564.2 k')) (w973564.2 (w228450.1 a1).1), by
      rw [map_mul, map_mul, map_pow, c.2.2.1, constantCoeff_C, mul_div_cancel₀ _ z0, ← w727702 B, ← c.2.2.1, ← map_mul, a2, map_one],
      fun i a => ?_⟩
    have := V.valuation.map_add_lt (w047662 (w047662 ((B.fr i).2 (I 0)) (w228450.1 a1).1) k' a)
      (w047662 (w611785 k) (w973564.1 (pow_mem (w662402 i) (p ^ e))) a)
    rw [← map_add] at this
    convert this using 3
    simp only [map_sub, map_mul, map_pow, map_one]
    linear_combination τ (m.z i) ^ p ^ e * C (T.ev x (m.z (I 0)) / T.ev x (m.z (I 0)) ^ p ^ e) * a2
  obtain ⟨θ, t1⟩ := w479638 (τ.comp (Φ : T.R →ₐ[w340002] T.R)) u
  replace t1 : ∀ j f, T.v593690 j f → θ f = τ (Φ f) * u ^ j := t1
  have m1 : ∀ f : m.B V A, θ (Ψ f) ∈ w738679 V _ := fun f => by
    rw [w415757 f.1, map_sum, map_sum]
    exact sum_mem fun j _ => t1 j _ (S.1.2.1 j _ (w279595 _ j)) ▸ mul_mem (w973564.2 (w674330 _ (w064678 f.2 j))) (pow_mem u0 j)
  have w066881 : ∀ f : m.B V A, τ f ∈ w738679 V _ := fun f => w973564.2 (e1 x I τ c _ f.2)
  have t2 : ∀ f, constantCoeff (θ f) = T.ev x f := fun f => by
    rw [w415757 f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [t1 j _ (w279595 f j), map_mul, map_pow, u1, one_pow, mul_one, c.2.2.1, w727702 B]
  haveI := w764788 G.1 (w444376 G)
  haveI := Fact.mk G.1
  haveI := charP_of_injective_ringHom (C_injective (σ := Fin (T.n + 1)) (R := IsLocalRing.ResidueField V)) p
  haveI := NoZeroDivisors.to_isDomain (v071449 T (IsLocalRing.ResidueField V))
  let a₁ := (v040221 V _).comp (((θ).toRingHom.comp (Ψ.toRingHom.comp (m.B V A).subtype)).codRestrict _ m1)
  let τ' := ((τ).toRingHom.comp (m.B V A).subtype).codRestrict _ w066881
  let a₂ := (iterateFrobenius _ p e).comp ((v040221 V _).comp τ')
  have w309973 : ∀ f, a₁ f - a₂ f = v040221 V _ ((⟨_, m1 f⟩ : w738679 V _) - (⟨_, w066881 f⟩ : w738679 V _) ^ p ^ e) := fun f => by rw [map_sub, map_pow]; rfl
  have eqv : ∀ f, a₂ f = a₁ f ↔ w943200 V (θ (Ψ f) - τ f ^ p ^ e) := fun f => by rw [eq_comm, ← sub_eq_zero, w309973, w224608]; rfl
  have := e2 _ (RingHom.ker (constantCoeff (σ := Fin (T.n + 1)) (R := IsLocalRing.ResidueField V))) a₂ a₁ (RingHom.ker_ne_top _) (fun f h => by
      obtain ⟨y, k, q⟩ := m.w349825 (S := (a₂.eqLocus a₁).map (m.B V A).subtype) (fun a t => ⟨⟨_, m.w152723 l.2.1 (m.w320738 t)⟩, (eqv _).2 (by
        obtain ⟨b, e, e'⟩ := w163770 S.1.1 a
        change w943200 V (θ (Ψ (algebraMap w340002 _ a)) - τ (algebraMap w340002 _ a) ^ _)
        rw [e', AlgHom.commutes, AlgHom.commutes, w229634, w229634, ← map_pow, ← map_sub, e]
        exact w611785 (F _ t (mem_algebraicClosure_iff.1 a.2))), rfl⟩) (fun i => ⟨⟨_, m.w152723 l.2.1 (m.w643224 V i)⟩, (eqv _).2 (by
        change w943200 V (θ (Ψ (m.z i)) - _)
        rw [S.2.1, t1 1 _ (m.w617143 i), pow_one]; exact w780697 i), rfl⟩) h
      exact (Subtype.ext q : y = f) ▸ k)
    (c.1.2.imp fun d k => ⟨k.1, fun f q => by
      obtain ⟨h, a1, a2⟩ := w354852 (w228450.2 ⟨w973564.1 (w066881 f), w272340 G c r _⟩) (by rw [c.2.2.1, q, k.2])
      exact ((IsUnit.of_mul_eq_one (a := τ' f) ⟨h, w973564.2 (w228450.1 a1).1⟩ (Subtype.ext a2)).map (v040221 V _)).map (iterateFrobenius _ p e)⟩) fun f => by
      rw [← neg_mem_iff, neg_sub, w309973, RingHom.mem_ker, ← coeff_zero_eq_constantCoeff_apply, w525440, w620971]
      change V.valuation (constantCoeff (θ (Ψ f) - τ f ^ p ^ e)) < 1
      rw [map_sub, map_pow, t2, c.2.2.1]; exact mv _ f.2
  refine ⟨w582664, fun j f h d => ⟨w674330 f h, fun i => ?_⟩⟩
  have w := (eqv ⟨f, h⟩).1 (RingHom.congr_fun this _)
  rw [t1 j _ (S.1.2.1 j f d)] at w
  have w247127 := (w224608 (.mk _ (w973564.2 (w674330 f h)) * Subtype.mk u u0 ^ j - Subtype.mk _ (w066881 ⟨f, h⟩) ^ p ^ e)).2 w
  have w187560 := (w224608 (.mk _ (w973564.2 (B.fr i).1) * Subtype.mk u u0 - Subtype.mk _ (w662402 i) ^ p ^ e)).2 (w780697 i)
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_pow]
  refine (w224608 (Subtype.mk _ (w662402 i) ^ (p ^ e * j) * Subtype.mk _ (w973564.2 (w674330 f h)) -
    Subtype.mk _ (w973564.2 (B.fr i).1) ^ j * Subtype.mk _ (w066881 ⟨f, h⟩) ^ p ^ e)).1 ?_
  simp only [map_sub, map_mul, map_pow, sub_eq_zero] at w247127 w187560 ⊢
  rw [pow_mul, ← w187560, ← w247127]; ring

end w581521.w243304.P
