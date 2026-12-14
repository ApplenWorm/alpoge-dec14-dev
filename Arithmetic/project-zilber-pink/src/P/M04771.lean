import P.M02626
set_option autoImplicit false
set_option pp.maxSteps 25
noncomputable section
namespace w581521.w243304.w101995
open Matrix MvPowerSeries w581521.w397618 w581521.w397618.w534253 w581521.v169275
variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {p : ℕ} {x : T.X} {I : w529675 m} {τ : w213904 T}

theorem v636921 (u0 : w647341) (w454723 : w681509) (w733006 : w211167) (sub : w456900) (w966180 : w244553) (w844965 : w885918) (w619267 : w147521) (new : w146940) : w644194 := by
  intro T m V p G s g Φ x I τ A π S₀ w059037 mp x1 dt o le w583643 pi hS
  obtain ⟨⟨c, w425014⟩, ⟨pb, fx⟩, fr⟩ := w059037
  obtain ⟨γ, g1, g2⟩ := w868153 w454723 T
  obtain ⟨k, hk, n⟩ := w158240 c
  obtain ⟨lt, w837908, w553975⟩ := w977503 G pi
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  have ex : ∀ f, T.ev x (Φ f) = T.ev x f := fun f => by rw [pb, fx]
  have w477336 := (w844965 T m V p G x I τ c).1 w425014
  obtain ⟨S, hs⟩ : ∃ S : Subring ℂ, ∀ a, a ∈ S ↔ a ∈ V ∧ a ∈ w340002 := ⟨V.toSubring ⊓ w340002.toSubfield.toSubring, fun _ => Iff.rfl⟩
  obtain ⟨l, -, l1, w079641, w166225⟩ := w582664 (S := S) (a := (Fin.cons 0 .X : Fin (T.n + 1) → MvPowerSeries (Fin T.n) ℂ))
    (Fin.cases (map_zero _) constantCoeff_X) (Fin.cases (zero_mem _) w627132)
  obtain ⟨τ', hτ⟩ : ∃ τ' : T.R →ₐ[w340002] MvPowerSeries (Fin T.n) ℂ, ∀ f, τ' f = l (τ f) := ⟨l.comp τ, fun _ => rfl⟩
  have t0 : τ' (m.z (I 0)) = 1 := by rw [hτ, c.2.2.2, w166225, x1, map_one]; exact add_zero _
  have tb : ∀ b : Fin T.n, τ' (m.z (I b.succ)) = C (T.ev x (m.z (I b.succ))) + .X b := fun b => by rw [hτ, c.2.2.2, w166225]; rfl
  have w525304 : ∀ f, constantCoeff (τ' f) = T.ev x f := fun f => by rw [hτ, l1, c.2.2.1]
  have w269608 : ∀ {f}, w387077 V (τ f) → τ' f ∈ w176785 S _ := fun {f} h => hτ f ▸ w079641 _ (w344928.2 fun a => (hs _).2 ⟨h a, w477336 f a⟩)
  have t1 : ∀ (b : Fin T.n) f, coeff (.single b 1) (τ' f) = coeff (.single b.succ 1) (τ f) := fun b f => by
    have : coeff (.single b 1) (τ' f) = ∑ b', coeff (.single b' 1) (τ f) * coeff (.single b 1) (τ' (m.z (I b'))) :=
      v592540 u0 G c (.mk' (fun f => coeff (.single b 1) (τ' f)) fun f g => by simp only [map_add]) (fun f g => by
        simp only [AddMonoidHom.mk'_apply, map_mul, w629876, w525304]) (fun a => by simp only [AddMonoidHom.mk'_apply, w157881, w799797]) f
    rw [this, Fin.sum_univ_succ, t0, ← map_one C, w799797]
    simp [tb, w799797, w387971]
  obtain ⟨h', h1, h2⟩ := w686492 (w269608 (fr (I 0)).1) (by rw [w525304, ex, x1])
  have h3 : constantCoeff h' = 1 := by simpa only [map_mul, w525304, ex, x1, one_mul, map_one] using congrArg constantCoeff h2
  have hψ : ∀ b : Fin T.n, ∃ ψ ∈ w176785 S (Fin T.n), MvPowerSeries.X b ^ p + p • ψ =
      τ' (Φ (m.z (I b.succ))) * h' - C (T.ev x (m.z (I b.succ))) := fun b => by
    obtain ⟨N, n1, w570428⟩ : ∃ N ∈ w176785 S (Fin T.n), p * N = τ' (Φ (m.z (I b.succ)) * m.z (I 0) ^ p - Φ (m.z (I 0)) * m.z (I b.succ) ^ p) :=
      ⟨l (τ (Φ (m.z (I b.succ)) * m.z (I 0) ^ p - Φ (m.z (I 0)) * m.z (I b.succ) ^ p) * C (p : ℂ)⁻¹), w079641 _ (w344928.2 fun a => (hs _).2 (by
        rw [coeff_mul_C, ← div_eq_mul_inv]; exact ⟨mp _ _ a, div_mem (w477336 _ a) (natCast_mem _ p)⟩)), by
        rw [hτ, ← map_natCast l, ← map_mul, mul_left_comm, ← map_natCast C, ← map_mul, mul_inv_cancel₀ p0, map_one, mul_one]⟩
    have w074350 := congrArg (fun F => (C (constantCoeff F) : MvPowerSeries (Fin T.n) ℂ)) w570428
    simp only [map_mul, map_sub, map_pow, map_natCast, w525304, ex, x1, map_one] at w074350
    simp only [map_mul, map_sub, map_pow, t0, tb] at w570428
    have a1 : C (T.ev x (m.z (I b.succ))) ∈ w176785 S (Fin T.n) := w763645 ((hs _).2 ⟨c.1.1 _, w425014 _⟩)
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq G.1 (⟨_, a1⟩ : w176785 S (Fin T.n)) ⟨_, w627132 b⟩
    replace hr : (C (T.ev x (m.z (I b.succ))) + MvPowerSeries.X b) ^ p = C (T.ev x (m.z (I b.succ))) ^ p + MvPowerSeries.X b ^ p +
      (p : MvPowerSeries (Fin T.n) ℂ) * C (T.ev x (m.z (I b.succ))) * MvPowerSeries.X b * r.1 := congrArg Subtype.val hr
    refine ⟨_, add_mem (sub_mem (mul_mem n1 h1) (w763645 (a := constantCoeff N) (w344928.1 n1 0))) (mul_mem (mul_mem a1 (w627132 b)) r.2), ?_⟩
    rw [nsmul_eq_mul]
    linear_combination h' * w570428 - w074350 - (C (T.ev x (m.z (I b.succ))) + MvPowerSeries.X b) ^ p * h2 - hr
  choose ψ w087246 w105579 using hψ
  have w358612 : ∀ b, constantCoeff (MvPowerSeries.X b ^ p + p • ψ b) = 0 := fun b => by
    simp only [w105579, map_sub, map_mul, w525304, ex, h3, constantCoeff_C, mul_one, sub_self]
  have w862949 : ∀ b d, coeff (.single d 1) (ψ b) = ((p : ℂ)⁻¹ • w293545 x I τ Φ) b d := fun b d => by
    have a := congrArg (coeff (.single d 1)) (w105579 b)
    have a' := congrArg (coeff (.single d 1)) h2
    rw [map_add, coeff_X_pow, if_neg (fun e => G.1.one_lt.ne (by simpa using congrArg Finsupp.degree e)), map_nsmul, map_sub,
      w799797, w629876, w525304, ex, h3, t1, nsmul_eq_mul] at a
    rw [w629876, w525304, ex, x1, h3, t1, ← map_one C, w799797] at a'
    refine (eq_inv_mul_iff_mul_eq₀ p0).2 ?_
    rw [w293545, of_apply]
    linear_combination a + T.ev x (m.z (I b.succ)) * a'
  obtain ⟨ε, e1, e2, w694113⟩ := new V p T.n π ψ S₀ (w176785 S _) G.1 lt pi (fun F => w344928.trans ((forall_congr' fun a => hs _).trans forall_and))
    (fun b => ⟨w087246 b, by simpa [G.1.ne_zero] using w358612 b, (hS b).1, (hS b).2.1, by simp only [w862949]; exact (hS b).2.2⟩)
    (by simp only [w862949]; exact dt)
  have w427540 : ∀ f ∈ T.v062926 A, ∃ j : ℕ, p ^ j * f ∈ m.B V A := fun f h => ((w733006 T m V p G).2.1 f).1.imp fun j i =>
    Subring.subset_closure ⟨fun a k => by rw [map_mul, map_pow, map_natCast, h a k], i⟩
  obtain ⟨a, ha⟩ : ∃ a : T.R →ₐ[w340002] ℂ, ∀ f h, a f = ε ⟨τ' f, h⟩ := by
    obtain ⟨a, ha⟩ := w597524 ((w176785 S _).comap τ'.toRingHom) (ε.comp (τ'.toRingHom.restrict _ _ fun _ h => h)) (p := p)
      (map_natCast (algebraMap w340002 T.R) p ▸ (Nat.cast_ne_zero.2 G.1.ne_zero : (p : w340002) ≠ 0).isUnit.map _) p0 fun f =>
        ((w733006 T m V p G).2.1 f).1.imp fun j i => i.map_of_comp_eq (Subring.inclusion fun f h => w269608 (w583643 f (w053239 le h)))
          (RingHom.id _) rfl
    refine ⟨⟨a, fun d => ?_⟩, fun f h => ha ⟨f, h⟩⟩
    obtain ⟨j, hj⟩ := w427540 _ fun a _ => (T.ρ a).commutes d
    have := (ha ⟨_, w269608 (w583643 _ hj)⟩).trans (e1 _ (p ^ j * d.1) (show τ' (p ^ j * algebraMap w340002 T.R d) = _ by
      simp only [map_mul, map_pow, map_natCast, w157881]))
    simp only [map_mul, map_pow, map_natCast] at this
    exact mul_left_cancel₀ (pow_ne_zero j p0) this
  obtain ⟨L, w763331, L1, L2, w556393⟩ := w582664 w358612 fun b => add_mem (pow_mem (w627132 b) p) (nsmul_mem (w087246 b) p)
  have sc : ∀ {B : Type} [CommRing B] [Algebra w340002 B] (b : T.R →ₐ[w340002] B) (t : B) j u, T.v593690 j u →
      (Polynomial.aevalTower b t).comp γ u = b u * t ^ j := fun b t j u d =>
    (congrArg (Polynomial.aevalTower b t) (g2 j u d)).trans (Polynomial.eval₂_monomial _ _)
  have key : ∀ j u, T.v593690 j u → τ' (Φ u) * h' ^ j = L (τ' u) := fun j u d => by
    refine (sc (τ'.comp Φ.toAlgHom) h' j u d).symm.trans ((sub T m V p G k hk x I τ n c.2.2 _ _ (fun f => ?_) u).trans
      (Eq.trans ?_ (sub T m V p G k hk x I τ n c.2.2 _ (L.comp τ') (fun f => (L1 _).trans (w525304 f)) u).symm))
    · exact (Polynomial.hom_eval₂ (γ f) _ constantCoeff h').trans ((congrArg₂ (fun a b => (γ f).eval₂ a b)
        (RingHom.ext fun f => (w525304 _).trans (ex f)) h3).trans (g1 f x))
    · refine congrArg (subst · (τ u)) (funext fun b => congrArg (· - _) ((sc _ _ 1 _ (m.w617143 _)).trans ?_))
      show τ' (Φ _) * h' ^ 1 = L (τ' _)
      refine Fin.cases ?_ (fun b => ?_) b
      · rw [t0, map_one, pow_one, h2]
      · rw [tb, w556393, w105579, pow_one, add_sub_cancel]
  obtain ⟨t, ht⟩ : ∃ t, t = ε ⟨h', h1⟩ := ⟨_, rfl⟩
  have w392221 : ∀ j, ∀ u ∈ m.B V A, T.v593690 j u → a (Φ u) * t ^ j = T.ev x u := fun j u b d => by
    have mem : τ' (Φ u) ∈ w176785 S _ := by
      rw [← mul_one (τ' _), ← one_pow j, ← h2, mul_pow, mul_left_comm, key j u d]
      exact mul_mem (pow_mem (w269608 (fr _).1) j) (L2 _ (w269608 (w583643 u b)))
    rw [ha _ mem, ht, ← map_pow ε, ← map_mul ε, ← w525304]
    exact e2 _ ⟨_, w269608 (w583643 u b)⟩ ((key j u d).trans (w763331 _))
  have w776711 := fun i => w392221 1 _ (w053239 le (w470140 m V i).2) (m.w617143 i)
  have w579078 : t ≠ 0 := fun z => by
    have := (w776711 (I 0)).trans x1
    rw [z, pow_one, mul_zero] at this
    exact zero_ne_one this
  have w150603 : t ∈ w340002 := by
    have := w320139 w733006 G ((Polynomial.aevalTower (a.comp Φ.toAlgHom) t).comp γ) (fun i => Set.mem_of_eq_of_mem
      ((sc _ _ 1 _ (m.w617143 i)).trans (w776711 i)) (w425014 i)) (Φ.symm (m.z (I 0)))
    rwa [sc _ _ 1 _ (w765984 (s := s⁻¹) (g := g⁻¹) (fun y f => by
      rw [← Φ.apply_symm_apply f, pb, T.w067924, smul_inv_smul, smul_inv_smul, Φ.symm_apply_apply]) (m.w617143 _)), show a.comp Φ.toAlgHom
        (Φ.symm _) = 1 from (congrArg a (Φ.apply_symm_apply _)).trans ((ha _ (t0 ▸ one_mem _)).trans (e1 _ 1
          (t0.trans (map_one C).symm))), one_mul, pow_one] at this
  have w564880 : ∀ f, a f ∈ w340002 := fun f => Φ.apply_symm_apply f ▸ w320139 w733006 G (a.comp Φ.toAlgHom) (fun i => Set.mem_of_eq_of_mem
    (eq_div_of_mul_eq (pow_ne_zero 1 w579078) (w776711 i)) (div_mem (w425014 i) (pow_mem w150603 1))) (Φ.symm f)
  have w596958 : ∀ f, w387077 V (τ f) → V.valuation ((a f - T.ev x f) / π - ∑ d : Fin T.n, coeff (.single d.succ 1) (τ f) * S₀ d) < 1 :=
    fun f h => by simpa only [← ha, w525304, t1] using w694113 ⟨_, w269608 h⟩ (ha f _ ▸ w564880 f)
  obtain ⟨y, hy⟩ := (w966180 T m _ ((T.up A o).2.1 _ ((T.up A o).2.2 g⁻¹))).2 a (c.1.2.imp fun d e => ⟨e.1, fun z => by
    have i := w583643 (m.v454453 d) (w053239 le (prod_mem fun i _ => pow_mem (w470140 m V i).2 _))
    have := w047662 w553975 (add_mem (w237795 (w596958 _ i)) (sum_mem fun d (_ : d ∈ Finset.univ) => mul_mem (i (.single d.succ 1)) (hS d).1))
    rw [sub_add_cancel, mul_div_cancel₀ _ w837908, z, zero_sub, Valuation.map_neg] at this
    exact this.ne e.2⟩)
  have w223984 : ∀ f ∈ T.v062926 A, T.ev y f = a f := fun f h => (hy f fun b k => h b k.1).symm
  have w296653 := fun f => ((w619267 T m V p G).2 A f).1.1
  refine ⟨y, (m.sep A o le x ((Units.mk0 t w579078 * s) • g • y) fun f h => ?_).imp fun b e => ⟨e.1, _, e.2⟩,
    fun i => w223984 _ (w296653 _ (w053239 le (w470140 m V i).2)).1 ▸ w564880 _, fun f h i => w223984 f h ▸ w596958 f i⟩
  obtain ⟨j, hj⟩ := w427540 f h
  obtain ⟨N, u, u1, w780697⟩ := ((w619267 T m V p G).2 A _).2 hj
  have : T.ev ((Units.mk0 t w579078 * s) • g • y) (p ^ j * f) = T.ev x (p ^ j * f) := by
    rw [w780697, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul, ← w392221 i _ (u1 i).2 (u1 i).1, mul_comm, hy _ (by
      rintro _ ⟨-, b, k, rfl⟩
      exact w995280 w454723 pb (by simpa [mul_assoc] using (w296653 _ (u1 i).2).1 b k)), pb]
    exact (u1 i).1 _ _
  simp only [map_mul, map_pow, map_natCast] at this
  exact mul_left_cancel₀ (pow_ne_zero j p0) this

end w581521.w243304.w101995
