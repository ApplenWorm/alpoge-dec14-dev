import P.M18384

set_option autoImplicit false
noncomputable section
namespace w581521.v977017
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module Polynomial
open scoped Classical
variable {L K M : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Field M] [NumberField M] {S S₁ : Set (v921748 L)}
  {T : Set (v921748 K)} {Y : Set (v921748 M)} {k i j e e' l : ℕ} {φ : w385141 K →+ w385141 L} {ψ : w385141 M →+ w385141 K}

variable (S k e T i φ) in
structure w463224 : Prop where
  a : ∀ z ∈ V T i, ∃ z' ∈ V S k, φ (w269440 z) = w269440 z'
  b : ∀ d ∈ w932892 T, w542467 S k e (φ d)
  c : ∀ v : v921748 L, ∃ w : v921748 K, (∀ n : ℕ, (n : 𝓞 L) ∈ v.asIdeal → (n : 𝓞 K) ∈ w.asIdeal) ∧
    (w.asIdeal.absNorm.Prime → v.asIdeal.absNorm.Prime ∧ φ (.single w 1) = .single v 1)
theorem w463224.comp (p : w463224 S T k i e φ) (q : w463224 T Y i j e' ψ) : w463224 S Y k j (e' * e) (φ.comp ψ) :=
  ⟨fun z m => (q.a z m).elim fun y r => (p.a y r.1).imp fun _ s => ⟨s.1, (congrArg φ r.2).trans s.2⟩, fun d m => by
    obtain ⟨z, a, c, b, r⟩ := q.b d m
    obtain ⟨y, a', s⟩ := p.a z a
    obtain ⟨x, a'', c', b', t⟩ := p.b c b
    exact ⟨y + e' • x, add_mem a' (nsmul_mem a'' _), c', b', by
      rw [AddMonoidHom.comp_apply, r, map_add, map_nsmul, s, t, map_add, map_nsmul, smul_add, mul_smul, add_assoc]⟩,
  fun v => (p.c v).elim fun w r => (q.c w).imp fun _ s => ⟨fun n m => s.1 n (r.1 n m), fun m =>
    (r.2 (s.2 m).1).imp_right (congrArg φ (s.2 m).2).trans⟩⟩
theorem w790028 (h : S ⊆ S₁) : w463224 S S₁ k k 1 (.id _) := ⟨fun z m => ⟨z, w915289 h le_rfl m, rfl⟩, fun d m =>
  ⟨0, zero_mem _, d, w741378.2 fun v q => w741378.1 m v (h q), by simp⟩, fun v => ⟨v, fun _ => id, fun m => ⟨m, rfl⟩⟩⟩

theorem w264215 [Algebra L K] [IsGalois L K] (f : S.Finite) (h : ∀ (w : v921748 K) (n : ℕ), w807418 L w ∉ S →
    w.asIdeal.absNorm = (w807418 L w).asIdeal.absNorm ^ n → w542467 S k e (.single (w807418 L w) n)) : ∃ i φ, w463224 (K := K) S (w807418 L ⁻¹' S) k i e φ := by
  obtain ⟨φ, e1⟩ : ∃ φ : w385141 K →+ w385141 L, ∀ w, φ (.single w 1) = w175369 (w.asIdeal.relNorm (𝓞 L)) :=
    ⟨Finsupp.liftAddHom fun w => zmultiplesHom _ (w175369 (w.asIdeal.relNorm (𝓞 L))), by simp⟩
  have e2 : ∀ w : v921748 K, ∃ n : ℕ, w.asIdeal.absNorm = (w807418 L w).asIdeal.absNorm ^ n ∧ φ (.single w 1) = .single (w807418 L w) n := fun w => by
    have := w.isMaximal
    have := (w807418 L w).isMaximal
    have : w.asIdeal.LiesOver (w807418 L w).asIdeal := ⟨rfl⟩
    have q := Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (w807418 L w).asIdeal
    exact ⟨_, by rw [← map_pow, ← q, Ideal.absNorm_relNorm], by rw [e1, q, w967870]⟩
  have w694113 : ∀ I : Ideal (𝓞 K), I ≠ 0 → φ (w175369 I) = w175369 (I.relNorm (𝓞 L)) := fun I =>
    UniqueFactorizationMonoid.induction_on_prime I (absurd rfl) (fun x u _ => by
      have o : ∀ (F : Type) [Field F] [NumberField F], w175369 (1 : Ideal (𝓞 F)) = 0 := fun F _ _ =>
        left_eq_add.1 ((congrArg w175369 (mul_one 1)).symm.trans (w623059 one_ne_zero one_ne_zero))
      rw [isUnit_iff_eq_one.1 u, map_one, o, o, map_zero]) fun a p z q r _ => by
      rw [map_mul, w623059 q.ne_zero z, w623059 (mt Ideal.relNorm_eq_bot_iff.1 q.ne_zero) (mt Ideal.relNorm_eq_bot_iff.1 z), map_add, r z,
        ← e1 ⟨p, Ideal.isPrime_of_prime q, q.ne_zero⟩, ← Nat.cast_one, ← w967870, pow_one]
  have w033666 : ∀ a p, φ (w269440 (v933449 a p)) = w269440 (v558972 L (v933449 a p)) := fun a p => by
    rw [w727629, w694113 _ (mt Ideal.span_singleton_eq_bot.1 p), Ideal.relNorm_singleton, ← w727629 (mt Algebra.intNorm_eq_zero.1 p)]
    exact congrArg w269440 (w931046 (Algebra.algebraMap_intNorm (K := L) (L := K) a))
  obtain ⟨ρ, o⟩ := w243900 f (fun _ => k) 0
  obtain ⟨i, q⟩ := v616128 (w850761 (algebraMap L K) f) fun w => w127435 (v := w) (w004220 (up K ρ))
  refine ⟨i, φ, fun z m => ⟨v558972 L z, fun v t => ?_, ?_⟩, fun d m => gen (H := AddSubgroup.comap φ
    { carrier := {d | w542467 S k e d}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
      add_mem' := fun ⟨x, a, c, b, r⟩ ⟨y, a', c', b', r'⟩ => ⟨x + y, add_mem a a', c + c', add_mem b b', by
        rw [r, r', map_add, smul_add, add_add_add_comm]⟩
      neg_mem' := fun ⟨x, a, c, b, r⟩ => ⟨-x, neg_mem a, -c, neg_mem b, by rw [r, map_neg, smul_neg, neg_add]⟩ })
    fun w t => (e2 w).elim fun n r => (congrArg (w542467 S k e) r.2).mpr (h w n (mt (w741378.1 m w) t) r.1), fun v => ?_⟩
  · obtain ⟨w, rfl⟩ := w761042 (algebraMap L K) v
    have : up K (v558972 L z) ∈ V (w807418 L ⁻¹' S) i := by rw [w555023]; exact sum_mem fun g _ => w087463 g m
    rw [← v323729.1 (o _ t).1, ← div_lt_one₀ (zero_lt_iff.2 (w127435 (w004220 ρ))), ← map_div₀, ← (w915065 _ w _).1, map_div₀, map_div₀,
      map_sub, map_one]
    exact (div_lt_one₀ (zero_lt_iff.2 (w127435 (w004220 (up K ρ))))).2 ((this w t).trans_le (q w t))
  · obtain ⟨a, p, b, q, rfl⟩ := w348245 z
    simp only [map_sub, w033666]
  · obtain ⟨w, rfl⟩ := w761042 (algebraMap L K) v
    obtain ⟨n, r, s⟩ := e2 w
    refine ⟨w, fun n m => Set.mem_of_eq_of_mem (map_natCast (algebraMap (𝓞 L) (𝓞 K)) n).symm m, fun m => ?_⟩
    obtain rfl := (r ▸ m).eq_one_of_pow
    exact ⟨(r.trans (pow_one _)) ▸ m, s⟩

theorem w957403 (v : v921748 L) {x : w141995 L} (m : x ∈ U {v}) : (v.asIdeal.absNorm - 1) • x ∈ V {v} 0 := by
  obtain ⟨g, -, a, b⟩ := w093081 v
  obtain ⟨n, c⟩ := a x m
  exact w836718 (by rw [smul_sub, mul_smul, sub_add_cancel]) 
    (add_mem (nsmul_mem c (v.asIdeal.absNorm - 1)) ((b ((v.asIdeal.absNorm - 1) * n)).2 (dvd_mul_right _ n)))
theorem w276048 (p : l.Prime) {ζ : L} (z : IsPrimitiveRoot ζ l) (ι : L →+* K) (w : v921748 K) (h : w161593 (v163401 ι w) l = 1) {a : w141995 L}
    (m : a ∈ U {v163401 ι w}) (n : a ∉ V {v163401 ι w} 0 ⊔ v031281 l) {α : w141995 K} (e : l • α = w656176 ι a) {f : ℕ}
    (r : w.asIdeal.absNorm = (v163401 ι w).asIdeal.absNorm ^ f) : l ∣ f := by
  obtain ⟨t, q⟩ : l ∣ (v163401 ι w).asIdeal.absNorm - 1 := z.dvd_of_pow_eq_one _ (by_contra fun c =>
    (w957403 _ (x := mk ζ (z.ne_zero p.ne_zero)) (fun v _ => w733495.2 (w319515 _ p.ne_zero ((congrArg _ z.1).trans (map_one _)))) _ rfl).not_ge
      (h.ge.trans ((w569478 _ p.ne_zero (by rw [pow_right_comm, z.1, one_pow]) c).trans_eq (by rw [w274853]; rfl))))
  have q0 := mt Ideal.absNorm_eq_zero_iff.1 (v163401 ι w).ne_bot
  have w087246 := mt Ideal.absNorm_eq_one_iff.1 (v163401 ι w).isPrime.ne_top
  obtain ⟨g, -, a1, a2⟩ := w093081 (v163401 ι w)
  obtain ⟨s, c⟩ := a1 a m
  have y := w957403 w (x := α) (fun v i => i ▸ (smul_eq_zero.1 ((map_nsmul _ _ _).symm.trans
    (e ▸ (w371528 ι w a).2 (m _ rfl)))).resolve_left p.ne_zero) w rfl
  rw [r, show (v163401 ι w).asIdeal.absNorm = l * t + 1 by omega, ← geom_sum_mul_add, Nat.add_sub_cancel, mul_comm l, ← mul_assoc,
    mul_smul, e, ← map_nsmul] at y
  generalize hs : ∑ i ∈ Finset.range f, (t * l + 1) ^ i = σ at y
  have y : (σ * t) • a ∈ V {v163401 ι w} 0 := fun v i => i ▸ (w915065 ι w _).1.1 (by rw [map_sub, map_one]; exact y)
  have d := (a2 (σ * t * s)).1 (w836718 (by rw [smul_sub, mul_smul _ s, sub_sub_cancel]) (sub_mem y (nsmul_mem c (σ * t))))
  rw [q, mul_right_comm, Nat.mul_dvd_mul_iff_right (Nat.pos_of_ne_zero (by rintro rfl; omega)), p.dvd_mul] at d
  have d := d.resolve_right fun ⟨b, i⟩ => n (w487940.2 ⟨b • g, by rwa [← mul_smul, ← i]⟩)
  simpa [← hs, ← ZMod.natCast_eq_zero_iff] using d
theorem w883369 (s : Finset L[X]) (h : ∀ f ∈ s, 0 < f.degree) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K)
    (_ : IsGalois L K), ∀ f ∈ s, ∃ x, (f.map (algebraMap L K)).eval x = 0 :=
  ⟨(∏ f ∈ s, f).SplittingField, _, .of_module_finite L _, _, ⟨⟩, fun f m => ((SplittingField.splits _).of_dvd (map_ne_zero
    (Finset.prod_ne_zero_iff.2 fun f m => ne_zero_of_degree_gt (h f m))) (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ m))).exists_eval_eq_zero
      (by rw [degree_map]; exact (h f m).ne')⟩

theorem v407508 (e : ℕ) : e ≠ 0 → ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (S : Set (v921748 L)) (k : ℕ), S.Finite →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (T : Set (v921748 K)) (i : ℕ) (φ : w385141 K →+ w385141 L), T.Finite ∧ w463224 S T k i e φ := by
  induction e using induction_on_primes with
  | zero => exact absurd rfl
  | one => exact fun _ L _ _ _ S k f => ⟨L, _, _, S, k, _, f, w790028 subset_rfl⟩
  | prime_mul l e p ih =>
    intro z L _ _ _ S k f
    obtain ⟨F, _, _, _, _, r⟩ := w883369 {cyclotomic l L} (by simpa using degree_cyclotomic_pos l L p.pos)
    obtain ⟨ζ, r⟩ := r _ (Finset.mem_singleton_self _)
    rw [map_cyclotomic] at r
    have r := (isRoot_cyclotomic_iff_charZero p.pos).1 r
    have := isTotallyComplex_of_algebra L F
    obtain ⟨i, φ, m1⟩ := w264215 (K := F) (k := k) (e := 1) f fun w n q _ => ⟨0, zero_mem _, _,
      w741378.2 fun v t => Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem t q), by rw [map_zero, zero_add, one_smul]⟩
    obtain ⟨B, w747348, w583709⟩ := w835813 F
    choose π w583709 using fun P => w583709 (.single P 1)
    obtain ⟨S₁, s1, s2, w624511, w886459⟩ : ∃ S₁ : Set (v921748 F), S₁.Finite ∧ w807418 L ⁻¹' S ⊆ S₁ ∧ B ⊆ S₁ ∧ ∀ v ∉ S₁, w161593 v l = 1 :=
      ⟨_, ((w850761 _ f).union w747348).union (w269440 (mk (l : F) (Nat.cast_ne_zero.2 p.ne_zero))).hasFiniteSupport, fun _ m => .inl (.inl m),
        fun _ m => .inl (.inr m), fun v m => (w733495 (x := mk _ _)).1 (by_contra fun q => m (.inr q))⟩
    obtain ⟨A, a1, a2, a3⟩ := v233583 p r s1 w886459 π (fun P v m => w583709 P v fun q => m (w624511 q)) i
    obtain ⟨K, _, _, _, _, t⟩ := w883369 (a1.toFinset.image fun a => X ^ l - C (u a)) (Finset.forall_mem_image.2 fun a _ => by
      rw [degree_X_pow_sub_C p.pos]; exact Nat.cast_pos.2 p.pos)
    have := isTotallyComplex_of_algebra F K
    obtain ⟨j, ψ, w066881⟩ := w264215 (K := K) (k := i) (e := l) s1 fun w n q y => by
      by_cases c : ∀ a ∈ A, a ∈ V {w807418 F w} 0 ⊔ v031281 l
      · obtain ⟨x, c1, d, c2, w915672⟩ := a3 _ q c
        exact ⟨n • x, nsmul_mem c1 n, n • d, nsmul_mem c2 n, by
          rw [map_nsmul, smul_comm, ← smul_add, ← w915672, Finsupp.smul_single, nsmul_one]⟩
      obtain ⟨a, c⟩ := not_forall.1 c
      obtain ⟨c1, c2⟩ := Classical.not_imp.1 c
      obtain ⟨α, w915672⟩ := t _ (Finset.mem_image_of_mem _ (a1.mem_toFinset.2 c1))
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at w915672
      obtain ⟨b, rfl⟩ := w276048 p r _ w (w886459 _ q) (fun _ g => g ▸ a2 c1 _ q) c2 (α := mk α fun g => w004220 (up K a)
        (w915672.symm.trans (by rw [g, zero_pow p.ne_zero]))) (w931046 ((w274853 _ _).trans w915672)) y
      exact ⟨0, zero_mem _, .single (w807418 F w) b, w741378.2 fun v t => Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem t q), by simp⟩
    obtain ⟨M, _, _, Y, n, χ, w223984, w894543⟩ := ih (right_ne_zero_of_mul z) K _ j (w850761 _ s1)
    exact ⟨M, _, _, Y, n, _, w223984, by simpa only [mul_one, mul_comm e] using ((m1.comp (w790028 s2)).comp w066881).comp w894543⟩

variable (K) in
theorem v957260 : ∃ f : ℤ[X], f.Monic ∧ ∀ p : ℕ, p.Prime → (f.map (Int.castRingHom (ZMod p))).Splits → ∀ w : v921748 K,
    (p : 𝓞 K) ∈ w.asIdeal → w.asIdeal.absNorm = p := by
  let b := RingOfIntegers.basis K
  have m := monic_prod_of_monic Finset.univ _ fun i _ => minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℤ) (b i))
  refine ⟨_, m, fun p q s w h => ?_⟩
  have := Fact.mk q
  have := w.isPrime
  have := (CharP.charP_iff_prime_eq_zero q).2 ((map_natCast _ p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 h))
  let ι := ZMod.castHom dvd_rfl (𝓞 K ⧸ w.asIdeal) (n := p)
  refine (Nat.card_eq_of_bijective ι ⟨ι.injective, fun y => ?_⟩).symm.trans (Nat.card_zmod p)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← b.sum_repr y, map_sum]
  refine sum_mem (S := ι.range) fun i _ => ?_
  rw [map_zsmul]
  refine zsmul_mem (s.mem_range_of_isRoot (m.map _).ne_zero ?_) _
  rw [Polynomial.map_map, IsRoot, eval_map, RingHom.ext_int (ι.comp _) ((Ideal.Quotient.mk _).comp (algebraMap ℤ _)), ← hom_eval₂,
    ← aeval_def, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval _ _), map_zero]

variable (L) in
theorem w717100 [IsTotallyComplex L] {m : ℕ} (z : 0 < m) : ∃ (N : ℕ) (f : ℤ[X]), 0 < N ∧ f.Monic ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    (f.map (Int.castRingHom (ZMod p))).Splits → ∀ v : v921748 L, (p : 𝓞 L) ∈ v.asIdeal →
      ∃ a, Ideal.span {a} = v.asIdeal ∧ (m : 𝓞 L) ∣ a - 1 := by
  have m0 : (m : L) ≠ 0 := Nat.cast_ne_zero.2 z.ne'
  have s := (w269440 (mk _ m0)).hasFiniteSupport
  obtain ⟨k, d⟩ := v616128 s fun v => w127435 (v := v) m0
  obtain ⟨h, h0, c⟩ := v157470 L
  obtain ⟨K, _, _, T, i, φ, t, o⟩ := v407508 _ (mul_ne_zero (v165967 s k) h0) L _ k s
  obtain ⟨f, f1, f2⟩ := v957260 K
  refine ⟨∏ w ∈ t.toFinset, w.asIdeal.absNorm, f, Finset.prod_pos fun w _ => Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot), f1, fun p q n r v a => ?_⟩
  obtain ⟨w, w247127, w187560⟩ := o.c v
  have e := f2 p q r w (w247127 p a)
  obtain ⟨y, w223984, g, g1, b⟩ := o.b (.single w 1) (w741378.2 fun x j => Finsupp.single_eq_of_ne fun i =>
    n (e ▸ Finset.dvd_prod_of_mem _ (t.mem_toFinset.2 (i ▸ j))))
  obtain ⟨x, j⟩ := c g
  rw [(w187560 (e ▸ q)).2, mul_smul, ← j, ← map_nsmul, ← map_add] at b
  have y2 := add_mem w223984 (AddSubgroup.nsmul_relIndex_mem _ (show x ∈ U _ from fun v i => (DFunLike.congr_fun j v).trans
    ((Finsupp.smul_apply _ _ _).trans (smul_eq_zero_of_right h (w741378.1 g1 v i)))))
  generalize y + (_ : ℕ) • x = y at b y2
  have b : ∀ t, w161593 t (u y) = if v = t then exp (-1) else 1 := fun t => by
    rw [v994837, ← w534197, ← b, Finsupp.single_apply]; split_ifs <;> rfl
  obtain ⟨α, i⟩ := mem_integers_of_valuation_le_one L (u y) fun t => (b t).trans_le (by split_ifs; exacts [w780557 1, le_rfl])
  have w396367 : ∀ β γ : 𝓞 L, w271445 β ≠ 0 → (∀ t, w161593 t (w271445 γ) ≤ w161593 t (w271445 β)) → β ∣ γ := fun β γ n q =>
    (mem_integers_of_valuation_le_one L (w271445 γ / w271445 β) fun t => (map_div₀ _ _ _).trans_le
      ((div_le_one₀ (zero_lt_iff.2 (w127435 n))).2 (q t))).imp fun δ r => RingOfIntegers.coe_injective (by
        rw [map_mul, r, mul_div_cancel₀ _ n])
  refine ⟨α, le_antisymm ((Ideal.span_singleton_le_iff_mem _).2 (pow_one v.asIdeal ▸ w951490.1 (i ▸ ((b v).trans (if_pos rfl)).le)))
    fun γ g => Ideal.mem_span_singleton.2 (w396367 _ _ (i ▸ w004220 y) fun t => ?_), w396367 _ _ m0 fun t => ?_⟩
  · rw [i, b]
    split_ifs with q
    exacts [(w951490 (k := 1)).2 (by rwa [pow_one, ← q]), w554971 γ]
  · by_cases q : v121985 t (mk _ m0) = 0
    · exact (w554971 _).trans (w733495.1 q).ge
    · rw [map_sub, map_one, i]; exact (y2 t q).le.trans (d t q)

end w581521.v977017
