import P.M09421
import P.M27404
import P.M27027

namespace w595962

open w807688 NumberField w242173.K w123946 Matrix

variable {g k q n r s : ℕ} {F F' : V (Fin g) → ℂ}

section
variable {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ} {σ : Γ} {a a' : w811617 (Fin g)}

private theorem w343118 (hq : Even q) (h' : w463289 X.Ω X.lattice q F')
    (c : w276763 σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice) (h : w492574 (X.action σ) n a a') :
    σ.1 (F (v382633 a)) = F' (v382633 a') := by
  have n₁ : 2 * n ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := X.w292467 σ n₁ a
  obtain ⟨l, hl, rfl⟩ := h.v305604 (hx.mono n₁ (dvd_mul_left _ _)) n₀
  obtain ⟨z, hz⟩ := X.w334296 hl (h.v891801 n₀ ha)
  obtain ⟨q, rfl⟩ := hq
  rw [X.w134051 h' c n₀ ha hx, ← congrFun (h'.2 _ (nsmul_mem hl n)) (v382633 a'), v159054, w519803, w591926, w545593,
    ← w436927, hz, w561525.w001669 (t := 0) (q * z) (by push_cast; ring), w561525.w287139, one_mul]

private theorem w285176 (hr : 2 ≤ r) (h : Continuous F)
    (z : ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (v382633 a) = 0) : F = 0 := by
  refine h.ext_on (s := {x | F x = 0}) (Metric.dense_iff.2 fun x ε ε₀ => ?_) continuous_zero fun _ => id
  have k₀ : (0 : ℝ) < k := Nat.cast_pos.2 X.ne_zero.bot_lt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (k / ε) (Nat.one_lt_cast.2 hr : (1 : ℝ) < r)
  have m₀ : (0 : ℝ) < r ^ j := by positivity
  have key (y : ℝ) : dist ((r ^ j : ℝ)⁻¹ * (k * ⌊r ^ j / k * y⌋)) y < ε := by
    rw [dist_comm, Real.dist_eq, show y - _ = k / r ^ j * Int.fract (r ^ j / k * y) by rw [Int.fract]; field_simp,
      abs_of_nonneg (mul_nonneg (by positivity) (Int.fract_nonneg _))]
    exact (mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)).trans ((div_lt_comm₀ ε₀ m₀).1 hj)
  refine ⟨_, ?_, z j (((r ^ j : ℕ) : ℚ)⁻¹ • k • w647555 (fun i => ⌊r ^ j / k * x.1 i⌋, fun i => ⌊r ^ j / k * x.2 i⌋))
    (by rw [w246012 (by positivity)]; exact X.exponent _ (w361434 _))⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor <;> exact (dist_pi_lt_iff ε₀).2 fun i => by simpa [v382633, w647555] using key _

end

variable {K : w870640} [NumberField K] {e : w340002 →+* ℂ} {X : w544855 g k (w807688.v050344 (e '' K))} {p : ℕ} [Fact p.Prime]
  {ι : w340002 →+* PadicAlgCl p}

private theorem w719150 (s₀ : s ≠ 0) (hs : Even s) (cont : X.v218822 e) {κ : ℂ} (w568087 : κ ≠ 0)
    (hκ : ∀ a, κ * w385834 X.Ω (v382633 a) ∈ (v942309 ι).toSubring.map e) : ∃ (n : ℕ) (Φ : Fin n → V (Fin g) → ℂ),
      (∀ i, w463289 X.Ω X.lattice (s ^ 2) (Φ i) ∧ (∀ σ, w276763 σ.1 (X.action σ) (Φ i) (Φ i)) ∧
        ∀ a, Φ i (v382633 a) ∈ (v942309 ι).toSubring.map e) ∧
      w168773 X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range Φ) := by
  classical
  obtain ⟨ρ, conj, w144029⟩ := X.w917216 s₀ hs
  obtain ⟨ε, hε⟩ := w357067.K.w286251 e
  let G (b : {b : w529675 (Fin g) (s * k) // w888744 X.lattice s (w837989 b)}) : w168773 X.Ω X.lattice (s ^ 2) :=
    κ • ⟨_, X.w276911 hs b.2⟩
  have span : w168773 X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range fun b => (G b).1) := fun F h => by
    obtain ⟨c, c₀, rfl, -⟩ := X.w454350 s₀ hs h
    refine sum_mem fun b _ => ?_
    by_cases d : w888744 X.lattice s (w837989 b)
    · exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ w568087).1 (Submodule.subset_span ⟨⟨b, d⟩, rfl⟩))
    · rw [c₀ b d, zero_smul]
      exact zero_mem _
  have root (t : ℚ) : ε t ∈ v942309 ι := ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := 2 * t.den) (by
    positivity)).1 (by
      rw [← norm_pow, ← map_pow, show ε t ^ _ = 1 from e.injective (by
        rw [map_pow, hε, map_one, ← zpow_natCast, ← w368857, w561525.w001669 (t := 0) t.num (by
          push_cast
          rw [Rat.cast_def]
          field_simp
          ring), w561525.w287139]), map_one, norm_one])).le
  choose y y₁ y₂ using fun b a => show (G b).1 (v382633 a) ∈ (v942309 ι).toSubring.map e by
    convert mul_mem (show _ ∈ Subring.map e _ from ⟨_, root (w419095 (w837989 b.1) (s • a)), rfl⟩) (hκ (s • a + w837989 b.1)) using 1
    rw [hε, mul_left_comm, w519803, ← Complex.ofReal_ratCast, ← w591926, w882731]
    simp [G, v412643, v159054]
  have N₀ : s ^ 2 * k ^ 2 ≠ 0 := by have := X.ne_zero; positivity
  choose a a₁ a₂ using fun b => show ∃ a, (s ^ 2 * k ^ 2) • a ∈ X.lattice ∧ (G b).1 (v382633 a) ≠ 0 by
    by_contra! h
    exact smul_ne_zero w568087 (w554083 X.w499241 s₀ _) (X.w803867 s₀ hs (G b).2 h)
  obtain ⟨S, hS⟩ := cont (2 * (s ^ 2 * k ^ 2) ^ 2) (by positivity)
  let L := IntermediateField.adjoin ℚ (S ∪ Set.range fun b => y b (a b) : Set w340002)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).1 x).isIntegral
  have : NumberField L := {}
  obtain ⟨ω, low, orbit, fix⟩ := w589780 (e.comp (algebraMap L w340002)) (le_max_left _ _) (le_max_right _ _)
  obtain ⟨m, -, t, ht⟩ := w578874 (Γ := w807688.v050344 (e '' K))
    ((Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans orbit)
  replace ht := fun b => ht _ (fun σ => ρ σ) (fun σ τ w => by rw [map_mul]; rfl) w144029 (G b) fun σ h => by
    have w560527 := hS σ fun z m => fix _ h ⟨z, IntermediateField.subset_adjoin _ _ (.inl m)⟩
    obtain ⟨d, -, hd⟩ := X.w376132 s₀ hs w560527
    have q : ρ σ (G b) = (σ.1 κ * d / κ) • G b := Subtype.ext (X.w731617 (ρ σ (G b)).2
      ((σ.1 κ * d / κ) • G b).2 (conj σ _) (by simpa [G, smul_smul, w568087] using (hd _ b.2).smul κ))
    have v := X.w134051 (ρ σ (G b)).2 (conj σ _) N₀ (a₁ b) (w560527 _ (by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq (_ * _), ← mul_assoc, mul_nsmul,
        w246012 (by positivity)]
      exact a₁ b))
    have u : σ.1 (e (y b (a b))) = e (y b (a b)) :=
      fix _ h ⟨_, IntermediateField.subset_adjoin _ _ (.inr ⟨b, rfl⟩)⟩
    rw [y₂] at u
    rw [q, u] at v
    exact q.trans (by rw [(mul_eq_right₀ (a₂ b)).1 v.symm, one_smul])
  have scale (Ψ : w168773 X.Ω X.lattice (s ^ 2)) (h : ∀ a, IsAlgebraic ℚ (Ψ.1 (v382633 a))) :
      ∃ N : ℕ, N ≠ 0 ∧ ∀ a, N * Ψ.1 (v382633 a) ∈ (v942309 ι).toSubring.map e := by
    choose z hz using fun a => w673185 e (h a)
    have : z ∈ Submodule.span w340002 (Set.range y) := by
      refine w976926 e ?_
      rw [show e ∘ z = LinearMap.funLeft ℂ ℂ v382633 Ψ.1 from funext hz]
      refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (span Ψ.2))
      rintro _ ⟨b, rfl⟩
      exact Submodule.mem_comap.2 (Submodule.subset_span ⟨_, ⟨b, rfl⟩, funext (y₂ b)⟩)
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (∑ b, ‖ι (c b)‖) (w217432.w711555.w459553 (p := p))
    refine ⟨p ^ j, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, fun a => ⟨(p ^ j : ℕ) * (∑ b, c b • y b) a, ?_, by
      rw [map_mul, map_natCast, hz]⟩⟩
    change _ ∈ v942309 ι
    rw [Finset.sum_apply, Finset.mul_sum]
    refine sum_mem fun b _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    refine mul_mem (w584839.2 ?_) (y₁ b a)
    rw [map_mul, map_natCast, norm_mul, Nat.cast_pow, norm_pow, w217432.w711555.v919161, inv_pow,
      inv_mul_le_one₀ (pow_pos (one_pos.trans w217432.w711555.w459553) _)]
    exact (Finset.single_le_sum (fun b _ => norm_nonneg (ι (c b))) (Finset.mem_univ b)).trans hj.le
  choose N N₁ N₂ using fun x : _ × Fin m => scale (∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)) fun a' => by
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((low.map _).v021012.pow _).mul ?_
    obtain ⟨n, n₀, h⟩ := X.w385762 a'
    obtain ⟨u, u₁, w188269⟩ := X.w351678 (t j) (n := 2 * n) (by positivity) a'
    rw [← X.w134051 (ρ _ (G x.1)).2 (conj _ _) n₀ (w188269 n h) u₁, ← y₂]
    exact ((AlgebraicClosure.isAlgebraic ℚ).1 _).algHom ((t j).1.toRingHom.comp e).toRatAlgHom
  refine ⟨_, (fun x => ((N x : ℂ) • ∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)).1) ∘ (Fintype.equivFin _).symm,
    (Fintype.equivFin _).surjective.forall.2 fun x => ?_, span.trans (Submodule.span_le.2 ?_)⟩
  · rw [Function.comp_apply, Equiv.symm_apply_apply]
    refine ⟨Subtype.prop (p := (· ∈ w168773 X.Ω X.lattice (s ^ 2))) _, fun σ => ?_, N₂ x⟩
    convert conj σ _ using 2
    rw [w144029, map_natCast]
    exact congrArg _ ((ht x.1).1 x.2 σ).symm
  rintro _ ⟨b, rfl⟩
  rw [(Fintype.equivFin _).symm.surjective.range_comp]
  refine Submodule.mem_comap (f := Submodule.subtype _).1 (Submodule.span_le.2 ?_ (ht b).2)
  rintro _ ⟨i, rfl⟩
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℂ).2 (N₁ (b, i)))).1
    (Submodule.mem_comap.2 (Submodule.subset_span ⟨(b, i), rfl⟩))

theorem w496358 : w705380 := by
  rintro K _ e g k X w E r s π hr s₀ hs w403806 w420516 cont ⟨κ, w568087, hκ⟩
  have r₀ (j) : r ^ j ≠ 0 := by positivity
  have lift (γ : v419327 K) : ∃ σ : w807688.v050344 (e '' K), ∀ z, σ.1 (e z) = e (γ.1 z) :=
    (w239205.T.w141057 e γ.1).elim fun σ h => ⟨⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [h, γ.2 x m]⟩, h⟩
  have fix {d F} (hd : Even d) (h : w463289 X.Ω X.lattice d F) (c : ∀ σ, w276763 σ.1 (X.action σ) F F) {j a}
      (ha : r ^ j • a ∈ X.lattice) {z} (hz : F (v382633 a) = e z) (γ : v419327 K) (f : w963085 E.e 1 γ.1) : γ.1 z = z := by
    obtain ⟨σ, hσ⟩ := lift γ
    refine e.injective ((hσ z).symm.trans (hz ▸ w343118 hd h (c σ) (r₀ j) ha (w420516 σ _ hσ f (j + j) _ ?_)))
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, pow_add, mul_nsmul, w246012 (r₀ j)]
  refine ⟨?_, fun d F hd h c j a ha z hz lt => ?_⟩
  · obtain ⟨n, Φ, hΦ, span⟩ := w719150 s₀ hs cont w568087 hκ
    have ev := hs.pow_of_ne_zero two_ne_zero
    choose v v₁ v₂ using fun (t : {a // ∃ j, r ^ j • a ∈ X.lattice}) i => (hΦ i).2.2 t
    obtain ⟨m, A, B, rat, back, dual⟩ := w758815 E e v₁ (fun γ ⟨a, j, ha⟩ => by
      obtain ⟨σ, hσ⟩ := lift γ
      obtain ⟨a', h⟩ := X.w292467 σ (r₀ j) a
      exact ⟨⟨a', j, h.v891801 (r₀ j) ha⟩, funext fun i => e.injective (by
        rw [Function.comp_apply, ← hσ, v₂, v₂, w343118 ev (hΦ i).1 ((hΦ i).2.1 σ) (r₀ j) ha h])⟩)
      fun γ f t i => t.2.elim fun _ ha => fix ev (hΦ i).1 (hΦ i).2.1 ha (v₂ t i).symm γ f
    have form (l) : ∑ i, e (A l i) • Φ i ∈ w168773 X.Ω X.lattice (s ^ 2) :=
      sum_mem fun i _ => Submodule.smul_mem _ _ (hΦ i).1
    have val (l t) : e ((A *ᵥ v t) l) = (∑ i, e (A l i) • Φ i) (v382633 t) := by simp [mulVec, dotProduct, v₂]
    refine ⟨m, _, ⟨form, fun l j a ha => ⟨_, (back ⟨a, j, ha⟩).2 l, val _ _⟩, fun F h => ?_⟩, fun σ l =>
      Finset.sum_induction _ (fun F => w276763 σ.1 (X.action σ) F F) (fun _ _ => .add)
        (fun _ => ⟨1, one_ne_zero, fun _ _ => map_zero _⟩) fun i _ => ?_⟩
    · generalize hψ : (fun l => ∑ i, e (A l i) • Φ i) = ψ
      simp only [congrFun hψ] at form val ⊢
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v := ψ)).1 (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun l => e (B i l), sub_eq_zero.1
          (w285176 (X := X) hr (sub_mem (sum_mem fun l _ => Submodule.smul_mem _ _ (form l))
            (show _ ∈ w168773 _ _ _ from (hΦ i).1)).1.v887515 fun j a ha => ?_)⟩
        rw [Pi.sub_apply, ← v₂ ⟨a, j, ha⟩, ← (back _).1, mulVec, dotProduct, map_sum]
        simp [val]) (span h))
      exact ⟨c, rfl, fun q => dual c fun t => t.2.elim fun j ha => by
        simpa only [dotProduct, Function.comp, val, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using q j _ ha⟩
    · simpa only [σ.2 _ ⟨_, rat l i, rfl⟩] using ((hΦ i).2.1 σ).smul (e (A l i))
  obtain ⟨u, hu⟩ := w217432.w711555.w847113 K E.p E.e z (fix hd h c ha hz)
  have val {a : K} : a ∈ w461946 w ↔ ‖E.e a‖ ≤ 1 := v790910.w248003.v570682 ⟨E.p, E.e, E.above⟩
  obtain ⟨b, hb⟩ : (show w461946 w from π) ∣ ⟨u, val.2 (hu ▸ lt.le)⟩ := by
    rw [← Ideal.mem_span_singleton, ← Irreducible.maximalIdeal_eq (R := w461946 w) w403806]
    refine fun q => q.exists_right_inv.elim fun b hb => (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) lt
      (val.1 b.2)).ne ?_
    rw [hu, ← norm_mul, ← map_mul, show (u : w340002) * _ = 1 from congrArg (fun x : w461946 w => ((x : K) : w340002)) hb,
      map_one, norm_one]
  refine ⟨z / (π : K), w584839.2 ?_, by rw [map_div₀, hz]⟩
  rw [map_div₀, norm_div, hu, show (u : w340002) = (π : K) * (b : K) from congrArg (fun x : w461946 w => ((x : K) : w340002)) hb,
    map_mul, norm_mul]
  exact div_le_one_of_le₀ (mul_le_of_le_one_right (norm_nonneg _) (val.1 b.2)) (norm_nonneg _)

end w595962
