import P.M75688
import P.M48566
import P.M88735

namespace w595962

open w807688 NumberField IntermediateField w217432.w711555

variable {L : w870640} [NumberField L] {p n : ℕ}

private theorem w055061 [Fact p.Prime] (h : ¬ (p : ℤ) ∣ discr L) (ι : w340002 →+* PadicAlgCl p) {γ : RingAut w340002}
    {z : w340002} (hz : z ∈ L) (ne : γ z ≠ z) :
    ∃ i, 1 ≤ ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖ := by
  obtain ⟨y, hy⟩ := w212589 (w985817 h) (ι.comp ((γ : w340002 →+* w340002).comp (algebraMap L w340002)))
    (ι.comp (algebraMap L w340002)) fun e => ne (ι.injective (RingHom.congr_fun e ⟨z, hz⟩))
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖)
    (have := (RingOfIntegers.basis L).index_nonempty; Finset.univ_nonempty)
  let j := algebraMap (𝓞 L) w340002
  exact ⟨i, (hy.trans_eq (one_mul _)).trans (w358873 ((ι.comp ((γ : w340002 →+* w340002).comp j)).toAddMonoidHom -
    (ι.comp j).toAddMonoidHom) (norm_nonneg _) (fun k => (congrArg norm (map_sub ι _ _)).ge.trans
      (hi k (Finset.mem_univ k))) y)⟩

theorem w788670 : w030554 := fun L _ n => by
  refine ⟨fun h p hp hn c => ?_, fun h z hz p hp ι γ hn f => by_contra fun ne => ?_⟩
  · have := Fact.mk hp
    have : NumberField (⊥ : w870640) := {}
    refine w814108.w421137 (K := ⊥) (fun c => ?_) (fun w hw γ ⟨E, f⟩ z hz => h z hz E.p E.e γ.1
      (hn.trans_eq ((Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 (Int.natCast_dvd_natCast.1
        ((v790910.v200799.w093269 ⟨E.p, E.e, E.above⟩ _).1 hw))).symm) f) (Int.natCast_dvd.1 c)
    rw [discr_eq_discr_of_algEquiv _ (botEquiv ℚ w340002), discr_rat] at c
    exact hp.not_dvd_one c
  obtain ⟨i, hi⟩ := w055061 (h p hp.out hn) ι hz ne
  exact hi.not_gt (by simpa using f _ (w265827 (ι.comp (algebraMap L w340002)) _))

private theorem v263823 [hp : Fact p.Prime] (h : (p : ℤ) ∣ discr L) : ∃ (x y : 𝓞 L) (k : ℕ)
    (ι : L →+* PadicAlgCl p), y * p = x ^ (k + 1) ∧ ‖(p : PadicAlgCl p)‖ < ‖ι x‖ := by
  by_contra! c
  have hu : w217432.w334899 L p := fun ι z hz => by
    have le : (Ideal.span {(p : 𝓞 L)}).radical ≤ (v113605 ι).asIdeal := (v113605 ι).isPrime.isRadical.radical_le_iff.2
      ((Ideal.span_singleton_le_iff_mem _).2 ((w483653 ι).2 dvd_rfl))
    obtain ⟨x, ⟨k, hk⟩, hx⟩ := SetLike.not_le_iff_exists.1 fun s : (Ideal.span {(p : 𝓞 L)}).radical ≤
        (v113605 ι).asIdeal ^ 2 => by
      obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.2 s
      have I₀ : I ≠ 0 := by
        rintro rfl
        simpa [hp.out.ne_zero] using Ideal.le_radical.trans hI.le
      have : (v113605 ι).asIdeal * I ≤ (v113605 ι).asIdeal ^ 2 * I := hI ▸ fun a ha => Ideal.mem_radical_of_pow_mem
        (hI ▸ Ideal.mul_mono_right (Ideal.pow_le_self two_ne_zero) (mul_pow _ I 2 ▸ Ideal.pow_mem_pow ha 2))
      rw [← Ideal.dvd_iff_le, mul_dvd_mul_iff_right I₀, sq] at this
      exact (v113605 ι).irreducible.not_isUnit ((v113605 ι).irreducible.squarefree _ this)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (Ideal.pow_mem_of_pow_mem _ hk k.le_succ)
    have w405995 := w238608 (le ⟨k, hk⟩) hx
    have lt : ‖ι x‖ < 1 := le ⟨k, hk⟩
    have pos : 0 < ‖ι x‖ := norm_pos_iff.2 fun e => hx (by
      rw [map_eq_zero, RingOfIntegers.coe_eq_zero_iff] at e
      exact e ▸ zero_mem _)
    have e := w446836 ι w405995 (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : L) ≠ 0)
    rw [map_natCast] at e
    have up : ‖(p : PadicAlgCl p)‖ ≤ ‖ι x‖ := e.trans_le ((zpow_le_zpow_right_of_le_one₀ pos lt.le
      ((zpow_lt_one_iff_right_of_lt_one₀ pos lt).1 (e ▸ w623558.2 dvd_rfl))).trans_eq (zpow_one _))
    exact ⟨_, by rw [w446836 ι w405995 hz, le_antisymm (c x y k ι hy) up, v919161, inv_zpow']⟩
  have h2 := w189194 le_rfl (w212589 hu)
  rw [one_pow, one_mul, ← norm_natAbs] at h2
  exact absurd (w623558.2 (Int.natCast_dvd.1 h)) (not_lt.2 h2)

private theorem w746366 {z : w340002} [NumberField ℚ⟮z⟯] :
    w992508 n z ↔ ∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr ℚ⟮z⟯ :=
  Iff.trans ⟨fun h x hx p hp ι γ hn f => w823596.w686899.w712455.2 (@h p hp ι γ hn f) x hx,
    fun h => h z (mem_adjoin_simple_self ℚ z)⟩ (w788670 _ n)

private theorem v604026 (z : w340002) : NumberField ℚ⟮z⟯ :=
  have := adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z).isIntegral
  {}

private theorem w119094 {z : w340002} : w992508 n z ↔ ∃ l : List w340002,
    (∀ x ∈ l, w557413 n x {w | w ∈ [1]}) ∧
      ∀ γ : RingAut w340002, γ z = z ∨ w557413 n 1 {w | w ∈ l.map fun x => γ x - x} := by
  have := v604026 z
  refine ⟨fun h => ⟨Finset.univ.toList.map fun i => (RingOfIntegers.basis ℚ⟮z⟯ i : ℚ⟮z⟯), fun x hx p _ ι _ => ?_,
    fun γ => or_iff_not_imp_left.2 fun ne p hp ι hn => ?_⟩, fun ⟨l, int, h⟩ p _ ι γ hn f =>
      (h γ).resolve_right fun d => ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨1, by simp, one_ne_zero, by simpa using w265827 (ι.comp (algebraMap ℚ⟮z⟯ w340002)) _⟩
  · obtain ⟨i, hi⟩ := w055061 (w746366.1 h p hp.out hn) ι (mem_adjoin_simple_self ℚ z) ne
    exact ⟨_, List.mem_map_of_mem (List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ i))),
      fun e => hi.not_gt (by simp [e]), by rwa [map_one, norm_one]⟩
  obtain ⟨_, m, -, le⟩ := d p ι hn
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
  exact le.not_gt (by simpa using f x (by simpa using int x hx p ι hn))

private theorem w294937 {z : w340002} : ¬ w992508 n z ↔ ∃ w : w340002 × ℕ × ℕ, w.2.1.Prime ∧
    w.1 ∈ ℚ⟮z⟯ ∧ w557413 n (w.1 ^ (w.2.2 + 1)) {v | v ∈ [(w.2.1 : w340002)]} ∧
      ¬ w557413 n w.1 {v | v ∈ [(w.2.1 : w340002)]} := by
  have := v604026 z
  rw [w746366]
  refine ⟨fun h => ?_, fun ⟨⟨x, p, k⟩, hp, hx, d, d'⟩ h => d' fun q hq ι hn =>
    ⟨p, by simp, Nat.cast_ne_zero.2 hp.ne_zero, ?_⟩⟩
  · push Not at h
    obtain ⟨p, hp, hn, h⟩ := h
    have := Fact.mk hp
    obtain ⟨x, y, k, ι, e, lt⟩ := v263823 h
    refine ⟨⟨(x : ℚ⟮z⟯), p, k⟩, hp, Subtype.prop _, fun q _ τ _ =>
      ⟨p, by simp, Nat.cast_ne_zero.2 hp.ne_zero, ?_⟩, fun d => ?_⟩
    · have := congrArg (algebraMap _ w340002) e
      rw [map_mul, map_pow, map_natCast] at this
      refine (congrArg (‖τ ·‖) this).ge.trans ?_
      rw [map_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (w265827 (τ.comp (algebraMap ℚ⟮z⟯ w340002)) y)
    let _ := ι.toAlgebra
    have : Algebra.IsAlgebraic ℚ⟮z⟯ w340002 := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let τ : w340002 →ₐ[ℚ⟮z⟯] PadicAlgCl p := IsAlgClosed.lift
    obtain ⟨_, m, -, le⟩ := d p τ.toRingHom hn
    rw [List.mem_singleton.1 m, map_natCast] at le
    exact lt.not_ge ((congrArg norm (τ.commutes _)).ge.trans le)
  obtain ⟨_, m, -, le⟩ := d q ι hn
  rw [List.mem_singleton.1 m, map_pow, norm_pow, map_natCast] at le
  rw [map_natCast]
  by_cases c : q ∣ p
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq.out hp).1 c
    rcases eq_or_ne x 0 with rfl | x₀
    · simp
    obtain ⟨a, ha⟩ := w985817 (h q hp hn) (ι.comp (algebraMap ℚ⟮z⟯ w340002)) ⟨x, hx⟩ (mt Subtype.ext_iff.1 x₀)
    have lt := (pow_lt_one_iff_of_nonneg (norm_nonneg _) k.succ_ne_zero).1 (le.trans_lt (w623558.2 c))
    rw [show ‖ι x‖ = _ from ha] at lt ⊢
    rw [v919161, ← zpow_neg_one]
    exact zpow_le_zpow_right₀ w459553.le (Int.le_sub_one_of_lt ((zpow_lt_one_iff_right₀ w459553).1 lt))
  exact ((pow_le_one_iff_of_nonneg (norm_nonneg _) k.succ_ne_zero).1
    (le.trans (IsUltrametricDist.norm_natCast_le_one _ _))).trans (not_lt.1 (mt w623558.1 c))

open w823596.w686899

attribute [local irreducible] Computable ComputablePred REPred w557413 w992508 w497969

variable [Primcodable w340002]
  (w075092 : ComputablePred fun x : ℕ × w340002 × List w340002 => w557413 x.1 x.2.1 {z | z ∈ x.2.2})
include w075092

private theorem w780078 {α : Type} [Primcodable α] {f : α → ℕ} {u : α → w340002} {l : α → List w340002}
    (hf : Computable f) (hu : Computable u) (hl : Computable l) :
    ComputablePred fun a => w557413 (f a) (u a) {z | z ∈ l a} :=
  (w536098 w075092 (hf.pair (hu.pair hl))).of_eq fun _ => Iff.rfl

section
variable [w064767]

private theorem w003494 {I : List w340002 × List w340002 → List (List w340002)} (hI : Computable I) :
    ComputablePred fun a : (ℕ × w340002) × List w340002 => (∀ x ∈ a.2, w557413 a.1.1 x {w | w ∈ [1]}) ∧
    ∀ t ∈ I ([], a.1.2 :: a.2), w497969 (a.1.2 :: a.2) t a.1.2 = a.1.2 ∨
      w557413 a.1.1 1 {w | w ∈ a.2.map fun x => w497969 (a.1.2 :: a.2) t x - x} := by
  refine w912576 ?_ ?_
  · refine w409585 ?_ (by fun_prop)
    exact w780078 w075092 (by fun_prop) .snd (.const _)
  refine w409585 ?_ (by fun_prop)
  exact w639121 (w432057 (by fun_prop) (by fun_prop)) (w780078 w075092 (by fun_prop) (.const _) (by fun_prop))

private theorem w045016 : ComputablePred fun b : (ℕ × w340002) × w340002 × ℕ × ℕ => b.2.2.1.Prime ∧ b.2.1 ∈ ℚ⟮b.1.2⟯ ∧
    w557413 b.1.1 (b.2.1 ^ (b.2.2.2 + 1)) {v | v ∈ [(b.2.2.1 : w340002)]} ∧
      ¬ w557413 b.1.1 b.2.1 {v | v ∈ [(b.2.2.1 : w340002)]} := by
  have h₁ : Computable fun b : (ℕ × w340002) × w340002 × ℕ × ℕ => b.1.1 := by fun_prop
  have h₂ : Computable fun b : (ℕ × w340002) × w340002 × ℕ × ℕ => b.2.1 := by fun_prop
  have h₃ : Computable fun b : (ℕ × w340002) × w340002 × ℕ × ℕ => b.2.2.1 := by fun_prop
  have h₄ : Computable fun b : (ℕ × w340002) × w340002 × ℕ × ℕ => [(b.2.2.1 : w340002)] := by fun_prop
  have h₅ : Computable fun b : (ℕ × w340002) × w340002 × ℕ × ℕ => b.2.2.2 + 1 := by fun_prop
  have h₆ := w536098 (w823596.w046291.w796212 w823596.w779189) ((Computable.snd.comp (Computable.fst)).pair h₂)
  exact w912576 (w069711 h₃) (w912576 h₆ (w912576 
    (w780078 w075092 h₁ (w446065 h₂ h₅) h₄) 
    (w780078 w075092 h₁ h₂ h₄).not))

end

theorem w849640 (field : w196296) :
    ComputablePred fun x : ℕ × w340002 => w992508 x.1 x.2 := by
  have : w064767 := ⟨field.1, field.2⟩
  obtain ⟨I, hI, image⟩ := w823596.w046291.w252069 w823596.w779189
  have yes := w823596.w454763.w751590 (w003494 w075092 hI)
  have no := w823596.w454763.w751590 (w045016 w075092)
  simp only [← w294937] at no
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨yes.of_eq fun a => ?_, no⟩
  rw [w119094]
  dsimp only
  refine exists_congr fun l => and_congr_right' ?_
  have key (γ : RingAut w340002) : w497969 (a.2 :: l) ((a.2 :: l).map γ) a.2 = γ a.2 ∧
      (l.map fun x => w497969 (a.2 :: l) ((a.2 :: l).map γ) x - x) = l.map fun x => γ x - x :=
    ⟨w200499 γ List.mem_cons_self, List.map_congr_left fun x hx => by rw [w200499 γ (List.mem_cons_of_mem _ hx)]⟩
  refine ⟨fun h γ => ?_, fun h t ht => ?_⟩
  · rw [← (key γ).1, ← (key γ).2]
    exact h _ ((image _ _ _).2 ⟨γ, nofun, rfl⟩)
  obtain ⟨γ, -, rfl⟩ := (image _ _ _).1 ht
  rw [(key γ).1, (key γ).2]
  exact h γ

end w595962
