module
public import P.M10995
public import P.M79967
public import P.M75586
public import P.M82330
public import P.M34248
public import P.M18835

@[expose] public section

open w387988 w351061 UpperHalfPlane Matrix Finset Real Module NumberField IsDedekindDomain
open scoped MatrixGroups Classical

namespace w461327.I
open H A
noncomputable section
variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [NumberField L]

def w381933 (p : ℕ) (τ : ℍ) : Set ℂ := {z | z ^ 3 = w949631 τ} ∪ {z | z ^ 2 = w949631 τ - 1728} ∪ (w532075 p · τ) '' {a | a ≠ 0}

theorem w934070 (τ : ℍ) : (w381933 p τ).Finite :=
  have h : ∀ (n : ℕ) (t : ℂ), {z | z ^ (n + 1) = t}.Finite := fun n t =>
    (Polynomial.nthRoots (n + 1) t).finite_toSet.subset fun _ => (Polynomial.mem_nthRoots n.succ_pos).2
  ((h 2 _).union (h 1 _)).union (Set.toFinite _)

theorem w699855 {τ : ℍ} (h : IsIntegral ℚ (w949631 τ)) : ∀ z ∈ w381933 p τ, IsIntegral ℚ z := fun z hz => w320139 fun O o => by
  rcases hz with (e | e) | ⟨a, ha, rfl⟩
  · exact w103971 (n := 3) (by simp) (e.out ▸ o _ h)
  · exact w103971 (n := 2) (by simp) (e.out ▸ sub_mem (o _ h) (natCast_mem O 1728))
  · exact w950517 (o _ (by simpa using isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (6 * p)⁻¹))) (o _ h) ha

theorem w510753 {F : Subfield ℂ} {τ : ℍ} (h : w381933 p τ ⊆ F) {Q : w196953} (c : w192991 Q.τ) (e : w949631 Q.τ = w949631 τ) :
    Q.c₄ ∈ F ∧ Q.c₆ ∈ F ∧ w949631 τ ∈ F ∧ ∀ a b, b ≠ 0 → w532075 p a Q.τ = w532075 p b τ → Q.x p a ∈ F := by
  have w560602 : Q.c₄ ∈ F := h (.inl (.inl ((w309507 Q).symm.trans e)))
  have w142267 : Q.c₆ ∈ F := h (.inl (.inr (e ▸ (w014286 Q).symm)))
  refine ⟨w560602, w142267, e ▸ w309507 Q ▸ pow_mem w560602 3, fun a b hb x => ?_⟩
  have w809400 : Q.c₄ ≠ 0 := fun z => (w452934 c).1 (by simp [w309507, z])
  have w539055 : Q.c₆ ≠ 0 := fun z => (w452934 c).2 (sub_eq_zero.1 (by simp [w014286, z]))
  have := w466947 (N := p)
  convert div_mem (h (.inr ⟨b, hb, x.symm⟩)) (mul_mem (mul_mem (natCast_mem F (12 * p)) w560602) w142267) using 1
  rw [w310122]; push_cast; field_simp

theorem zeta {O : ValuationSubring ℂ} (h : O.valuation p = 1) {a b : ZMod p}
    (n : O.valuation (ZMod.stdAddChar a - ZMod.stdAddChar b) < 1) : a = b := by
  by_contra c
  have m : ∀ x : ZMod p, O.valuation (ZMod.stdAddChar x) ≤ 1 := fun x => w389279 (w103971 (Fact.out : p.Prime).ne_zero (by
    rw [← AddChar.map_nsmul_eq_pow]; simp [one_mem]))
  have k : ∀ i : ℕ, O.valuation (ZMod.stdAddChar ((i : ZMod p) * (a - b)) - 1) < 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have := w479434 ((map_mul _ _ _).trans_le (mul_le_one' (m _) (m _))) (m (-b)) (w479434 (m _) (m b) ih n)
        (show O.valuation (ZMod.stdAddChar (-b) - _) < 1 by simp)
      simp only [one_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one] at this
      convert this using 4
      push_cast; ring
  have := Valuation.map_sum_lt O.valuation one_ne_zero fun (x : ZMod p) (_ : x ∈ univ) => k x.val
  simp [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), sub_eq_zero, c, h] at this

theorem v511322 {w : HeightOneSpectrum (𝓞 L)} {x : L} (h : x ≠ 0) : w.valuation L x = WithZero.exp (-w698702 w x) := by
  rw [w698702, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 h)]

theorem w798162 (w : HeightOneSpectrum (𝓞 L)) {n : ℕ} (h : ¬F.v708981 w ∣ n) : w.valuation L n = 1 := by
  simpa using F.v093008 w (mt (F.v481994 w n).1 h)

abbrev v364617 (p : ℕ) (ι : L →+* ℂ) (j j' : L) (P : w196953) (w : HeightOneSpectrum (𝓞 L)) (s : Finset w196953) (k : w196953 → ℕ) : Prop :=
  P ∉ s ∧ Set.InjOn (fun Q : w196953 => (Q.c₄, Q.c₆)) (insert P s : Finset w196953) ∧ ∀ Q ∈ s,
    w698702 w (6 * p : L) = 0 ∧ 0 ≤ w698702 w j ∧ 0 ≤ w698702 w j' ∧ 1 ≤ k Q ∧ w217070 ι w (k Q) Q.c₄ P.c₄ ∧
      w217070 ι w (k Q) Q.c₆ P.c₆ ∧ ∀ a, a ≠ 0 → w217070 ι w 1 (Q.x p a) (P.x p a)

theorem v485645 [IsGalois ℚ L] (hW : w952240) (hE : Ext) (hC : v089376) (Φ : w389865) (hp : 37 ≤ p) (ι : L →+* ℂ) {τ : ℍ} (c : w192991 τ)
    {j : L} (hj : ι j = w949631 τ) {T : Type} {Q : T → w196953} {U : T → Sub p} {j' : T → L} (hj' : ∀ t, ι (j' t) = w949631 (Q t).τ)
    (w511153 : ∀ ρ : ℂ ≃+* ℂ, ∃ t N, N ∈ U t ∧ ρ (w949631 τ) = w949631 (Q t).τ ∧
      (∀ a, a ≠ 0 → ρ (w532075 p a τ) = w532075 p (N *ᵥ a) (Q t).τ) ∧ ρ (w996617 p) = w996617 p ^ N.det.val)
    (w : HeightOneSpectrum (𝓞 L)) {y : ℕ} (ly : F.v708981 w ^ 2 ≤ y) (w911673 : ¬F.v708981 w ∣ 6 * p)
    (w575353 : w996617 p ∈ ι.fieldRange) (r1 : w381933 p τ ⊆ ι.fieldRange) (r2 : ∀ t, w381933 p (Q t).τ ⊆ ι.fieldRange)
    (w080042 : ∀ B, w381933 p (w932128 (F.v708981 w) B τ) ⊆ ι.fieldRange) (ex : ∀ t X, w891620 X τ (Q t).τ → X.det ≠ F.v708981 w)
    (fx : ∀ ρ, w827422 w ρ → ρ j = j) (v0 : w.valuation L j = 1) (v1 : w.valuation L (j - 1728) = 1) :
    ∃ t s k, v364617 p ι j (j' t) (Q t) w s k ∧ (w784294 w : ℝ) ≤ ∑ R ∈ s, (lo y (U t) τ R.τ * k R : ℝ) := by
  have hl := F.w932674 w
  obtain ⟨O, o⟩ := (hW L).2.2.2 ι w
  have lt : ∀ x, O.valuation (ι x) < 1 ↔ w.valuation L x < 1 := fun x => O.mem_nonunits_iff.symm.trans (o x).2
  have le : ∀ x z, z ≠ 0 → (O.valuation (ι x) ≤ O.valuation (ι z) ↔ w.valuation L x ≤ w.valuation L z) := fun x z h => by
    rw [← div_le_one₀ (by simpa [zero_lt_iff] using h), ← div_le_one₀ (b := w.valuation L z) (by simpa [zero_lt_iff] using h),
      ← map_div₀, ← map_div₀, ← map_div₀, O.valuation_le_one_iff, (o _).1]
  have eq : ∀ x, w.valuation L x = 1 → O.valuation (ι x) = 1 := fun x h =>
    le_antisymm (w389279 ((o x).1.2 h.le)) (not_lt.1 (mt (lt x).1 h.not_lt))
  obtain ⟨σ, f1, f2⟩ := v254319 w
  obtain ⟨ρ, hρ⟩ := (hE L ι).1 (ι.comp σ.toRingEquiv.toRingHom)
  have fr : ∀ z ∈ ι.fieldRange, z ∈ O → O.valuation (ρ z - z ^ F.v708981 w) < 1 := by
    rintro _ ⟨x, rfl⟩ h
    simpa [hρ] using (lt _).2 (f1 x ((o x).1.1 h))
  obtain ⟨t, N, hN, e, ex', ζ⟩ := w511153 ρ
  obtain ⟨P, rfl⟩ := w121997 τ
  have v6 := w798162 w w911673
  have h : (6 * p : ℂ)⁻¹ ∈ O := by simpa [map_ofNat] using (o (6 * p : ℕ)⁻¹).1.2 (by rw [map_inv₀, v6, inv_one])
  have u0 := eq _ v0
  have u1 := eq _ v1
  have w780697 := w503539 (by rw [map_pow, u0, one_pow]) (fr _ ⟨_, rfl⟩ (w424625 u0.le))
  have w991243 := w503539 (by rw [map_pow, u1, one_pow]) (fr _ ⟨_, rfl⟩ (w424625 u1.le))
  simp only [map_sub, map_ofNat, hj, e] at u0 u1 w780697 w991243
  have w389807 := w424625 u0.le
  have w957165 : w.valuation L (j' t) = 1 := le_antisymm ((o _).1.1 (w424625 (hj' t ▸ w780697.le))) (not_lt.1 fun z =>
    w780697.not_lt (hj' t ▸ (lt _).2 z))
  rw [w309507, map_pow, pow_eq_one_iff_left (by simp)] at u0 w780697
  rw [w014286, map_pow, pow_eq_one_iff_left (by simp)] at u1 w991243
  have w702372 : (F.v708981 w : L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have w225860 : N.det = F.v708981 w := zeta (v241572 h).2.2 (by
    have := fr _ w575353 (w517324 (N := p) (Subring.subset_closure rfl))
    rwa [ζ, w996617, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, nsmul_one, nsmul_one,
      ZMod.natCast_zmod_val] at this)
  obtain ⟨S, s1, s2⟩ := v807956 Φ hl w911673 (by simpa using (lt _).2 (F.w345104 w)) h u0 u1 w780697 w991243 w225860
    (fun a ha => ex' a ha ▸ fr _ (r1 (.inr ⟨a, ha, rfl⟩)) (w950517 h w389807 ha))
    (by simpa [← e, ← hj, hρ] using (le _ _ w702372).2 (f2 j v0.le fx))
  have : Nonempty w196953 := ⟨P⟩
  choose! R X x1 w838305 w862646 w023185 w330657 w291764 w252284 using fun B b => (s2 B b).2
  have ne : ∀ B ∈ S, w949631 (R B).τ ≠ w949631 (Q t).τ := fun B b z => by
    obtain ⟨g, z⟩ := (w793698.1.2 _ _).1 z
    exact ex t _ (z ▸ w528651 (w919259 g _) (x1 B b)) (by rw [det_mul, g.2, one_mul, w838305 B b])
  have inj : ∀ B ∈ S, ∀ B' ∈ S, w949631 (R B).τ = w949631 (R B').τ → B = B' := fun B b B' b' z =>
    w819124 hl c ((w023185 B b).symm.trans (z.trans (w023185 B' b')))
  have g1 := fun B b => w510753 (w080042 B) (D.w666025 c (x1 B b)) (w023185 B b)
  have g2 := w510753 (r2 t) (D.w495080 hC c e) rfl
  obtain ⟨d, hd⟩ : ∃ d : w196953 → L, ∀ B ∈ S, ι (d (R B)) = w949631 (R B).τ - w949631 (Q t).τ :=
    ⟨fun R => Function.invFun ι (w949631 R.τ - w949631 (Q t).τ), fun B b =>
      Function.invFun_eq (sub_mem (w023185 B b ▸ (g1 B b).2.2.1) g2.2.2.1)⟩
  have d0 : ∀ B ∈ S, d (R B) ≠ 0 := fun B b z => ne B b (sub_eq_zero.1 (by rw [← hd B b, z, map_zero]))
  have d1 : ∀ B ∈ S, 0 < w698702 w (d (R B)) := fun B b => by
    have := (lt _).1 (hd B b ▸ w023185 B b ▸ (s2 B b).1)
    rwa [v511322 (d0 B b), ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero] at this
  have cg : ∀ B ∈ S, ∀ z z', z - z' ∈ ι.fieldRange → O.valuation (z - z') = O.valuation (w949631 (R B).τ - w949631 (Q t).τ) →
      w217070 ι w (w698702 w (d (R B))).toNat z z' := fun B b z z' ⟨a, ha⟩ k => ⟨a, ha, by
    rw [Int.toNat_of_nonneg (d1 B b).le, ← v511322 (d0 B b), ← le _ _ (d0 B b), hd B b, ← k]
    exact (congrArg _ ha).le⟩
  refine ⟨t, S.image R, fun R => (w698702 w (d R)).toNat, ⟨fun z => ?_, fun a ha b hb z => ?_, fun a ha => ?_⟩, ?_⟩
  · obtain ⟨B, b, z⟩ := mem_image.1 z
    exact ne B b (by rw [z])
  · have z : w949631 a.τ = w949631 b.τ := by rw [w309507, w309507, (Prod.mk.inj z).1]
    simp only [coe_insert, coe_image, Set.mem_insert_iff, Set.mem_image, mem_coe] at ha hb
    rcases ha with rfl | ⟨B, x, rfl⟩ <;>      rcases hb with rfl | ⟨B', x', rfl⟩
    exacts [rfl, absurd z.symm (ne _ x'),     absurd z (ne _ x), congrArg R (inj _ x _ x' z)]
  · obtain ⟨B, b, rfl⟩ := mem_image.1 ha
    refine ⟨by simpa [w698702] using congrArg WithZero.log v6, by simp [w698702, v0], by simp [w698702, w957165],
      Int.lt_toNat.2 (d1 B b), cg B b _ _ (sub_mem (g1 B b).1 g2.1) (w330657 B b),
      cg B b _ _ (sub_mem (g1 B b).2.1 g2.2.1) (w291764 B b), fun a ha => ?_⟩
    obtain ⟨k, a', n, z⟩ := w252284 B b a ha
    obtain ⟨x, hx⟩ := sub_mem ((g1 B b).2.2.2 a a' n z) (g2.2.2.2 a a ha rfl)
    refine ⟨x, hx, ?_⟩
    rcases eq_or_ne x 0 with rfl | x0
    · simp
    have := (lt x).1 (hx ▸ k)
    rw [v511322 x0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at this
    rw [v511322 x0, WithZero.exp_le_exp]; omega
  · rw [prod_congr rfl fun B b => by rw [← w023185 B b, ← hd B b], ← map_prod, ← map_prod, ← map_natCast ι, le _ _ w702372,
      v511322 w702372, v511322 (prod_ne_zero_iff.2 d0), WithZero.exp_le_exp, neg_le_neg_iff, F.w158571 _ _ _ d0] at s1
    rw [sum_image fun B b B' b' z => inj B b B' b' (by rw [z])]
    refine (Int.cast_le.2 s1).trans ?_
    push_cast
    refine sum_le_sum fun B b => ?_
    rw [← Int.cast_natCast (Int.toNat _), Int.toNat_of_nonneg (d1 B b).le]
    refine le_mul_of_one_le_left (Int.cast_nonneg (d1 B b).le) (Nat.one_le_cast.2 (w689898 c (x1 B b) (fun z => w911673 ?_)
      (w862646 B b ▸ hN) (by omega) (by rw [w838305 B b]; exact_mod_cast (by simpa using ly))))
    rw [← w862646 B b, z, det_zero, eq_comm, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq Fact.out hl] at w225860
    exact w225860 ▸ dvd_mul_left _ _

theorem w798731 {ι : Type} (s : Finset ι) (b : ι → HeightOneSpectrum (𝓞 L) → ℝ) (h : ∀ i ∈ s, (b i).support.Finite) :
    v588094 (∑ i ∈ s, b i) = ∑ i ∈ s, v588094 (b i) := by
  simp only [v588094, Finset.sum_apply, sum_mul, ← sum_div]
  rw [finsum_sum_comm]
  exact fun i hi => (h i hi).subset fun w => left_ne_zero_of_mul

theorem w725480 (x : L) : v588094 (fun w => max 0 (w698702 w x : ℝ)) ≤ ht x := by
  rw [v588094, div_le_iff₀' (Nat.cast_pos.2 finrank_pos), show ht x = ht x⁻¹ by rw [ht, ht, Height.logHeight₁_inv],
    w637834]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => posLog_nonneg) (le_of_eq ?_)
  simp [w698702]

end
end w461327.I
