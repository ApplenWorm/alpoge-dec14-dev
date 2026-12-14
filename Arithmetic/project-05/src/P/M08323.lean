module
public import P.M95855
public import P.M87194
public import P.M80520

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061 UniqueFactorizationMonoid

def w863184 (e H : ℕ) : ℕ := (e + 1) * w948698 e H ^ (e + 1) + w948698 e H ^ e

def w068272 (e H : ℕ) : ℕ :=
  (e + 2) * 2 * (2 * w863184 e H + 1) ^ e * w599519 e (w948698 e H) + 1

def w664298 (e H : ℕ) : ℕ := w948698 e H + w948698 (2 * e + 1) (w068272 e H)

def w394946 (e : ℕ) : ℕ := (2 * e + 1) * (2 * e + 1)

def w580644 (e H : ℕ) : ℕ := H + w948698 e H + w036827 (2 * e + 1) (w664298 e H)

theorem w783794 (e : ℕ) : e ≤ w394946 e :=
  (by omega : e ≤ 2 * e + 1).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem w057277 (e H : ℕ) : H ≤ w580644 e H := by
  unfold w580644
  omega

theorem w757213 : Primrec w394946 := by
  have h : Primrec fun e : ℕ => 2 * e + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)
  exact Primrec.nat_mul.comp h h

theorem w380444 : Primrec₂ w580644 := by
  have w462571 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hK : Primrec fun p : ℕ × ℕ => w948698 p.1 p.2 := w122146
  have hE : Primrec fun p : ℕ × ℕ => 2 * p.1 + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 1)
  have hL : Primrec fun p : ℕ × ℕ => w863184 p.1 p.2 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
      (w462571.comp hK (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))) (w462571.comp hK Primrec.fst)
  have hP : Primrec fun p : ℕ × ℕ => w068272 p.1 p.2 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)) (Primrec.const 2))
      (w462571.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hL) (Primrec.const 1))
        Primrec.fst)) (w176198.comp Primrec.fst hK)) (Primrec.const 1)
  have hQ : Primrec fun p : ℕ × ℕ => w664298 p.1 p.2 :=
    Primrec.nat_add.comp hK (w122146.comp hE hP)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.snd hK) (w813727.comp hE hQ)

private lemma w040832 {p : ℚ[X]} (hp : p.Separable) :
    {z : ℂ | aeval z p = 0}.ncard = p.natDegree := by
  classical
  have hP0 : p.map (algebraMap ℚ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hp.ne_zero
  have w181343 : {z : ℂ | aeval z p = 0} = ↑(p.map (algebraMap ℚ ℂ)).roots.toFinset := by
    ext z
    simp [mem_roots hP0, eval_map_algebraMap]
  rw [w181343, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (nodup_roots hp.map),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]

private lemma w530661 {f G : ℚ[X]} (hf : f.Separable) (hG : G ≠ 0)
    (h : ∀ z : ℂ, aeval z f = 0 → aeval z G = 0) : f ∣ G := by
  rw [← map_dvd_map' (algebraMap ℚ ℂ)]
  have w029106 : f.map (algebraMap ℚ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hf.ne_zero
  have w736210 : G.map (algebraMap ℚ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hG
  refine (IsAlgClosed.splits _).dvd_of_roots_le_roots w029106 ?_
  rw [Multiset.le_iff_subset (nodup_roots hf.map)]
  intro z hz
  rw [mem_roots w029106, IsRoot, eval_map_algebraMap] at hz
  rw [mem_roots w736210, IsRoot, eval_map_algebraMap]
  exact h z hz

private lemma w513267 {a b : ℚ} {B : ℕ} (ha : ∃ z : ℤ, |z| ≤ B ∧ (z : ℚ) = a)
    (hb : ∃ z : ℤ, |z| ≤ B ∧ (z : ℚ) = b) : w196375 (C a * X - C b) 1 B := by
  obtain ⟨w276667, hza, rfl⟩ := ha
  obtain ⟨w965372, hzb, rfl⟩ := hb
  refine ⟨(natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    ((natDegree_C _).trans_le (Nat.zero_le _))), fun i => ?_⟩
  rcases i with _ | _ | i
  · exact ⟨-w965372, by rwa [abs_neg], by simp only [coeff_sub, coeff_C_mul, coeff_C, coeff_X]; norm_num⟩
  · exact ⟨w276667, hza, by simp only [coeff_sub, coeff_C_mul, coeff_C, coeff_X]; norm_num⟩
  · exact ⟨0, by simp, by simp only [coeff_sub, coeff_C_mul, coeff_C, coeff_X]; norm_num⟩

private lemma w424005 : w196375 1 0 1 :=
  ⟨by simp, fun i => by rcases i with _ | i <;> [exact ⟨1, by simp, by simp⟩; exact ⟨0, by simp, by simp [coeff_one]⟩]⟩

private lemma w730128 {L : ℚ → ℚ[X]} {B : ℕ} (s : Multiset ℚ) (h : ∀ l ∈ s, w196375 (L l) 1 B) :
    w196375 (s.map L).prod (Multiset.card s) ((2 * B + 1) ^ Multiset.card s) := by
  induction s using Multiset.induction_on with
  | empty => simpa using w424005
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    refine ((h a (Multiset.mem_cons.2 (Or.inl rfl))).mul
      (ih fun l hl => h l (Multiset.mem_cons_of_mem hl))).mono (by omega) (Nat.mul_le_mul_right _ (by omega))

private lemma w348662 {q : ℚ[X]} {e K : ℕ} (hq : w196375 q e K) {c l : ℚ}
    (ha : ∃ z : ℤ, |z| ≤ K ∧ (z : ℚ) = c * l) (hb : ∃ z : ℤ, |z| ≤ K ∧ (z : ℚ) = c) :
    ∃ z : ℤ, |z| ≤ ((e + 1) * K ^ (e + 1) : ℕ) ∧ (z : ℚ) = c ^ e * eval l q := by
  obtain ⟨a, ha, w789970⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  choose w hw hwq using hq.2
  refine ⟨∑ i ∈ Finset.range (e + 1), w i * a ^ i * b ^ (e - i), ?_, ?_⟩
  · calc |∑ i ∈ Finset.range (e + 1), w i * a ^ i * b ^ (e - i)|
        ≤ ∑ i ∈ Finset.range (e + 1), |w i * a ^ i * b ^ (e - i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (e + 1), (K : ℤ) ^ (e + 1) := Finset.sum_le_sum fun i hi => by
          have w278394 : i ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          rw [abs_mul, abs_mul, abs_pow, abs_pow, pow_succ', ← Nat.add_sub_cancel' w278394, pow_add,
            Nat.add_sub_cancel_left, ← mul_assoc]
          gcongr
          exact hw i
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  · rw [eval_eq_sum_range' (n := e + 1) (Nat.lt_succ_of_le hq.1), Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hbe : (b : ℚ) ^ e = b ^ i * b ^ (e - i) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    rw [hwq i, w789970, hbe]
    ring

theorem w577439 {f : ℚ[X]} {e H : ℕ} (hf : f.Separable) (hirr : 0 < w303577 f)
    (hs : w367886 f e H) :
    ∃ p g G : ℚ[X], 1 ≤ p.natDegree ∧ p ∣ f ∧ g.Separable ∧ w303577 g < w303577 f ∧
      g.comp p = derivative p * G ∧ G ≠ 0 ∧ (∃ N : ℕ, g.comp p ∣ G ^ N) ∧ f ∣ G ∧
      w196375 p (w394946 e) (w580644 e H) ∧ w196375 g (w394946 e) (w580644 e H) ∧
      w196375 G (w394946 e) (w580644 e H) := by
  classical
  have w029106 : f ≠ 0 := hf.ne_zero
  have hfe : f.natDegree ≤ e := by
    obtain ⟨m, hm, -, hms⟩ := hs
    rw [← natDegree_C_mul (a := (m : ℚ)) (Nat.cast_pos.2 hm).ne']
    exact hms.1
  obtain ⟨p, hp⟩ := prod_multiset_X_sub_C_dvd f
  set f₁ : ℚ[X] := (f.roots.map fun a => X - C a).prod with hf₁
  obtain ⟨c₀, hc₀, hqs⟩ := w346685 w029106 hs (Dvd.intro_left f₁ hp.symm)
  set q : ℚ[X] := C c₀ * p with hq
  have hfq : f = f₁ * C c₀⁻¹ * q := by
    rw [hq, mul_assoc, ← mul_assoc (C c₀⁻¹), ← C_mul, inv_mul_cancel₀ hc₀, C_1, one_mul]
    exact hp
  have w023209 : q.Separable := (hfq ▸ hf : (f₁ * C c₀⁻¹ * q).Separable).of_mul_right
  have w885374 : ∀ r : ℚ, eval r q ≠ 0 := by
    intro r hr
    have hrf : r ∈ f.roots := by
      rw [mem_roots w029106, IsRoot, hfq, eval_mul, hr, mul_zero]
    have h1 : X - C r ∣ f₁ * C c₀⁻¹ :=
      dvd_mul_of_dvd_left (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hrf)) _
    have h3 : (X - C r) * (X - C r) ∣ f := hfq ▸ mul_dvd_mul h1 (dvd_iff_isRoot.2 hr)
    exact not_isUnit_X_sub_C r (hf.squarefree _ h3)
  have w835976 : ∀ z : ℂ, aeval z (f₁ * C c₀⁻¹) = 0 → ∃ l ∈ f.roots, z = algebraMap ℚ ℂ l := by
    intro z hz
    rw [map_mul, aeval_C, mul_eq_zero, or_iff_left (by simpa using hc₀), hf₁, map_multiset_prod,
      Multiset.prod_eq_zero_iff, Multiset.map_map] at hz
    obtain ⟨l, hl, w147078⟩ := Multiset.mem_map.1 hz
    exact ⟨l, hl, by simpa [sub_eq_zero] using w147078⟩
  have w091355 : w303577 f = q.natDegree := by
    rw [w303577, ← w040832 w023209]
    congr 1
    ext z
    constructor
    · rintro ⟨hz, w904699⟩
      rw [hfq, map_mul, mul_eq_zero] at hz
      rcases hz with hz | hz
      · obtain ⟨l, -, rfl⟩ := w835976 z hz
        exact absurd (by simp) (w904699 l)
      · exact hz
    · intro hz
      have hz' : aeval z q = 0 := hz
      refine ⟨by rw [hfq, map_mul, hz', mul_zero], fun r hr => w885374 r ?_⟩
      rw [← hr, ← eq_ratCast (algebraMap ℚ ℂ), aeval_algebraMap_apply_eq_algebraMap_eval] at hz'
      exact (algebraMap ℚ ℂ).injective (by simpa using hz')
  have w577688 : 1 ≤ q.natDegree := by omega
  obtain ⟨χ, w549795, hχs, w996137, w773545⟩ := w690197 w577688 hqs
  have w745081 : ∀ l : ℚ, ∃ c : ℚ, l ∈ f.roots → c ≠ 0 ∧ w196375 (C c * (X - C l)) e (w948698 e H) := by
    intro l
    by_cases hl : l ∈ f.roots
    · obtain ⟨c, hc, hcs⟩ := w346685 w029106 hs (dvd_iff_isRoot.2 (isRoot_of_mem_roots hl))
      exact ⟨c, fun _ => ⟨hc, hcs⟩⟩
    · exact ⟨1, fun h => absurd h hl⟩
  choose c hc using w745081
  set L : ℚ → ℚ[X] := fun l => C (c l ^ e) * X - C (c l ^ e * eval l q) with hL
  have w068228 : ∀ l ∈ f.roots, w196375 (L l) 1 (w863184 e H) := by
    intro l hl
    obtain ⟨z₁, hz₁, w783125⟩ := (hc l hl).2.2 1
    obtain ⟨z₀, hz₀, w538584⟩ := (hc l hl).2.2 0
    have h₁ : (z₁ : ℚ) = c l := by rw [w783125]; simp
    obtain ⟨w, hw, hwq⟩ := w348662 hqs (c := c l) (l := l)
      ⟨-z₀, by rwa [abs_neg], by push_cast; rw [w538584]; simp⟩ ⟨z₁, hz₁, h₁⟩
    refine w513267 ⟨z₁ ^ e, ?_, by push_cast; rw [h₁]⟩ ⟨w, hw.trans ?_, hwq⟩
    · rw [abs_pow]
      refine (pow_le_pow_left₀ (abs_nonneg _) hz₁ e).trans ?_
      exact_mod_cast Nat.le_add_left _ _
    · exact_mod_cast Nat.le_add_right _ _
  have w712689 : ∀ l ∈ f.roots, ∀ w : ℂ, aeval w (L l) = 0 ↔ w = algebraMap ℚ ℂ (eval l q) := by
    intro l hl w
    have h : aeval w (L l) = algebraMap ℚ ℂ (c l ^ e) * (w - algebraMap ℚ ℂ (eval l q)) := by
      simp only [hL, map_sub, map_mul, aeval_C, aeval_X]
      ring
    rw [h, mul_eq_zero, or_iff_right (by simp [(hc l hl).1]), sub_eq_zero]
  set a : ℚ[X] := X * (f.roots.map L).prod * χ with ha
  have w994966 : w196375 a (2 * e + 1) (w068272 e H) := by
    have hcard : Multiset.card f.roots ≤ e := (card_roots' f).trans hfe
    have h1 := ((w513267 (a := 1) (b := 0) (B := 1) ⟨1, by simp, by simp⟩ ⟨0, by simp, by simp⟩).mul
      ((w730128 f.roots w068228).mono hcard (Nat.pow_le_pow_right (by omega) hcard))).mul hχs
    simp only [map_one, one_mul, map_zero, sub_zero] at h1
    refine h1.mono (by omega) ?_
    unfold w068272
    exact Nat.le_succ_of_le (le_of_eq (by ring))
  have ha0 : a ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero X_ne_zero (Multiset.prod_ne_zero fun h => ?_)) w549795
    obtain ⟨l, hl, w308160⟩ := Multiset.mem_map.1 h
    have := (w712689 l hl (algebraMap ℚ ℂ (eval l q) + 1)).1 (by rw [w308160, map_zero])
    norm_num at this
  obtain ⟨c₁, hc₁, w754189⟩ := w346685 ha0 (w994966.w671067 (Nat.le_add_left _ _)) (radical_dvd_self (a := a))
  set g₀ : ℚ[X] := C c₁ * radical a with hg₀
  have w752482 : g₀.Separable := by
    rw [hg₀, mul_comm]
    exact (PerfectField.separable_iff_squarefree.2 squarefree_radical).mul_unit (isUnit_C.2 (Ne.isUnit hc₁))
  have hga : ∀ w : ℂ, aeval w g₀ = 0 ↔ aeval w a = 0 := by
    intro w
    rw [hg₀, map_mul, aeval_C, mul_eq_zero, or_iff_right (by simpa using hc₁)]
    constructor
    · intro h
      obtain ⟨d, hd⟩ := radical_dvd_self (a := a)
      rw [hd, map_mul, h, zero_mul]
    · intro h
      obtain ⟨n, d, hd⟩ := exists_dvd_radical_self_pow ha0
      have : aeval w (radical a ^ n) = 0 := by rw [hd, map_mul, h, zero_mul]
      simp only [map_pow, pow_eq_zero_iff', ne_eq] at this
      exact this.1
  set P' : ℂ[X] := (derivative q).map (algebraMap ℚ ℂ) with hP'
  have w944487 : derivative q ≠ 0 := fun h => by have := derivative_eq_zero.1 h; omega
  have w928189 : P' ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 w944487
  have w140770 : w303577 g₀ < w303577 f := by
    rw [w091355]
    calc w303577 g₀ ≤ ((P'.roots.map fun z => aeval z q).toFinset : Set ℂ).ncard := by
          refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
          rintro w ⟨hw, hwq⟩
          rw [hga w, ha, map_mul, map_mul, mul_eq_zero, mul_eq_zero] at hw
          rw [Finset.mem_coe, Multiset.mem_toFinset]
          rcases hw with (hw | hw) | hw
          · exact absurd (by simp at hw; simp [hw]) (hwq 0)
          · rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at hw
            obtain ⟨l, hl, hl'⟩ := Multiset.mem_map.1 hw
            exact absurd (by rw [(w712689 l hl w).1 hl']; simp) (hwq (eval l q))
          · obtain ⟨z, hz, rfl⟩ := w996137 w hw
            refine Multiset.mem_map_of_mem _ ?_
            rw [mem_roots w928189, IsRoot, hP', eval_map_algebraMap]
            exact hz
      _ ≤ P'.roots.card := by
          rw [Set.ncard_coe_finset]
          exact (Multiset.toFinset_card_le _).trans (Multiset.card_map _ _).le
      _ ≤ (derivative q).natDegree := (card_roots' _).trans natDegree_map_le
      _ < q.natDegree := natDegree_derivative_lt (by omega)
  have w854758 : ∀ z : ℂ, aeval z (derivative q) = 0 → aeval (aeval z q) g₀ = 0 := fun z hz => by
    rw [hga, ha, map_mul, w773545 z hz, mul_zero]
  obtain ⟨κ, G, hκ, hcomp, -, ⟨N, hN⟩, hgs, w391614⟩ := w711244 w577688 w752482 w854758
    (hqs.mono (by omega : e ≤ 2 * e + 1) (Nat.le_add_right _ _)) (w754189.mono le_rfl (Nat.le_add_left _ _))
  set g : ℚ[X] := C (κ : ℚ) * g₀ with hg
  have w065373 : g.Separable := by
    rw [hg, mul_comm]
    exact w752482.mul_unit (isUnit_C.2 (Ne.isUnit (Nat.cast_pos.2 hκ).ne'))
  have w242498 : ∀ w : ℂ, aeval w g = 0 ↔ aeval w g₀ = 0 := fun w => by
    rw [hg, map_mul, aeval_C, mul_eq_zero, or_iff_right (by simpa using hκ.ne')]
  have w820398 : w303577 g = w303577 g₀ := by
    simp only [w303577, w242498]
  have w736210 : G ≠ 0 := by
    rintro rfl
    rw [mul_zero, comp_eq_zero_iff] at hcomp
    rcases hcomp with h | ⟨-, h⟩
    · exact w065373.ne_zero h
    · have := congrArg natDegree h
      rw [natDegree_C] at this
      omega
  have hfG : f ∣ G := by
    refine w530661 hf w736210 fun z hz => ?_
    have w101753 : aeval z (g.comp q) = 0 := by
      rw [aeval_comp, w242498, hga, ha, map_mul, map_mul]
      rw [hfq, map_mul, mul_eq_zero] at hz
      rcases hz with hz | hz
      · obtain ⟨l, hl, rfl⟩ := w835976 z hz
        refine mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
        rw [map_multiset_prod]
        refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨L l, Multiset.mem_map_of_mem _ hl, ?_⟩)
        exact (w712689 l hl _).2 (aeval_algebraMap_apply_eq_algebraMap_eval _ _)
      · refine mul_eq_zero_of_left (mul_eq_zero_of_left ?_ _) _
        simp [hz]
    obtain ⟨d, hd⟩ := hN
    have w495959 : aeval z G ^ N = 0 := by rw [← map_pow, hd, map_mul, w101753, zero_mul]
    exact (pow_eq_zero_iff'.1 w495959).1
  have w795580 : 2 * e + 1 ≤ w394946 e := Nat.le_mul_of_pos_right _ (by omega)
  have hK : w036827 (2 * e + 1) (w664298 e H) ≤ w580644 e H := Nat.le_add_left _ _
  refine ⟨q, g, G, w577688, Dvd.intro_left _ hfq.symm, w065373, w820398 ▸ w140770, hcomp, w736210, ⟨N, hN⟩, hfG,
    hqs.mono (w783794 e) ?_, hgs.mono w795580 hK, w391614.mono le_rfl hK⟩
  unfold w580644
  omega

end w387988
