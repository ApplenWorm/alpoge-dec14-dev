import P.M73798

set_option autoImplicit false

noncomputable section
namespace w228282.w557246
open Matrix w810138 w810138.w557246 w228282.w642562
open w810138.w527224 (v574918 v657442 v458770 v229546 w911996 w977481 v785893)
variable {g r : ℕ}

section w776098
variable {M : ℕ} {c₀ : w529675 g M} {T : w300491 (g + r)}
abbrev w554841 (c₀ : w529675 g M) (T : w300491 (g + r)) (c : w247873 g r M) : ℂ := F.v343061 (w228282.co M) (none, c₀) T c
lemma w962776 (H : w055004) {L : ℕ} (w763331 : L ≠ 0) (hT : T ∈ w982834 g r) (h0 : w228282.co M T (none, c₀) ≠ 0) :
    w943200 (2 * L) (w977481 (2 * L)) (w204465 L c₀ T) ∧ w534867 (2 * L) (w204465 L c₀ T) := by
  have S := H g r (2 * L) (by omega) T hT
  rw [show ((2 * L : ℕ) : ℤ) = 2 * L by push_cast; rfl] at S
  have e : w204465 L c₀ T = fun a => (w228282.co M T (none, c₀))⁻¹ * v956908 T fun i => (a i : ℚ) / (2 * (2 * L : ℕ)) := by
    ext a; rw [w204465, div_eq_inv_mul]; congr 2; ext i; push_cast; ring
  rw [e]
  exact ⟨(w145191 S).smul _, fun a => (S.nz a).imp fun m hm => mul_ne_zero (inv_ne_zero h0) hm⟩
lemma w397332 {k : ℕ} (w450000 : k ≠ 0) (L : ℕ) (y : v574918 (g + r)) : w204465 (k * L) c₀ T ((k : ℤ) • y) = w204465 L c₀ T y := by
  rw [w204465, w204465]; congr 2; ext i
  have : (k : ℚ) ≠ 0 := by exact_mod_cast w450000
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [mul_left_comm, mul_div_mul_left _ _ this]
lemma w272772 {k L : ℕ} (hM : M = 4 * k) (w763331 : L ≠ 0) (o : w570889 r) (c : w529675 g M) (w450000 : k ≠ 0) :
    w204465 (k * L) c₀ T ((L : ℤ) • v504839 (fun i => ((c i : ℕ) : ℤ)) + (4 * (k * L) : ℤ) • -w784294 g (w569478 o)) = w554841 c₀ T (o, c) := by
  rw [w204465, w554841, F.v343061]; congr 1
  rw [w228282.co]; congr 1; ext i
  have h1 : (L : ℚ) ≠ 0 := by exact_mod_cast w763331
  have h2 : (k : ℚ) ≠ 0 := by exact_mod_cast w450000
  have h3 : (M : ℚ) = 4 * k := by exact_mod_cast hM
  obtain ⟨i, rfl⟩ := (w694113 g r).surjective i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, v504839, w784294, Function.comp_apply, Equiv.symm_apply_apply]
  rcases i with (i | i) | j | j
  · simp [w694113, h3]; field_simp
  · simp [w694113, h3]; field_simp
  · simp [w694113]
  · rcases o with _ | p
    · simp [w694113, w569478]
    · by_cases c : j = p.1.1 ∨ j = p.1.2
      · simp [w694113, w569478, c]; field_simp
      · simp [w694113, w569478, c]
lemma w115883 (H : w055004) (hT : T ∈ w982834 g r) (h0 : w228282.co M T (none, c₀) ≠ 0) {k L : ℕ} (hM : M = 4 * k) (w763331 : L ≠ 0)
    (w450000 : k ≠ 0) (o : w570889 r) (c : v574918 g) : ∃ (c' : w529675 g M) (n : ℕ), n ≠ 0 ∧
      w204465 (k * L) c₀ T ((L : ℤ) • v504839 c + (4 * (k * L) : ℤ) • -w784294 g (w569478 o)) ^ n = w554841 c₀ T (o, c') ^ n := by
  have S := (w962776 H (mul_ne_zero w450000 w763331) hT h0).1
  have M0 : (0 : ℤ) < M := by omega
  let c' : w529675 g M := fun i => ⟨(c i % M).toNat, by
    have := Int.emod_lt_of_pos (c i) M0
    have := Int.emod_nonneg (c i) M0.ne'
    omega⟩
  have e : c = (fun i => ((c' i : ℕ) : ℤ)) + (4 * k : ℤ) • fun i => c i / M := by
    ext i
    simp only [c', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.toNat_of_nonneg (Int.emod_nonneg (c i) M0.ne')]
    rw [show (4 * k : ℤ) = M by omega, Int.emod_add_mul_ediv]
  refine ⟨c', 8 * (2 * ((k * L : ℕ) : ℤ)).natAbs ^ 2, ?_, ?_⟩
  · have : 0 < (2 * ((k * L : ℕ) : ℤ)).natAbs := by have := mul_ne_zero w450000 w763331; omega
    positivity
  · have : (L : ℤ) • v504839 c + (4 * (k * L) : ℤ) • -w784294 g (w569478 o) = (L : ℤ) • v504839 (fun i => ((c' i : ℕ) : ℤ)) +
        (4 * (k * L) : ℤ) • -w784294 g (w569478 o) + (2 * (2 * ((k * L : ℕ) : ℤ))) • v504839 fun i => c i / M := by
      conv_lhs => rw [e]
      push_cast; (try simp only [w846032, w995970, w246916, w099160, w009283]); module
    rw [this, S.w443008, mul_pow, v064514 S.pure, one_mul, w272772 hM w763331 o c' w450000]
lemma w965313 (H : w055004) (hT : T ∈ w982834 g r) (h0 : w228282.co M T (none, c₀) ≠ 0) {k L : ℕ} (hM : M = 4 * k) (w763331 : L ≠ 0)
    (w450000 : k ≠ 0) (o : w570889 r) (c : v574918 g) : ∃ (c' : w529675 g M) (n : ℕ), n ≠ 0 ∧
      w204465 L c₀ T ((L : ℤ) • v504839 c + (L : ℤ) • (4 : ℤ) • -w784294 g (w569478 o)) ^ n = w554841 c₀ T (o, c') ^ n := by
  have := w115883 H hT h0 hM w763331 w450000 o ((k : ℤ) • c)
  rwa [show (L : ℤ) • v504839 ((k : ℤ) • c) + (4 * (k * L) : ℤ) • -w784294 g (w569478 o) =
    (k : ℤ) • ((L : ℤ) • v504839 c + (L : ℤ) • (4 : ℤ) • -w784294 g (w569478 o)) by (try simp only [w846032, w995970, w246916, w099160, w009283]); module, w397332 w450000] at this
lemma w019990 : w784294 g (w569478 (none : w570889 r)) = 0 := w292313 (by simp) (by simp) (by rw [w832776, map_zero]; rfl)
lemma w258456 {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {a b : F} {n : ℕ}
    (n0 : n ≠ 0) (e : a ^ n = b ^ n) : v a = v b :=
  (pow_left_inj₀ zero_le' zero_le' n0).1 (by rw [← map_pow, ← map_pow, e])

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
def v453603 (c₀ : w529675 g M) (T : w300491 (g + r)) : Prop := ∀ L : ℕ, L ≠ 0 → w810138.w527224.w767388 v L fun a => w204465 L c₀ T (v504839 a)
lemma w779997 (H : w055004) (hT : T ∈ w982834 g r) (h0 : w228282.co M T (none, c₀) ≠ 0) {k L : ℕ} (hM : M = 4 * k) (w763331 : L ≠ 0)
    (w450000 : k ≠ 0) (c : v574918 g) : ∃ c', v (w204465 L c₀ T (v504839 ((L : ℤ) • c))) = v (w554841 c₀ T (none, c')) := by
  obtain ⟨c', n, n0, e⟩ := w965313 H hT h0 hM w763331 w450000 none c
  rw [w019990, neg_zero, smul_zero, smul_zero, add_zero, ← w099160] at e
  exact ⟨c', w258456 v n0 e⟩
lemma w045960 (H : w055004) (hT : T ∈ w982834 g r) (h0 : w228282.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (w450000 : k ≠ 0)
    (h1 : ∀ c, v (w554841 c₀ T (none, c)) ≤ 1) (h2 : ∀ a, ∃ c, w810138.w527224.w263970 a c ∧ v (w554841 c₀ T (none, c)) = 1) :
    v453603 v c₀ T := fun L w763331 a => by
  refine ⟨by obtain ⟨c', e⟩ := w779997 v H hT h0 hM w763331 w450000 a; exact e.trans_le (h1 c'), ?_⟩
  obtain ⟨c, hc, e⟩ := h2 a
  choose m hm using hc
  refine ⟨m, ?_⟩
  have : (fun i => ((c i : ℕ) : ℤ)) = (k : ℤ) • (a + (2 : ℤ) • m) := by
    ext i
    have := hm i
    rw [show (M : ℤ) = 4 * k by omega] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  refine Eq.trans ?_ e
  beta_reduce
  rw [← w272772 hM w763331 none c w450000, this, w019990, ← w397332 w450000 L]
  congr 2; (try simp only [w846032, w995970, w246916, w099160, w009283]); module
lemma w015622 (H : w055004) (hT : T ∈ w982834 g r) (h0 : w228282.co M T (none, c₀) ≠ 0) (h2 : v 2 = 1) (G : v453603 v c₀ T) {L : ℕ}
    (w763331 : L ≠ 0) {ψ : v574918 (g + r) → Γ} (t : w193074 (2 * L) (fun a => v (w204465 L c₀ T a)) ψ) (a : v574918 g) : ψ (v504839 a) = 1 := by
  obtain ⟨S, N⟩ := w962776 H w763331 hT h0
  have k := w096066 v S.pure N.v451400 (by omega) h2 (G L w763331)
  obtain ⟨m, hm⟩ := t.ex (v504839 a)
  obtain ⟨m', hm'⟩ := (k a).2
  refine le_antisymm ?_ (hm'.symm.le.trans (t.w389279 (v504839 a) (v504839 (a + (2 * L : ℤ) • m')) m' (by rw [w846032, w099160])))
  rw [← hm, ← w099160, ← w846032]; exact (k _).1
lemma w660948 (H : w055004) (hT : T ∈ w982834 g r) (h0 : w228282.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (w450000 : k ≠ 0)
    (h2 : v 2 = 1) (G : v453603 v c₀ T) {L : ℕ} (w763331 : L ≠ 0) {ψ : v574918 (g + r) → Γ}
    (t : w193074 (2 * L) (fun a => v (w204465 L c₀ T a)) ψ) (o : w570889 r) (c : w529675 g M)
    (hc : ∀ c', v (w554841 c₀ T (o, c')) ≤ v (w554841 c₀ T (o, c))) :
    ψ ((4 : ℤ) • w784294 g (w569478 o)) ^ L ^ 2 = v (w554841 c₀ T (o, c)) := by
  have w429742 := mul_ne_zero w450000 w763331
  obtain ⟨S, N⟩ := w962776 H w429742 hT h0
  obtain ⟨ψ', t'⟩ := S.v401834 v N (by omega) h2
  rw [← t.pow (by omega) (w015622 v H hT h0 h2 G w763331 t), ← t.v480196]
  apply le_antisymm
  · obtain ⟨m, hm⟩ := t.ex (-((L : ℤ) • (4 : ℤ) • w784294 g (w569478 o)))
    obtain ⟨c', n, n0, e⟩ := w965313 H hT h0 hM w763331 w450000 o ((2 : ℤ) • m)
    rw [← hm]
    refine le_trans (le_of_eq ?_) ((w258456 v n0 e).trans_le (hc c'))
    congr 2; (try simp only [w846032, w995970, w246916, w099160, w009283]); module
  · rw [← w272772 hM w763331 o c w450000]
    refine (t'.w389279 ((4 * (k * L) : ℤ) • -w784294 g (w569478 o) + v504839 ((L : ℤ) • fun i => ((c i : ℕ) : ℤ))) _ 0 (by (try simp only [w846032, w995970, w246916, w099160, w009283]); module)).trans ?_
    rw [t'.shift (by omega) (w015622 v H hT h0 h2 G w429742 t')]
    obtain ⟨m, hm⟩ := t'.ex ((4 * (k * L) : ℤ) • -w784294 g (w569478 o))
    rw [← hm]
    refine le_trans (le_of_eq ?_) (t.le _ m)
    beta_reduce
    rw [← w397332 w450000 L]
    congr 2; push_cast; module
lemma w797840 (H : w055004) (hT : T ∈ w982834 g r) (h0 : w228282.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (w450000 : k ≠ 0)
    (h2 : v 2 = 1) (G : v453603 v c₀ T) (h1 : ∀ o c, (∀ c', v (w554841 c₀ T (o, c')) ≤ v (w554841 c₀ T (o, c))) →
      v (w554841 c₀ T (o, c)) ≠ 0 → v (w554841 c₀ T (o, c)) = 1) {L : ℕ} (w763331 : L ≠ 0) (a : v574918 (g + r)) :
    v (w204465 L c₀ T a) ≤ 1 ∧ ∃ m, v (w204465 L c₀ T (a + (2 * L : ℤ) • v504839 m)) = 1 := by
  obtain ⟨S, N⟩ := w962776 H w763331 hT h0
  obtain ⟨ψ, t⟩ := S.v401834 v N (by omega) h2
  have p := w015622 v H hT h0 h2 G w763331 t
  have := t.all (by omega) p (fun o => by
    have : Nonempty (w529675 g M) := ⟨c₀⟩
    obtain ⟨c, hc⟩ := Finite.exists_max fun c => v (w554841 c₀ T (o, c))
    have e := w660948 v H hT h0 hM w450000 h2 G w763331 t o c hc
    rw [h1 o c hc (e ▸ pow_ne_zero _ (t.ne _)), show (4 : ℤ) = (4 : ℕ) from rfl, t.pow (by omega) p, ← pow_mul] at e
    exact (pow_eq_one_iff_of_nonneg zero_le' (by positivity)).1 e) a
  exact ⟨this ▸ t.w389279 a a 0 (by (try simp only [w846032, w995970, w246916, w099160, w009283]); module), this ▸ t.ex a⟩
lemma w187902 (H : w055004) (hT : T ∈ w982834 g r) (h0 : w228282.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (w450000 : k ≠ 0)
    (ha : ∀ c, IsAlgebraic ℚ (w554841 c₀ T c)) {L : ℕ} (w763331 : L ≠ 0) (a : v574918 (g + r)) : IsAlgebraic ℚ (w204465 L c₀ T a) := by
  have : IsIntegral (algebraicClosure ℚ ℂ) (w204465 L c₀ T a) :=
    (w250134.w912447 (algebraMap (algebraicClosure ℚ ℂ) ℂ)).2 fun O hO => by
      have le : ∀ x, IsAlgebraic ℚ x → O.valuation x ≤ 1 := fun x hx =>
        (O.valuation_le_one_iff x).2 (hO ⟨x, mem_algebraicClosure_iff.2 hx⟩)
      have one : ∀ x, IsAlgebraic ℚ x → O.valuation x ≠ 0 → O.valuation x = 1 := fun x hx x0 =>
        le_antisymm (le x hx) ((inv_le_one₀ (zero_lt_iff.2 x0)).1 (map_inv₀ O.valuation x ▸ le _ hx.inv))
      refine (O.valuation_le_one_iff _).1 (w797840 O.valuation H hT h0 hM w450000 (one 2 (isAlgebraic_nat 2) (by simp))
        (fun L w763331 c => ⟨?_, ?_⟩) (fun o c _ => one _ (ha _)) w763331 a).1
      · obtain ⟨c', e⟩ := w779997 O.valuation H hT h0 hM w763331 w450000 c
        exact e.trans_le (le _ (ha _))
      · obtain ⟨m, hm⟩ := (w962776 H w763331 hT h0).2.v451400 ((L : ℤ) • c)
        obtain ⟨c', e⟩ := w779997 O.valuation H hT h0 hM w763331 w450000 (c + (2 : ℤ) • m)
        rw [show (L : ℤ) • (c + (2 : ℤ) • m) = (L : ℤ) • c + (2 * L : ℤ) • m by module] at e
        exact ⟨m, e.trans (one _ (ha _) (by rw [← e]; exact (Valuation.ne_zero_iff _).2 hm))⟩
  exact this.isAlgebraic.restrictScalars ℚ
lemma w863019 {O : ValuationSubring ℂ} (G : w161820 c₀ T O) : w228282.co M T (none, c₀) ≠ 0 := fun e => by
  obtain ⟨-, U, hU, h⟩ := G
  obtain ⟨c, hc⟩ := hU.2 none
  simpa [F.v343061, e] using h _ hc
lemma w129288 (H : w055004) (hT : T ∈ w982834 g r) {k : ℕ} (hM : M = 4 * k) (w450000 : k ≠ 0) {O : ValuationSubring ℂ}
    (h2 : O.valuation 2 = 1) (G : w161820 c₀ T O) {L : ℕ} (w763331 : L ≠ 0) (a : v574918 (g + r)) :
    O.valuation (w204465 L c₀ T a) ≤ 1 ∧ ∃ m, O.valuation (w204465 L c₀ T (a + (2 * L : ℤ) • v504839 m)) = 1 := by
  have h0 := w863019 G
  obtain ⟨h1, U, ⟨⟨U₀, q, hq⟩, hU⟩, h⟩ := G
  have le := fun c => (O.valuation_le_one_iff _).2 (h1 c)
  refine w797840 _ H hT h0 hM w450000 h2 (w045960 _ H hT h0 hM w450000 (fun c => le _) fun a => ?_) (fun o c hc _ => ?_) w763331 a
  · obtain ⟨c, h1, h2⟩ := q.2 a
    exact ⟨c, h2, h _ (hq c h1)⟩
  · obtain ⟨c', h1⟩ := hU o
    exact le_antisymm (le _) ((h _ h1).symm.le.trans (hc c'))
end w776098

section inj
variable {F : Type} [Field F] {l : ℤ} {ζ : ℤ → F} {u : v574918 (g + r) → F}
def w310518 (ζ : ℤ → F) (u : v574918 (g + r) → F) (x : v574918 (g + r)) (c : v574918 g) : F := ζ (v657442 x (v504839 c)) * u (v504839 c + x)
lemma w795857 (S : w943200 (2 * l) ζ u) (x y : v574918 (g + r)) (a b c s : v574918 g) :
    2 ^ g * (w310518 ζ u (x + y) (l • a) * w310518 ζ u (x - y) (l • b) * u (v504839 (l • c)) *
      u (v504839 (l • ((2 : ℤ) • s - a - b - c)))) =
      ∑ m : w613553 g → Fin 2, ζ (16 * l ^ 2 * S.w404077.choose m - 4 * l ^ 2 * v657442 (v504839 s : v574918 (g + r)) (v504839 (v229546 m))) *
        (w310518 ζ u y (l • (a - s + (2 : ℤ) • v229546 m)) * w310518 ζ u y (l • (s - b - (2 : ℤ) • v229546 m)) *
          w310518 ζ u x (l • (s - c - (2 : ℤ) • v229546 m)) * w310518 ζ u x (l • (a + b + c - s - (2 : ℤ) • v229546 m))) := by
  have R := S.w404077.choose_spec (v504839 (l • a) + (x + y)) (v504839 (l • b) + (x - y)) (v504839 (l • c))
    (v504839 (l • ((2 : ℤ) • s - a - b - c))) (-(l • v504839 s) - x) (by (try simp only [w846032, w995970, w246916, w099160, w009283]); module)
  have R' := congrArg (fun t => ζ (v657442 (x + y) (v504839 (l • a))) * ζ (v657442 (x - y) (v504839 (l • b))) * t) R
  simp only [Finset.mul_sum] at R'
  refine Eq.trans (by simp only [w310518]; ring) (R'.trans (Finset.sum_congr rfl fun m _ => ?_))
  have e1 : v504839 (l • a) + (x + y) + (-(l • v504839 s) - x) + (2 * l) • v504839 (v229546 m) =
    v504839 (l • (a - s + (2 : ℤ) • v229546 m)) + y := by (try simp only [w846032, w995970, w246916, w099160, w009283]); module
  have e2 : v504839 (l • b) + (x - y) + (-(l • v504839 s) - x) + (2 * l) • v504839 (v229546 m) =
    -(v504839 (l • (s - b - (2 : ℤ) • v229546 m)) + y) := by (try simp only [w846032, w995970, w246916, w099160, w009283]); module
  have w694113 : v504839 (l • c) + (-(l • v504839 s) - x) + (2 * l) • v504839 (v229546 m) = -(v504839 (l • (s - c - (2 : ℤ) • v229546 m)) + x) := by (try simp only [w846032, w995970, w246916, w099160, w009283]); module
  have w033666 : v504839 (l • ((2 : ℤ) • s - a - b - c)) + (-(l • v504839 s) - x) + (2 * l) • v504839 (v229546 m) =
    -(v504839 (l • (a + b + c - s - (2 : ℤ) • v229546 m)) + x) := by (try simp only [w846032, w995970, w246916, w099160, w009283]); module
  rw [e1, e2, w694113, w033666, S.even, S.even, S.even]
  have z : ζ (v657442 (x + y) (v504839 (l • a))) * ζ (v657442 (x - y) (v504839 (l • b))) *
      ζ (4 * (2 * l) ^ 2 * S.w404077.choose m + 2 * (2 * l) * v657442 (-(l • v504839 s) - x) (v504839 (v229546 m))) =
      ζ (16 * l ^ 2 * S.w404077.choose m - 4 * l ^ 2 * v657442 (v504839 s : v574918 (g + r)) (v504839 (v229546 m))) *
        ζ (v657442 y (v504839 (l • (a - s + (2 : ℤ) • v229546 m)))) * ζ (v657442 y (v504839 (l • (s - b - (2 : ℤ) • v229546 m)))) *
          ζ (v657442 x (v504839 (l • (s - c - (2 : ℤ) • v229546 m)))) * ζ (v657442 x (v504839 (l • (a + b + c - s - (2 : ℤ) • v229546 m)))) := by
    simp only [← S.pure.w647501]; congr 1
    simp only [w846032, w995970, w099160, w549792, w142327, w196417, w792386, w544189, w404260, w732171]; ring
  simp only [w310518]
  linear_combination (u (v504839 (l • (a - s + (2 : ℤ) • v229546 m)) + y) * u (v504839 (l • (s - b - (2 : ℤ) • v229546 m)) + y) *
    u (v504839 (l • (s - c - (2 : ℤ) • v229546 m)) + x) * u (v504839 (l • (a + b + c - s - (2 : ℤ) • v229546 m)) + x)) * z
lemma w825863 (L : ℕ) (hL : Odd L) (S : w943200 (2 * L) ζ u) (H : w534867 (2 * L) u) (h2 : (2 : F) ≠ 0) (hP : v785893 L ζ)
    {x x' : v574918 (g + r)} (hw : wt (x - x') = 0) {κ : F} (hx : ∀ c, w310518 ζ u x ((L : ℤ) • c) = κ * w310518 ζ u x' ((L : ℤ) • c))
    (i : w613553 g) : (L : ℤ) ∣ pp (x - x') i := by
  obtain ⟨a, ha⟩ : ∃ a, w310518 ζ u (x + x') ((L : ℤ) • a) ≠ 0 := by
    obtain ⟨m, hm⟩ := H (x + x')
    refine ⟨(2 : ℤ) • m, mul_ne_zero (w153704 S.pure _).ne_zero ?_⟩
    rwa [show v504839 ((L : ℤ) • (2 : ℤ) • m) + (x + x') = x + x' + (2 * L : ℤ) • v504839 m by (try simp only [w846032, w995970, w246916, w099160, w009283]); module]
  have w : ∀ d : v574918 (g + r), wt d = 0 → ∀ c, W ζ (fun a => u (v504839 a)) (pp d) c = w310518 ζ u d c := fun d hd c => by
    have := S.low (v504839 (c + pp d)) (d - v504839 (pp d)) (by simp) (by simp [hd])
    rw [w727366, map_sub, w542247, sub_self, w573509, S.pure.z0, one_mul,
      show v504839 (c + pp d) + (d - v504839 (pp d)) = v504839 c + d by (try simp only [w846032, w995970, w246916, w099160, w009283]); module] at this
    rw [W, w310518, w727366, this]
  have := inj L hL S.pure H.v451400 h2 hP (x := pp (x - x')) (x' := pp (x' - x'))
    (κ := κ ^ 2 * w310518 ζ u (x' + x') ((L : ℤ) • a) / w310518 ζ u (x + x') ((L : ℤ) • a)) (fun b => by
      rw [w _ hw, w _ (by simp)]
      obtain ⟨m, hm⟩ := H.v451400 ((L : ℤ) • (a + b))
      obtain ⟨m', hm'⟩ := H.v451400 0
      rw [show (L : ℤ) • (a + b) + (2 * L : ℤ) • m = (L : ℤ) • (a + b + (2 : ℤ) • m) by module] at hm
      rw [show (0 : v574918 g) + (2 * L : ℤ) • m' = (L : ℤ) • ((2 : ℤ) • (a + b + m + m') - a - b - (a + b + (2 : ℤ) • m)) by
        module] at hm'
      have R := w795857 S x x' a b (a + b + (2 : ℤ) • m) (a + b + m + m')
      have R' := congrArg (fun t => κ ^ 2 * t) (w795857 S x' x' a b (a + b + (2 : ℤ) • m) (a + b + m + m'))
      simp only [Finset.mul_sum] at R'
      have E := R.trans ((Finset.sum_congr rfl fun m _ => by rw [hx, hx]; ring).trans R'.symm)
      rw [div_mul_eq_mul_div, eq_div_iff ha]
      refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero g h2) (mul_ne_zero hm hm')) ?_
      linear_combination E) i
  simpa only [sub_self, map_zero, sub_zero] using this
end inj

end w228282.w557246
