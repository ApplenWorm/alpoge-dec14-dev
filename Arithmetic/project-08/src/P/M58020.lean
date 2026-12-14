module
public import P.M03149

@[expose] public section

noncomputable section
namespace w439130.V.w564828.w501200
open NumberField Filter v651840 v786994

namespace v349236

def w027745 (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ where
  toFun := w440787 w
  map_mul' x y := by
    cases w with
    | none => simp [w440787, abs_mul]
    | some q =>
      have := Fact.mk q.2
      simp [w440787, padicNorm.mul]
  nonneg' x := by
    cases w with
    | none => exact abs_nonneg _
    | some q =>
      have := Fact.mk q.2
      exact Rat.cast_nonneg.2 (padicNorm.nonneg x)
  eq_zero' x := by
    cases w with
    | none => simp [w440787]
    | some q =>
      have := Fact.mk q.2
      constructor
      · intro h
        have h' : ((padicNorm q x : ℚ) : ℝ) = 0 := h
        exact padicNorm.zero_of_padicNorm_eq_zero (p := q) (by exact_mod_cast h')
      · rintro rfl
        simp [w440787]
  add_le' x y := by
    cases w with
    | none => simpa [w440787] using abs_add_le (x : ℝ) y
    | some q =>
      have := Fact.mk q.2
      show ((padicNorm q (x + y) : ℚ) : ℝ) ≤ ((padicNorm q x : ℚ) : ℝ) + ((padicNorm q y : ℚ) : ℝ)
      exact_mod_cast padicNorm.triangle_ineq x y

@[simp] theorem w175385 (w : Option Nat.Primes) (x : ℚ) : w027745 w x = w440787 w x := rfl

theorem w371258 (w : Option Nat.Primes) (x : ℚ) : 0 ≤ w440787 w x := (w027745 w).nonneg x

theorem w429419 (w : Option Nat.Primes) (μ : ℝ) (hμ : 1 ≤ μ) (h2 : w = none → 2 ≤ μ) (a b : ℚ) :
    w027745 w (a + b) ≤ μ * max (w027745 w a) (w027745 w b) := by
  have hm : 0 ≤ max (w027745 w a) (w027745 w b) := le_trans ((w027745 w).nonneg a) (le_max_left _ _)
  cases w with
  | none =>
    have h := (w027745 none).add_le a b
    have ha := le_max_left (w027745 none a) (w027745 none b)
    have hb := le_max_right (w027745 none a) (w027745 none b)
    have w989617 := h2 rfl
    nlinarith
  | some q =>
    have := Fact.mk q.2
    have h : w027745 (some q) (a + b) ≤ max (w027745 (some q) a) (w027745 (some q) b) := by
      show ((padicNorm q (a + b) : ℚ) : ℝ) ≤ max ((padicNorm q a : ℚ) : ℝ) ((padicNorm q b : ℚ) : ℝ)
      exact_mod_cast padicNorm.nonarchimedean
    nlinarith

theorem w432686 {q : Nat.Primes} {x : ℚ} (h : ¬ (q : ℕ) ∣ x.den) : w440787 (some q) x ≤ 1 := by
  have := Fact.mk q.2
  have h1 : padicNorm q x ≤ 1 := by
    rw [← Rat.num_div_den x, padicNorm.div, (padicNorm.nat_eq_one_iff _).2 h, div_one]
    exact padicNorm.of_int _
  show ((padicNorm q x : ℚ) : ℝ) ≤ 1
  exact_mod_cast h1

theorem w001858 {q : Nat.Primes} {x : ℚ} (h : 1 < w440787 (some q) x) :
    ((q : ℕ) : ℝ) ≤ w440787 (some q) x := by
  have := Fact.mk q.2
  have h' : (1 : ℚ) < padicNorm q x := by
    have : (1 : ℝ) < ((padicNorm q x : ℚ) : ℝ) := h
    exact_mod_cast this
  have hx : x ≠ 0 := by
    rintro rfl
    norm_num at h'
  have hq : (1 : ℚ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  rw [padicNorm.eq_zpow_of_nonzero hx] at h'
  have w573381 : 0 < -padicValRat q x := (one_lt_zpow_iff_right₀ hq).1 h'
  have h2 := zpow_le_zpow_right₀ hq.le (show (1 : ℤ) ≤ -padicValRat q x by omega)
  rw [zpow_one, ← padicNorm.eq_zpow_of_nonzero hx] at h2
  show ((q : ℕ) : ℝ) ≤ ((padicNorm q x : ℚ) : ℝ)
  exact_mod_cast h2

theorem w716302 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 0 = 0 := by
  unfold v294081.val
  rw [dif_pos z.A.zero_mem]
  exact z.φ.map_zero

theorem w532407 {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] (𝔸 : w946322 U J F) (x y : 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i ((x * y) ^ 2) = (𝔸.val i x * 𝔸.val i y) ^ 2 := by
  filter_upwards [𝔸.val_mul (x * y) (x * y), 𝔸.val_mul x y] with i h1 h2
  rw [sq, h1, h2, sq]

theorem w346079 {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] (𝔸 : w946322 U J F) (x y u : 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i ((x * y * u) ^ 2) = (𝔸.val i x * 𝔸.val i y * 𝔸.val i u) ^ 2 := by
  filter_upwards [𝔸.val_mul (x * y * u) (x * y * u), 𝔸.val_mul (x * y) u, 𝔸.val_mul x y] with i h1 h2 h3
  rw [sq, h1, h2, h3, sq]

theorem w105038 {𝒮 : w192698} (X : w156643 𝒮) : X.w026923 X.D := by
  refine ⟨X.vertical, ?_⟩
  rw [linearIndependent_iff']
  intro s g hg j hj
  have key : ∀ u : Finset (Fin X.s), (∑ i ∈ u, g i • X.D i) (X.T j) = ∑ i ∈ u, g i * X.D i (X.T j) := by
    intro u
    refine Finset.induction_on u (by simp) ?_
    intro a u ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]
  have h := key s
  rw [hg, Finset.sum_eq_single j] at h
  · simpa [X.dual] using h.symm
  · intro i _ hij
    rw [X.dual, if_neg hij, mul_zero]
  · intro hjs
    exact absurd hj hjs

theorem w456154 {w523197 w708172 δ d c a e w813652 w820043 w996845 : ℝ} (hd : w523197 = d) (hδ : 0 < δ) (w372449 : 0 < d)
    (hc : 0 < c) (ha : 0 ≤ a) (he : 0 ≤ e) (hR : a * e = δ * d * c) (hle : e ≤ w708172)
    (hloc : -Real.log c + w813652 ≤ w820043 + w996845) :
    Real.log w523197 + Real.log δ ≤ Real.log w708172 + (Real.log a - w813652) + w820043 + w996845 := by
  subst hd
  have hpos : 0 < a * e := by rw [hR]; positivity
  have ha' : 0 < a := lt_of_le_of_ne ha fun h => by rw [← h, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have w681963 : 0 < e := lt_of_le_of_ne he fun h => by rw [← h, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have h1 := congrArg Real.log hR
  rw [Real.log_mul ha'.ne' w681963.ne', Real.log_mul (by positivity) hc.ne', Real.log_mul hδ.ne' w372449.ne'] at h1
  have h2 := Real.log_le_log w681963 hle
  linarith

theorem w688639 {w : Option Nat.Primes} {P : Finset (Option Nat.Primes)} {w109557 n N : ℕ} {M μ c w813652 w820043 w996845 : ℝ}
    (hD0 : 0 < w109557) (hM : 2 ≤ M) (hn : n ≤ N) (hnone : none ∈ P)
    (hP : ∀ q : Nat.Primes, some q ∈ P → (q : ℕ) ∣ w109557) (hc : 0 < c)
    (w025119 : w ∈ P → μ = M) (hμ1 : w ∉ P → μ = 1) (hc1 : 1 ≤ μ ^ n * c)
    (w169318 : w ∈ P → w996845 = N * Real.log M + Real.log w109557) (w332911 : w ∉ P → w996845 = 0)
    (hI0 : w = none → w813652 = 0) (hIq : ∀ q : Nat.Primes, w = some q → w813652 ≤ Real.log (q : ℕ)) (w076856 : 0 ≤ w820043)
    (w214820 : ∀ q : Nat.Primes, w = some q → w ∉ P → w820043 = Real.log (q : ℕ) ∨ ((q : ℕ) : ℝ) ≤ c ∨ w813652 = 0) :
    -Real.log c + w813652 ≤ w820043 + w996845 := by
  have w646646 : 0 < M := by linarith
  have w260099 : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have w968893 : 0 ≤ Real.log (w109557 : ℝ) := Real.log_nonneg (by exact_mod_cast hD0)
  by_cases hw : w ∈ P
  · rw [w169318 hw]
    rw [w025119 hw] at hc1
    have h := Real.log_le_log one_pos hc1
    rw [Real.log_one, Real.log_mul (pow_pos w646646 _).ne' hc.ne', Real.log_pow] at h
    have hnN : (n : ℝ) * Real.log M ≤ N * Real.log M :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) w260099
    have hI : w813652 ≤ Real.log w109557 := by
      rcases w with _ | q
      · rw [hI0 rfl]
        exact w968893
      · refine (hIq q rfl).trans (Real.log_le_log (by exact_mod_cast q.2.pos) ?_)
        exact_mod_cast Nat.le_of_dvd hD0 (hP q hw)
    linarith
  · rw [w332911 hw]
    rw [hμ1 hw, one_pow, one_mul] at hc1
    have hlc : 0 ≤ Real.log c := Real.log_nonneg hc1
    rcases w with _ | q
    · exact absurd hnone hw
    · have w549460 := hIq q rfl
      rcases w214820 q rfl hw with h | h | h
      · linarith
      · have := Real.log_le_log (by exact_mod_cast q.2.pos) h
        linarith
      · linarith

end v349236

open v349236

theorem w194633 : w908092 := by
  classical
  intro values points volume w543663 split w151690 𝒮 X Φ b r t D v hΦ w751357 ht hD w573381 hvt
  obtain ⟨Δ, hΔ, hsplit⟩ := split 𝒮 X b r t D v w751357 hD w573381 hvt
  have w270241 : ∀ w005195 : Fin X.s → Φ, ∃ (E : Fin X.s → Derivation ℚ X.K X.K) (𝒯 : Finset (Fin b → X.K))
      (S G : Finset X.K) (n : ℕ), (∀ τ ∈ 𝒯, ∀ a, τ a ∈ w603589 X.κ t) ∧
      (w693344 X.D (fun k => (w005195 k : X.K)) ≠ 0 → w771384 X.κ E (fun k => (w005195 k : X.K)) ∧
        (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ X.K)) ∧ ∀ σ : w267866 X.K, σ.w077896 G S → ∃ τ ∈ 𝒯,
          ∃ B : Fin b → Fin X.s, 1 ≤ σ.μ ^ n * σ.size (w693344 (E ∘ B) τ) ∧
            (σ.μ = 1 → (∀ j, σ.size (w005195 j : X.K) = 1) →
              1 < σ.size (w693344 (E ∘ B) τ) ∨ ∀ a, σ.size (τ a) = 1)) := by
    intro w005195
    by_cases h : w693344 X.D (fun k => (w005195 k : X.K)) ≠ 0
    · obtain ⟨hbasis, E, hE⟩ := (w543663 𝒮 X).1 _ h
      obtain ⟨𝒯, S, G, n, w228200, hS, hσ⟩ := w151690 X.K X.κ X.s b _ E t hbasis hE ht
      exact ⟨E, 𝒯, S, G, n, w228200, fun _ => ⟨hE, hS, hσ⟩⟩
    · exact ⟨X.D, ∅, ∅, ∅, 0, by simp, fun h' => absurd h' h⟩
  choose E 𝒯 S G n w228200 w124573 using w270241
  have w775088 : ∀ c : X.K, ∃ q : ℚ, c ∈ (⊥ : IntermediateField ℚ X.K) → algebraMap ℚ X.K q = c := by
    intro c
    by_cases hc : c ∈ (⊥ : IntermediateField ℚ X.K)
    · obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 hc
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose ρ hρ using w775088
  obtain ⟨w496833, w961691⟩ : ∃ w496833 : Finset X.K, ∀ w005195, ∀ c ∈ S w005195, c ∈ w496833 :=
    ⟨Finset.univ.biUnion S, fun w005195 c hc => Finset.mem_biUnion.2 ⟨w005195, Finset.mem_univ _, hc⟩⟩
  obtain ⟨w109557, hD0, w634379⟩ : ∃ w109557 : ℕ, 0 < w109557 ∧ ∀ c ∈ w496833, (ρ c).den ∣ w109557 :=
    ⟨∏ c ∈ w496833, (ρ c).den, Finset.prod_pos fun c _ => (ρ c).den_pos, fun c hc => Finset.dvd_prod_of_mem _ hc⟩
  obtain ⟨P, w364981, hP1, hP2⟩ : ∃ P : Finset (Option Nat.Primes), none ∈ P ∧
      (∀ q : Nat.Primes, some q ∈ P → (q : ℕ) ∣ w109557) ∧ ∀ q : Nat.Primes, (q : ℕ) ∣ w109557 → some q ∈ P := by
    refine ⟨insert none (w109557.primeFactors.attach.image fun p => some ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩),
      Finset.mem_insert_self _ _, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.1 hq with h | h
      · exact absurd h (Option.some_ne_none q)
      · obtain ⟨p, -, hp⟩ := Finset.mem_image.1 h
        have hpq := Option.some_injective _ hp
        subst hpq
        exact Nat.dvd_of_mem_primeFactors p.2
    · intro q hq
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.2 ⟨⟨q, Nat.mem_primeFactors.2 ⟨q.2, hq, hD0.ne'⟩⟩, Finset.mem_attach _ _, rfl⟩
  obtain ⟨M, hM, w406952⟩ : ∃ M : ℝ, 2 ≤ M ∧ ∀ w ∈ P, ∀ c ∈ w496833, w440787 w (ρ c) ≤ M := by
    refine ⟨2 + ∑ w ∈ P, ∑ c ∈ w496833, w440787 w (ρ c), ?_, ?_⟩
    · have := Finset.sum_nonneg fun w (_ : w ∈ P) => Finset.sum_nonneg fun c (_ : c ∈ w496833) => w371258 w (ρ c)
      linarith
    · intro w hw c hc
      have h1 : w440787 w (ρ c) ≤ ∑ c' ∈ w496833, w440787 w (ρ c') :=
        Finset.single_le_sum (f := fun c' => w440787 w (ρ c')) (fun c' _ => w371258 w _) hc
      have h2 : ∑ c' ∈ w496833, w440787 w (ρ c') ≤ ∑ w' ∈ P, ∑ c' ∈ w496833, w440787 w' (ρ c') :=
        Finset.single_le_sum (f := fun w' => ∑ c' ∈ w496833, w440787 w' (ρ c'))
          (fun w' _ => Finset.sum_nonneg fun c' _ => w371258 w' _) hw
      linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ w005195, n w005195 ≤ N :=
    ⟨∑ w005195, n w005195, fun w005195 => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w005195)⟩
  obtain ⟨w294439, w440911, w317831⟩ : ∃ w294439 : Finset (Fin b → X.K), (∀ w005195, ∀ τ ∈ 𝒯 w005195, τ ∈ w294439) ∧
      ∀ τ ∈ w294439, ∀ a, τ a ∈ w603589 X.κ t := by
    refine ⟨Finset.univ.biUnion 𝒯, fun w005195 τ h => Finset.mem_biUnion.2 ⟨w005195, Finset.mem_univ _, h⟩, ?_⟩
    intro τ h a
    obtain ⟨w005195, -, h'⟩ := Finset.mem_biUnion.1 h
    exact w228200 w005195 τ h' a
  obtain ⟨w413139, w590061, w633919, w707638, w176743, w568790⟩ : ∃ w413139 : Finset X.K, (∀ f ∈ Φ, f ∈ w413139) ∧ (∀ w005195, ∀ g ∈ G w005195, g ∈ w413139) ∧
      (∀ w005195, ∀ c ∈ S w005195, c ∈ w413139) ∧ (∀ w005195, ∀ τ ∈ 𝒯 w005195, ∀ a, τ a ∈ w413139) ∧
      ∀ w005195, ∀ τ ∈ 𝒯 w005195, ∀ B : Fin b → Fin X.s, w693344 (E w005195 ∘ B) τ ∈ w413139 :=
    ⟨Φ ∪ Finset.univ.biUnion G ∪ Finset.univ.biUnion S ∪
        Finset.univ.biUnion (fun w005195 => (𝒯 w005195).biUnion fun τ => Finset.univ.image τ) ∪
        Finset.univ.biUnion (fun w005195 => (𝒯 w005195).biUnion fun τ =>
          Finset.univ.image fun B : Fin b → Fin X.s => w693344 (E w005195 ∘ B) τ),
      fun f hf => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hf))),
      fun w005195 g hg => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨w005195, Finset.mem_univ _, hg⟩)))),
      fun w005195 c hc => Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨w005195, Finset.mem_univ _, hc⟩))),
      fun w005195 τ hτ a => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨w005195, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨τ, hτ, Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩⟩⟩)),
      fun w005195 τ hτ B => Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨w005195, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨τ, hτ, Finset.mem_image.2 ⟨B, Finset.mem_univ _, rfl⟩⟩⟩)⟩
  have hV := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨_, w780481⟩ := volume 𝒮 X Φ X.s X.D hΦ (w105038 X)
  obtain ⟨_, w434734⟩ := volume 𝒮 X Φ r v hΦ w573381
  have w557215 := points 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 X.K X.ι w413139
  have w079759 : ∀ᶠ i in 𝒮.U, ∀ w005195 : Fin X.s → Φ, w693344 X.D (fun k => (w005195 k : X.K)) ≠ 0 → ∀ c ∈ S w005195,
      𝒮.𝔸.val i (X.ι c) = ρ c := by
    refine Filter.eventually_all.2 fun w005195 => ?_
    by_cases hg : w693344 X.D (fun k => (w005195 k : X.K)) ≠ 0
    · have hc : ∀ᶠ i in 𝒮.U, ∀ c ∈ S w005195, 𝒮.𝔸.val i (X.ι c) = ρ c := by
        refine (Filter.eventually_all_finset _).2 fun c hc => ?_
        have h1 : X.ι (algebraMap ℚ X.K (ρ c)) = X.ι c := congrArg X.ι (hρ c ((w124573 w005195 hg).2.1 c hc))
        have h2 : X.ι (algebraMap ℚ X.K (ρ c)) = ((ρ c : ℚ) : 𝒮.𝔸.L) :=
          eq_ratCast (X.ι.comp (algebraMap ℚ X.K)) (ρ c)
        filter_upwards [hV.1 (ρ c)] with i hi
        rw [← h1, h2]
        exact hi.trans (Rat.cast_id (ρ c))
      filter_upwards [hc] with i hi _ using hi
    · exact Filter.Eventually.of_forall fun i h => absurd h hg
  have w695307 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (X.ι Δ) ≠ 0 := hV.2.2.2.1 _ ((map_ne_zero X.ι).2 hΔ)
  have hmul : ∀ᶠ i in 𝒮.U, ∀ (w005195 : Fin X.s → Φ) (B : Fin b → Fin X.s) (B' : Fin r → Fin X.s), ∀ τ ∈ 𝒯 w005195,
      𝒮.𝔸.val i ((X.ι (w693344 D τ) * X.ι (w693344 v ((fun k => (w005195 k : X.K)) ∘ B'))) ^ 2) =
        (𝒮.𝔸.val i (X.ι (w693344 D τ)) * 𝒮.𝔸.val i (X.ι (w693344 v ((fun k => (w005195 k : X.K)) ∘ B')))) ^ 2 ∧
      𝒮.𝔸.val i ((X.ι Δ * X.ι (w693344 X.D fun k => (w005195 k : X.K)) * X.ι (w693344 (E w005195 ∘ B) τ)) ^ 2) =
        (𝒮.𝔸.val i (X.ι Δ) * 𝒮.𝔸.val i (X.ι (w693344 X.D fun k => (w005195 k : X.K))) *
          𝒮.𝔸.val i (X.ι (w693344 (E w005195 ∘ B) τ))) ^ 2 :=
    Filter.eventually_all.2 fun w005195 => Filter.eventually_all.2 fun B => Filter.eventually_all.2 fun B' =>
      (Filter.eventually_all_finset _).2 fun τ _ =>
        (w532407 _ _ _).and (w346079 _ _ _ _)
  refine ⟨Δ, w294439, P, N * Real.log M + Real.log w109557, hΔ, w317831, ?_⟩
  filter_upwards [w780481, w434734, w557215, w079759, w695307, hmul] with i hi1 w264240 w869122 w506359 w319271 w422271
  obtain ⟨z, hz⟩ := w869122
  intro w
  obtain ⟨w402999, ⟨f, hf, hfne, w162464⟩, -⟩ := hi1.1 w
  obtain ⟨-, -, w378092⟩ := w264240.1 w
  obtain ⟨w005195, rfl⟩ : ∃ w005195 : Fin X.s → Φ, (fun k => (w005195 k : X.K)) = f := ⟨fun k => ⟨f k, (hf k).1⟩, rfl⟩
  obtain ⟨hE, -, hσ⟩ := w124573 w005195 hfne
  have hμ1 : (1 : ℝ) ≤ if w ∈ P then M else 1 := by
    split_ifs
    · linarith
    · exact le_rfl
  have w989617 : w = none → (2 : ℝ) ≤ if w ∈ P then M else 1 := by
    rintro rfl
    rw [if_pos w364981]
    exact hM
  have w318535 : w267866.w077896 (w267866.mk ℚ z (w027745 w) (if w ∈ P then M else 1) hμ1 (w429419 w _ hμ1 w989617))
      (G w005195) (S w005195) := by
    refine ⟨fun g hg => (hz g (w633919 w005195 g hg)).1, fun c hc => ?_⟩
    show w440787 w (z.val c) ≤ if w ∈ P then M else 1
    rw [(hz c (w707638 w005195 c hc)).2, w506359 w005195 hfne c hc]
    split_ifs with hw
    · exact w406952 w hw c (w961691 w005195 c hc)
    · rcases w with _ | q
      · exact absurd w364981 hw
      · exact w432686 fun hq => hw (hP2 q (Nat.dvd_trans hq (w634379 c (w961691 w005195 c hc))))
  obtain ⟨τ, hτ, B, hc1, w009678⟩ := hσ _ w318535
  simp only [w267866.size] at hc1 w009678
  have w982931 : w693344 (E w005195 ∘ B) τ ≠ 0 := by
    intro h0
    rw [h0, w716302, map_zero, mul_zero] at hc1
    exact absurd hc1 (by norm_num)
  rw [(hz _ (w568790 w005195 τ hτ B)).2] at hc1 w009678
  simp only [w175385] at hc1 w009678
  have hc0 : 0 < w440787 w (𝒮.𝔸.val i (X.ι (w693344 (E w005195 ∘ B) τ))) :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos hc1) (pow_nonneg (zero_le_one.trans hμ1) _)
  have w877092 : Function.Injective B := by
    intro a a' w824370
    by_contra w713276
    apply w982931
    unfold w693344
    exact Matrix.det_zero_of_row_eq w713276 (funext fun k => by simp only [Matrix.of_apply, Function.comp_apply, w824370])
  obtain ⟨B', hB'⟩ := hsplit _ (E w005195) hE B w877092
  have w759487 := hB' τ (w228200 w005195 τ hτ)
  have w512329 : w693344 D τ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_pow two_ne_zero] at w759487
    exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hΔ hfne) w982931) w759487.symm
  have w917277 := congrArg X.ι w759487
  simp only [map_pow, map_mul] at w917277
  have hR := congrArg (fun x => w027745 w (𝒮.𝔸.val i x)) w917277
  rw [(w422271 w005195 B B' τ hτ).1, (w422271 w005195 B B' τ hτ).2, AbsoluteValue.map_pow, AbsoluteValue.map_pow,
    AbsoluteValue.map_mul, AbsoluteValue.map_mul, AbsoluteValue.map_mul] at hR
  have hR' := (sq_eq_sq₀ (mul_nonneg ((w027745 w).nonneg _) ((w027745 w).nonneg _))
    (mul_nonneg (mul_nonneg ((w027745 w).nonneg _) ((w027745 w).nonneg _)) ((w027745 w).nonneg _))).1 hR
  simp only [w175385] at hR'
  refine ⟨τ, w440911 w005195 τ hτ, w512329, ?_⟩
  refine w456154 w162464 (by simpa using (w027745 w).pos w319271) (w162464 ▸ w402999) hc0 (w371258 _ _)
    (w371258 _ _) hR' (w378092 _ fun k => hf (B' k)) ?_
  refine w688639 (μ := if w ∈ P then M else 1) hD0 hM (hN w005195) w364981 hP1 hc0 (fun hw => if_pos hw)
    (fun hw => if_neg hw) hc1 (fun hw => if_pos hw) (fun hw => if_neg hw) ?_ ?_ ?_ ?_
  · rintro rfl
    rfl
  · rintro q rfl
    simp only [Option.elim_some]
    split_ifs
    · exact le_rfl
    · exact Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  · rcases w with _ | q
    · exact le_rfl
    · simp only [Option.elim_some]
      split_ifs
      · exact Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
      · exact le_rfl
  · rintro q rfl hw
    by_cases w880555 : q ∈ 𝒮.E i
    · left
      simp only [Option.elim_some]
      rw [if_pos w880555]
    · right
      have hunit : ∀ j, w440787 (some q) (z.val (w005195 j : X.K)) = 1 := fun j => by
        rw [(hz _ (w590061 _ (hf j).1)).2]
        exact (hf j).2 q rfl w880555
      rcases w009678 (if_neg hw) hunit with h | h
      · left
        exact w001858 h
      · right
        simp only [Option.elim_some]
        refine if_neg ?_
        push_neg
        intro k
        rw [← (hz _ (w176743 w005195 τ hτ k)).2]
        exact h k

end w439130.V.w564828.w501200
