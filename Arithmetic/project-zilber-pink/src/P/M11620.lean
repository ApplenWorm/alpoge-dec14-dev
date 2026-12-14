import P.M51503
set_option autoImplicit false
noncomputable section
namespace w810138.w527224.w456837
open Matrix Complex NumberField
open w810138.w645496 (w870640 w231743 v489348)
variable {g M : ℕ}

def w588463 (k : w870640) (u : w529675 g M → k) (T : Finset (w529675 g M)) (φ : k →+* ℂ) (c₁ : w529675 g M) (p : ℕ) : Prop :=
  w590911 T ∧ (u c₁ : ℂ) ≠ φ (u c₁) ∧ p.Prime ∧ ¬ p ∣ M ∧ ∃ (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ),
    O.valuation (p : ℂ) < 1 ∧ w521768 O σ ∧ (∀ a : k, σ a = φ a) ∧ (∀ c ∈ T, O.valuation (u c : ℂ) = 1) ∧
    (∀ c, (u c : ℂ) ∈ O) ∧ ∀ c, O.valuation ((u c : ℂ) - φ (u c)) ≤ O.valuation ((u c₁ : ℂ) - φ (u c₁))
def w678882 (k : w870640) (u : w529675 g M → k) (a : w529675 g M → ℕ) (c₁ : w529675 g M) (p : ℕ) : Prop :=
  u c₁ ≠ 0 ∧ 0 < a c₁ ∧ (∃ b : v574918 g, ∀ c, w263970 b c → u c = 0 ∨ 0 < a c) ∧ p.Prime ∧ ¬ p ∣ M ∧
    ∃ (w : ValuationSubring k) (π : k), w.valuation (p : k) < 1 ∧ π ≠ 0 ∧ w.valuation π < 1 ∧
      (∀ y, w.valuation y < 1 → w.valuation y ≤ w.valuation π) ∧
      ∀ c, u c ≠ 0 → w.valuation (u c) = w.valuation π ^ a c

theorem w746292 (k : w870640) [NumberField k] (φ : k →+* ℂ) : ∃ (k' : w870640) (_ : NumberField k') (ι ι' : k →+* k'),
    Module.finrank ℚ k' ≤ Module.finrank ℚ k ^ 2 ∧ (∀ a, (ι a : ℂ) = a) ∧ ∀ a, (ι' a : ℂ) = φ a := by
  let e : k ≃ₐ[ℚ] φ.toRatAlgHom.fieldRange := φ.toRatAlgHom.equivFieldRange
  have : FiniteDimensional ℚ φ.toRatAlgHom.fieldRange := e.toLinearEquiv.finiteDimensional
  refine ⟨k ⊔ φ.toRatAlgHom.fieldRange, NumberField.of_module_finite ℚ _,
    (IntermediateField.inclusion le_sup_left).toRingHom,
    φ.codRestrict _ fun a => (le_sup_right : _ ≤ k ⊔ φ.toRatAlgHom.fieldRange) ⟨a, rfl⟩, ?_, fun _ => rfl, fun _ => rfl⟩
  rw [sq]
  exact (IntermediateField.finrank_sup_le _ _).trans (by rw [← e.toLinearEquiv.finrank_eq])

theorem w160568 (lv : v080436 g M) {p : ℕ} (h : ¬ p ∣ M) : p ≠ 2 := by
  rintro rfl
  exact h (Dvd.dvd.trans (by norm_num) lv.1)

theorem w578331 {O : ValuationSubring ℂ} {p l : ℕ} (pp : p.Prime) (lp : l.Prime) (h : ¬ p ∣ M) (hl : l ≠ p)
    (vp : O.valuation (p : ℂ) < 1) : O.valuation (M * l : ℂ) = 1 := by
  have := w867645 O vp pp (n := M * l) fun h' => ((Nat.Prime.dvd_mul pp).1 h').elim h
    fun h'' => hl ((Nat.prime_dvd_prime_iff_eq pp lp).1 h'').symm
  rwa [Nat.cast_mul] at this

theorem w614157 {k : Type} [Field k] [NumberField k] {x : k} {n : ℕ} (n0 : n ≠ 0) (h : x ^ n = 1) :
    Height.logHeight₁ x = 0 := by
  have := Height.logHeight₁_pow x n
  rw [h, Height.logHeight₁_one] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 n0)

theorem w910292 {k : Type} [Field k] [NumberField k] (x y : k) :
    Height.logHeight₁ (x / y) ≤ Height.logHeight₁ x + Height.logHeight₁ y := by
  rw [div_eq_mul_inv, ← Height.logHeight₁_inv y]
  exact Height.logHeight₁_mul_le _ _

theorem w633870 (hC : w447711) (hH : w064731) (h1 : w401313) (w513829 : w102575) (w404670 : w744651) (lv : v080436 g M) : ∃ c : ℕ, ∀ (τ : w300491 g) (k : w870640)
    [NumberField k] (c₀ : w529675 g M) (u : w529675 g M → k) (𝔥 : Lie g) (N P : ℕ) (v : w662671 g ℤ) (T : Finset (w529675 g M))
    (φ : k →+* ℂ) (c₁ : w529675 g M) (𝒬 : Finset ℕ) (H : ℝ), w231743 M k τ → w814753 M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = v455516 M c₀ τ c) → w261936 𝔥 τ → v547096 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → 𝒬.Nonempty → (∀ p ∈ 𝒬, w588463 k u T φ c₁ p) →
    v721114 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨m, I, hI⟩ := v498322 g M
  obtain ⟨c, hw⟩ := v068534 hC hH g M m lv
  refine ⟨c, fun τ k _ c₀ u 𝔥 N P v T φ c₁ 𝒬 H w660186 n0 hu w437290 hpr w260135 hk hN H0 hh ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := w833992 lv
  obtain ⟨w617143, w574720⟩ := w064272 M0
  have w533896 : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨hT, w713276, w139639, w115776, O₁, σ₁, w896771, in₁, hφ₁, un₁, -⟩ := hQ p₁ hp₁
  have w398046 := w853338 in₁ (w867645 O₁ w896771 w139639 fun h => ((Nat.Prime.dvd_mul w139639).1 h).elim
    (fun h => w115776 (h.trans (Dvd.dvd.trans (by norm_num) lv.1))) fun h => w115776 (w139639.dvd_of_dvd_pow h)) w617143
  obtain ⟨τ', -, -, -, hτ', s, s0, hs⟩ := (w404670 g M M0 lv.2.2.1).1 σ₁ (by rw [← w574720, map_pow, w398046]) τ w660186.1
  have hs' : ∀ c, w814753 M τ' c = s * σ₁ (w814753 M τ c) := fun c => congrFun hs c
  have hu' : ∀ c, φ (u c) = v455516 M c₀ τ' c := fun c => by
    rw [← hφ₁, hu, v455516, v455516, hs', hs', map_div₀, mul_div_mul_left _ _ s0]
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := w746292 k φ
  obtain ⟨y, yz, w884323, w816662, w443500, w619415, w090252, w661104, -, w264725⟩ := hI k' (ι (u c₁) - ι' (u c₁)) (ι ⟨_, w660186.2.2.1⟩)
    (∏ c ∈ T, ι (u c))⁻¹ (∏ c ∈ T, ι' (u c))⁻¹ (fun c => ι (u c)) (fun c => ι' (u c))
    (fun c => (ι (u c) - ι' (u c)) / (ι (u c₁) - ι' (u c₁))) fun _ => 0
  have u0 : ∀ c ∈ T, u c ≠ 0 := fun c hc e => by simpa [e] using un₁ c hc
  have z0 : ι (u c₁) - ι' (u c₁) ≠ 0 := sub_ne_zero.2 fun e => w713276 (by rw [← hι, ← hι', e])
  have hat : w588642 I c₀ τ τ' fun i => y i :=
    ⟨w660186.1, hτ', n0, by rw [hs']; exact mul_ne_zero s0 ((map_ne_zero σ₁).2 n0), by simp only [w884323, hι],
      fun c => ⟨by simp only [w619415, hι, hu], by simp only [w090252, hι', hu']⟩⟩
  have his : Is I P y (.inl (T, c₁)) := by
    refine ⟨hT, ?_, ?_, ?_, fun c => ?_⟩
    · simp only [w816662, w619415]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι).2 (u0 c hc))
    · simp only [w443500, w090252]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι').2 (u0 c hc))
    · rw [yz, w619415, w090252]
    · rw [yz, w619415, w090252, w661104, mul_div_cancel₀ _ z0]
  have alg : ∀ x : k', IsAlgebraic ℚ (x : ℂ) := fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  choose! v' hv' using fun l => h1 g M m lv I c₀ (T, c₁) τ τ' _ P 𝔥 N v l hat (w584219 (algebraMap k' ℂ) his le_rfl)
    (fun i => alg _) w437290 hpr
  have w237790 : (Module.finrank ℚ k' : ℝ) ≤ P ^ 2 := by exact_mod_cast hk'.trans (Nat.pow_le_pow_left hk 2)
  have hj : ∀ (j : k →+* k') c, Height.logHeight₁ (j (u c)) ≤ P ^ 2 * H := fun j c => by
    have a := (hH k k' _ ![u c, 1]).1 j
    have e : j ∘ ![u c, 1] = ![j (u c), 1] := by funext i; fin_cases i <;> simp
    rw [e, ← Height.logHeight₁_eq_logHeight, ← Height.logHeight₁_eq_logHeight] at a
    exact a.trans (mul_le_mul w237790 (hh c) (Height.zero_le_logHeight₁ _) (by positivity))
  have hd : ∀ c, Height.logHeight₁ (ι (u c) - ι' (u c)) ≤ P ^ 2 + 2 * (P ^ 2 * H) := fun c => by
    have a := Height.logHeight₁_sub_le (ι (u c)) (ι' (u c))
    rw [totalWeight_eq_finrank] at a
    have w079641 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')) w079641
    linarith [hj ι c, hj ι' c]
  have hp : ∀ j : k →+* k', Height.logHeight₁ (∏ c ∈ T, j (u c))⁻¹ ≤ 4 ^ g * (P ^ 2 * H) := fun j => by
    rw [Height.logHeight₁_inv]
    have := (Height.logHeight₁_prod_le T fun c => j (u c)).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => hj j c)
    rwa [hT.1, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have w087246 : (0 : ℝ) ≤ P ^ 2 * H := by positivity
  have w105579 : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have w358612 : (0 : ℝ) ≤ P ^ 2 := by positivity
  have w650935 : ι ⟨_, w660186.2.2.1⟩ ^ (8 * M ^ 2) = 1 := by rw [← map_pow, ← map_one ι]; congr 1; exact Subtype.ext w617143
  refine hw I c₀ _ τ τ' k' y 𝔥 N P v v' 𝒬 H H0 hat his (by rwa [yz]) w437290 hpr w260135
    (hk'.trans (Nat.pow_le_pow_left hk 2)) hN (w264725 (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hd c₁]
  · rw [w614157 w533896 w650935]; linarith
  · linarith [hp ι]
  · linarith [hp ι']
  · intro c; linarith [hj ι c]
  · intro c; linarith [hj ι' c]
  · intro c; linarith [hd c, hd c₁, w910292 (ι (u c) - ι' (u c)) (ι (u c₁) - ι' (u c₁))]
  · intro _; rw [Height.logHeight₁_zero]; linarith
  intro p hp
  obtain ⟨-, -, pp, pM, O, σ, vp, w711549, hφ, un, mem, w382937⟩ := hQ p hp
  have lt : ∀ c, O.valuation ((u c : ℂ) - φ (u c)) < 1 := fun c => by
    rw [Valuation.map_sub_swap, ← hφ]
    exact w711549 _ (hι _ ▸ alg (ι (u c))) (mem c)
  have w293545 : ∀ c, (u c : ℂ) - φ (u c) ∈ O := fun c => (O.valuation_le_one_iff _).1 (lt c).le
  have w316179 : ∀ c ∈ T, O.valuation (φ (u c)) = 1 := fun c hc => by
    rw [← sub_sub_cancel (u c : ℂ) (φ (u c)), Valuation.map_sub_eq_of_lt_left _ (by rw [un c hc]; exact lt c), un c hc]
  have w961203 : ∀ i, (y i : ℂ) ∈ O := by
    refine w264725 (fun x => (x : ℂ) ∈ O) ?_ ?_ ?_ ?_ (fun c => ?_) (fun c => ?_) (fun c => ?_) fun _ => zero_mem O
    · simpa [hι, hι'] using w293545 c₁
    · rw [hι]; exact (O.valuation_le_one_iff _).1 (w536944 O w533896 w617143).le
    · rw [← O.valuation_le_one_iff]; simp [hι, Finset.prod_eq_one un]
    · rw [← O.valuation_le_one_iff]; simp [hι', Finset.prod_eq_one w316179]
    · rw [hι]; exact mem c
    · rw [hι']; simpa using sub_mem (mem c) (w293545 c)
    · rw [← O.valuation_le_one_iff]
      simpa [hι, hι'] using div_le_one_of_le₀ (w382937 c) zero_le
  refine ⟨pp, w160568 lv pM, O.comap (algebraMap k' ℂ), (w559312 _ O _).2 (by simpa using vp), w961203,
    (w559312 _ O _).2 (by simpa [yz, hι, hι'] using lt c₁), fun O' e l lp Pl _ hl => ?_⟩
  obtain ⟨σ', w688585, hσ'⟩ := w513829 k' O O' σ e.symm w711549
  have w568545 : O'.valuation (p : ℂ) < 1 := by
    have := (w559312 (algebraMap k' ℂ) O (p : k')).2 (by simpa using vp)
    rw [← e, w559312] at this
    simpa using this
  refine hv' l lp (lp.odd_of_ne_two (by omega)) O' σ' (w578331 pp lp pM hl w568545) (fun i => ?_) w688585 fun c => ?_
  · have : y i ∈ O.comap (algebraMap k' ℂ) := w961203 i
    rwa [← e] at this
  · have a : σ (y (I.u c)) = y (I.u' c) := by rw [w619415, w090252, hι, hι', hφ]
    exact (hσ' _ (y (I.u c)).2 (a ▸ (y (I.u' c)).2)).trans a

theorem w485342 (hC : w447711) (hH : w064731) (h2 : w845030) (lv : v080436 g M) : ∃ c : ℕ, ∀ (τ : w300491 g) (k : w870640)
    [NumberField k] (c₀ : w529675 g M) (u : w529675 g M → k) (𝔥 : Lie g) (N P : ℕ) (v : w662671 g ℤ) (a : w529675 g M → ℕ)
    (c₁ : w529675 g M) (𝒬 : Finset ℕ) (H : ℝ), w231743 M k τ → w814753 M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = v455516 M c₀ τ c) → w261936 𝔥 τ → v547096 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → (∃ T, w590911 T ∧ ∀ c ∈ T, u c ≠ 0) → (∀ c, a c ≤ P) → 𝒬.Nonempty →
    (∀ p ∈ 𝒬, w678882 k u a c₁ p) → v721114 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  classical
  obtain ⟨m, I, hI⟩ := v498322 g M
  obtain ⟨c, hw⟩ := v068534 hC hH g M m lv
  refine ⟨c, fun τ k _ c₀ u 𝔥 N P v a c₁ 𝒬 H w660186 n0 hu w437290 hpr w260135 hk hN H0 hh ⟨T, hT, w744651⟩ ha ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := w833992 lv
  obtain ⟨w617143, -⟩ := w064272 M0
  have w533896 : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨z0, a0, ⟨b, hb⟩, -⟩ := hQ p₁ hp₁
  obtain ⟨y, yz, w884323, -, -, w619415, w090252, w661104, w170230, w264725⟩ := hI k (u c₁) ⟨_, w660186.2.2.1⟩ 0 0 u u
    (fun c => u c ^ a c₁ / u c₁ ^ a c) fun c => (u c ^ a c₁ / u c₁ ^ a c)⁻¹
  have hat : w588642 I c₀ τ τ fun i => y i :=
    ⟨w660186.1, w660186.1, n0, n0, by simp only [w884323], fun c => ⟨by simp only [w619415, hu], by simp only [w090252, hu]⟩⟩
  have his : Is I P y (.inr (Finset.univ.filter fun c => u c = 0, a, c₁)) := by
    refine ⟨by simpa using z0, a0, ha, by rw [yz, w619415], fun c => by rw [w619415, w090252], fun c hc => by simpa [w619415] using hc,
      fun c hc => ⟨?_, ?_⟩, ⟨T, hT, Finset.disjoint_left.2 fun c hc => by simpa using w744651 c hc⟩, b,
      fun c hc => by simpa using hb c hc⟩
    · rw [w619415, yz, w661104, mul_div_cancel₀ _ (pow_ne_zero _ z0)]
    · rw [w661104, w170230]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using hc)) (pow_ne_zero _ z0))
  have w047994 : (1 : ℝ) ≤ P := Nat.one_le_cast.2 (by omega)
  have q0 : (P : ℝ) * H ≤ P ^ 2 * H := mul_le_mul_of_nonneg_right (by nlinarith) H0
  have w087246 : H ≤ P * H := le_mul_of_one_le_left H0 w047994
  have w105579 : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have w358612 : (0 : ℝ) ≤ P ^ 2 := by positivity
  have hp : ∀ c c', Height.logHeight₁ (u c ^ a c') ≤ P * H := fun c c' => by
    rw [Height.logHeight₁_pow]
    exact mul_le_mul (Nat.cast_le.2 (ha c')) (hh c) (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have w650935 : (⟨_, w660186.2.2.1⟩ : k) ^ (8 * M ^ 2) = 1 := Subtype.ext w617143
  refine hw I c₀ _ τ τ k y 𝔥 N P v (fun _ => 0) 𝒬 H H0 hat his (by rwa [yz]) w437290 hpr w260135
    (hk.trans (Nat.le_self_pow two_ne_zero P)) hN (w264725 (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hh c₁]
  · rw [w614157 w533896 w650935]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · intro c; linarith [hh c]
  · intro c; linarith [hh c]
  · intro c; linarith [hp c c₁, hp c₁ c, w910292 (u c ^ a c₁) (u c₁ ^ a c)]
  · intro c; rw [Height.logHeight₁_inv]; linarith [hp c c₁, hp c₁ c, w910292 (u c ^ a c₁) (u c₁ ^ a c)]
  intro p hp
  obtain ⟨-, -, -, pp, pM, w, π, vp, w837908, w553975, w382937, ord⟩ := hQ p hp
  have mem : ∀ c, u c ∈ w := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · rw [e]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, ord c e]; exact pow_le_one' w553975.le _
  have un : ∀ c, u c ^ a c₁ / u c₁ ^ a c = 0 ∨ w.valuation (u c ^ a c₁ / u c₁ ^ a c) = 1 := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · left; rw [e, zero_pow a0.ne', zero_div]
    · right
      rw [map_div₀, map_pow, map_pow, ord c e, ord c₁ z0, ← pow_mul, ← pow_mul, mul_comm]
      exact div_self (pow_ne_zero _ ((map_ne_zero _).2 w837908))
  refine ⟨pp, w160568 lv pM, w, vp, w264725 (· ∈ w) (mem c₁) ((w.valuation_le_one_iff _).1 (w536944 w w533896 w650935).le)
    (zero_mem w) (zero_mem w) mem mem (fun c => ?_) fun c => ?_,
    by rw [yz, ord c₁ z0]; exact pow_lt_one' w553975 a0.ne', fun O e l lp Pl w805183 hl => ?_⟩
  · rcases un c with e | e
    · rw [e]; exact zero_mem w
    · exact (w.valuation_le_one_iff _).1 e.le
  · rcases un c with e | e
    · rw [e, _root_.inv_zero]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, map_inv₀, e, inv_one]
  subst e
  have e1 := ord c₁ z0
  rw [← map_pow] at e1
  refine h2 g M lv c₀ τ k 𝔥 N v l (a c₁) O _ π w660186 n0 w437290 hpr lp w805183
    (w578331 pp lp pM hl (by simpa using (w559312 _ O _).1 vp)) π.2 (fun e => w837908 (Subtype.ext e))
    ((w559312 _ O _).1 w553975) (fun x hx h => (w042375 _ O ⟨x, hx⟩ π).1 (w382937 _ ((w559312 _ O _).2 h))) ?_
    fun h => absurd (Nat.le_of_dvd a0 h) (not_le.2 (lt_of_le_of_lt (ha c₁) Pl))
  rw [yz, ← map_pow]
  exact le_antisymm ((w042375 _ O _ _).1 e1.le) ((w042375 _ O _ _).1 e1.ge)
end w810138.w527224.w456837
