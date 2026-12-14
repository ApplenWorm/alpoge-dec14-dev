import Mathlib
import P.M45041
import P.M54529

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w868203

open w733392.w556726 w733392.w556726.Z MvPolynomial

noncomputable section

section Basic

variable {l : ℂ} (Λ : v885827 l)

theorem w656051 (v w : Fin 4 → ℂ) (b : w704041) : Λ.w269440 v (Λ.w269440 w b) = Λ.w269440 w (Λ.w269440 v b) := by
  have h := congrArg (fun D : Derivation ℂ w704041 w704041 => D b) (w080870.w089065 Λ v w)
  simp only [Derivation.commutator_apply] at h
  exact sub_eq_zero.mp h

theorem w434880 (v w : Fin 4 → ℂ) : Λ.w269440 (v - w) = Λ.w269440 v - Λ.w269440 w := by
  have : v - w = v + (-1 : ℂ) • w := by rw [neg_one_smul, sub_eq_add_neg]
  rw [this, Z.w493598, Z.w867374, neg_one_smul, sub_eq_add_neg]

theorem w361299 (i : Fin 4) : Λ.w175369 i (w139685 i) = 2 * w491099 i := by
  have h := w080870.w257837 Λ i (Fin.castAdd 4 i)
  rw [Pi.single_eq_same, Pi.single_apply, if_neg (w080870.w918509 i i)] at h
  simpa [w139685] using h

theorem w935868 (i : Fin 4) :
    Λ.w175369 i (w491099 i) = Polynomial.aeval (w139685 i) (Polynomial.derivative (Λ.w249014 i)) := by
  have h := w080870.w257837 Λ i (Fin.natAdd 4 i)
  rw [Pi.single_eq_same, Pi.single_apply,
    if_neg (fun e => w080870.w918509 i i e.symm)] at h
  simpa [w491099] using h

theorem w404328 (k i : Fin 4) :
    Λ.w175369 k (w491099 i ^ 2 - Polynomial.aeval (w139685 i) (Λ.w249014 i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval]
  by_cases h : k = i
  · subst h
    rw [w361299, w935868]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  · rw [w080870.w308477 Λ h, w080870.w402236 Λ h]
    simp

theorem w620472 (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.w269440 v (w491099 i ^ 2 - Polynomial.aeval (w139685 i) (Λ.w249014 i)) = 0 := by
  have key : ∀ t : Finset (Fin 4),
      (∑ k ∈ t, v k • Λ.w175369 k) (w491099 i ^ 2 - Polynomial.aeval (w139685 i) (Λ.w249014 i)) = 0 := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Derivation.add_apply, Derivation.smul_apply, ih, w404328]
      simp
  exact key Finset.univ

theorem w158376 {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (v799669 J) V)
    (x : Fin 4 → ℂ) : proj h x ∈ v799669 J ∧ x - proj h x ∈ V := by
  refine ⟨by simp [proj], ?_⟩
  have := Submodule.projection_add_projection_eq_self h x
  have h2 : x - proj h x = V.projection (v799669 J) h.symm x := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact this.symm
  rw [h2]
  simp

theorem w902162 (x la : Fin 4 → ℂ) (hla : la ∈ Λ.w156585) : Λ.v034202 (x + la) = Λ.v034202 x := by
  have hl : ∀ i, la i ∈ (Λ.w683382 i).lattice := fun i =>
    hla i (Set.mem_univ i)
  unfold v885827.v034202
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [Fin.addCases_left, v885827.v617636, Pi.add_apply]
    rw [PeriodPair.weierstrassP_add_coe (Λ.w683382 i) (x i) ⟨la i, hl i⟩]
  · simp only [Fin.addCases_right, v885827.v325544, Pi.add_apply]
    rw [PeriodPair.derivWeierstrassP_add_coe (Λ.w683382 i) (x i) ⟨la i, hl i⟩]

theorem w513722 (w563910 : w929137) (p : Ideal w704041) {J : Finset (Fin 4)}
    (h : IsCompl (v799669 J) (Stab Λ p)) (z la : Fin 4 → ℂ) (hla : la ∈ Λ.w156585) (hz : z ∈ w381933 Λ p)
    (hf : w815209 Λ (z + proj h la)) : ∀ b ∈ p, MvPolynomial.aeval (Λ.v034202 (z + proj h la)) b = 0 := by
  obtain ⟨_, w573381⟩ := w158376 h la
  set v := la - proj h la with w826706
  have hl : ∀ i, la i ∈ (Λ.w683382 i).lattice := fun i =>
    hla i (Set.mem_univ i)
  have e : z + proj h la = (z + -v) + la := by
    rw [w826706]
    abel
  have hfin : w815209 Λ (z + -v) := by
    intro i hi
    apply hf i
    rw [e]
    exact (Λ.w683382 i).lattice.add_mem hi (hl i)
  have hmem := w563910 l Λ p z (-v) hz (Submodule.neg_mem _ w573381) hfin
  intro b hb
  rw [e, w902162 Λ _ _ hla]
  exact hmem.2 b hb

end Basic

section w731238

variable {l : ℂ} (Λ : v885827 l)

def v987712 (ws : List (Bool × (Fin 4 → ℂ))) (b : w704041) : w704041 :=
  ws.foldl (fun acc x => Λ.w269440 x.2 acc) b

def w361913 (ws : List (Bool × (Fin 4 → ℂ))) : ℕ := ws.countP (fun x => x.1)

def v225906 (V W : Submodule ℂ (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) : Prop :=
  ∀ x ∈ ws, (x.1 = true → x.2 ∈ W) ∧ (x.1 = false → x.2 ∈ V)

theorem w900974 (x : Bool × (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) (b : w704041) :
    v987712 Λ (x :: ws) b = v987712 Λ ws (Λ.w269440 x.2 b) := rfl

theorem w063139 (b : w704041) : v987712 Λ [] b = b := rfl

theorem w300695 (x : Bool × (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) :
    w361913 (x :: ws) = w361913 ws + if x.1 then 1 else 0 := by
  unfold w361913
  rw [List.countP_cons]

theorem w311449 (ws : List (Bool × (Fin 4 → ℂ))) (a b : w704041) :
    v987712 Λ ws (a + b) = v987712 Λ ws a + v987712 Λ ws b := by
  induction ws generalizing a b with
  | nil => rfl
  | cons x ws ih => rw [w900974, w900974, w900974, map_add, ih]

theorem v501751 (ws : List (Bool × (Fin 4 → ℂ))) (c : ℂ) (b : w704041) :
    v987712 Λ ws (c • b) = c • v987712 Λ ws b := by
  induction ws generalizing b with
  | nil => rfl
  | cons x ws ih => rw [w900974, w900974, Derivation.map_smul, ih]

theorem w471671 (ws : List (Bool × (Fin 4 → ℂ))) : v987712 Λ ws 0 = 0 := by
  simpa using v501751 Λ ws 0 0

theorem w720533 (ws : List (Bool × (Fin 4 → ℂ))) (v : Fin 4 → ℂ) (b : w704041) :
    v987712 Λ ws (Λ.w269440 v b) = Λ.w269440 v (v987712 Λ ws b) := by
  induction ws generalizing b with
  | nil => rfl
  | cons x ws ih => rw [w900974, w900974, w656051, ih]

variable (p : Ideal w704041) (V W : Submodule ℂ (Fin 4 → ℂ))

theorem w889865 (ws : List (Bool × (Fin 4 → ℂ))) (hws : v225906 V W ws) :
    ∀ (t : ℕ) (c b : w704041), (∀ ws', v225906 V W ws' → w361913 ws' ≤ t → v987712 Λ ws' b ∈ p) →
      w361913 ws ≤ t → v987712 Λ ws (c * b) ∈ p := by
  induction ws with
  | nil =>
    intro t c b hb _
    exact p.mul_mem_left c (hb [] (fun x hx => absurd hx List.not_mem_nil) (Nat.zero_le _))
  | cons x ws ih =>
    intro t c b hb hc
    have w023248 : v225906 V W ws := fun y hy => hws y (List.mem_cons_of_mem _ hy)
    have hx := hws x List.mem_cons_self
    rw [w300695] at hc
    rw [w900974, Derivation.leibniz, smul_eq_mul, smul_eq_mul, w311449]
    refine p.add_mem ?_ ?_
    · refine ih w023248 (t - if x.1 then 1 else 0) c (Λ.w269440 x.2 b) (fun ws' w573381 w621878 => ?_) (by omega)
      rw [← w900974]
      refine hb (x :: ws') (fun y hy => ?_) ?_
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact w573381 y hy
      · rw [w300695]
        omega
    · rw [mul_comm]
      exact ih w023248 t (Λ.w269440 x.2 c) b hb (by omega)

def w786328 (t : ℕ) : Ideal w704041 where
  carrier := {b | ∀ ws, v225906 V W ws → w361913 ws ≤ t → v987712 Λ ws b ∈ p}
  add_mem' := by
    intro a b ha hb ws w573381 hc
    rw [w311449]
    exact p.add_mem (ha ws w573381 hc) (hb ws w573381 hc)
  zero_mem' := by
    intro ws _ _
    rw [w471671]
    exact p.zero_mem
  smul_mem' := by
    intro c b hb ws w573381 hc
    exact w889865 Λ p V W ws w573381 _ c b hb hc

theorem w816692 {t : ℕ} {b : w704041} :
    b ∈ w786328 Λ p V W t ↔ ∀ ws, v225906 V W ws → w361913 ws ≤ t → v987712 Λ ws b ∈ p := Iff.rfl

theorem w927589 {t : ℕ} {b : w704041} (hb : b ∈ w786328 Λ p V W t) : b ∈ p :=
  hb [] (fun x hx => absurd hx List.not_mem_nil) (Nat.zero_le _)

theorem w833503 {t t' : ℕ} (w654578 : t' ≤ t) {b : w704041} (hb : b ∈ w786328 Λ p V W t) :
    b ∈ w786328 Λ p V W t' :=
  fun ws w573381 hc => hb ws w573381 (hc.trans w654578)

theorem w636696 {t : ℕ} {v : Fin 4 → ℂ} (w573381 : v ∈ V) {b : w704041} (hb : b ∈ w786328 Λ p V W t) :
    Λ.w269440 v b ∈ w786328 Λ p V W t := by
  intro ws hws hc
  rw [← w900974 Λ (false, v)]
  refine hb _ (fun y hy => ?_) (by rw [w300695]; simpa using hc)
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨fun h => absurd h (by simp), fun _ => w573381⟩
  · exact hws y hy

theorem w534151 {t : ℕ} {w : Fin 4 → ℂ} (hw : w ∈ W) {b : w704041} (hb : b ∈ w786328 Λ p V W (t + 1)) :
    Λ.w269440 w b ∈ w786328 Λ p V W t := by
  intro ws hws hc
  rw [← w900974 Λ (true, w)]
  refine hb _ (fun y hy => ?_) (by rw [w300695]; simpa using hc)
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨fun _ => hw, fun h => absurd h (by simp)⟩
  · exact hws y hy

end w731238

section w178203

variable {l : ℂ} (Λ : v885827 l)

theorem w216280 (p : Ideal w704041) {J : Finset (Fin 4)} (h : IsCompl (v799669 J) (Stab Λ p)) {t : ℕ}
    {x : Fin 4 → ℂ} (hx : x ∈ Λ.w925005.map (proj h)) {b : w704041}
    (hb : b ∈ w786328 Λ p (Stab Λ p) Λ.w925005 (t + 1)) : Λ.w269440 x b ∈ w786328 Λ p (Stab Λ p) Λ.w925005 t := by
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
  have e : proj h w = w - (w - proj h w) := by abel
  rw [e, w434880, Derivation.sub_apply]
  exact Submodule.sub_mem _ (w534151 Λ p _ _ hw hb)
    (w833503 Λ p _ _ (Nat.le_succ t) (w636696 Λ p _ _ (w158376 h w).2 hb))

def w467740 (F : MvPolynomial (Fin 4) ℂ) (s : ℕ) : Submodule ℂ w704041 :=
  Submodule.span ℂ {b | ∃ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ s ∧ b = Λ.w635076 κ (w843103 F)}

theorem w718559 {w : Fin 4 → ℂ} (hw : w ∈ Λ.w925005) :
    ∃ c0 c1 : ℂ, w = c0 • Λ.w247127 + c1 • Λ.w187560 := by
  obtain ⟨c, rfl⟩ := hw
  refine ⟨c 0, c 1, ?_⟩
  funext k
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, v885827.w247127, v885827.w187560,
    mul_comm]

theorem w340812 (κ : Fin 2 → ℕ) (b : w704041) :
    Λ.w269440 Λ.w247127 (Λ.w635076 κ b) = Λ.w635076 ![κ 0 + 1, κ 1] b := by
  simp only [v885827.w635076, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [Function.iterate_succ_apply']

theorem w701078 (κ : Fin 2 → ℕ) (b : w704041) :
    Λ.w269440 Λ.w187560 (Λ.w635076 κ b) = Λ.w635076 ![κ 0, κ 1 + 1] b := by
  have hc : Function.Commute (Λ.w269440 Λ.w187560) (Λ.w269440 Λ.w247127) := fun x => w656051 Λ _ _ x
  simp only [v885827.w635076, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [(hc.iterate_right (κ 0)) _, Function.iterate_succ_apply']

theorem w675631 (F : MvPolynomial (Fin 4) ℂ) (s : ℕ) {w : Fin 4 → ℂ} (hw : w ∈ Λ.w925005) {b : w704041}
    (hb : b ∈ w467740 Λ F s) : Λ.w269440 w b ∈ w467740 Λ F (s + 1) := by
  obtain ⟨c0, c1, rfl⟩ := w718559 Λ hw
  have hle : w467740 Λ F s ≤ (w467740 Λ F (s + 1)).comap (Λ.w269440 (c0 • Λ.w247127 + c1 • Λ.w187560)).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    show Λ.w269440 (c0 • Λ.w247127 + c1 • Λ.w187560) (Λ.w635076 κ (w843103 F)) ∈ w467740 Λ F (s + 1)
    rw [Z.w493598, Z.w867374, Z.w867374, Derivation.add_apply, Derivation.smul_apply,
      Derivation.smul_apply, w340812, w701078]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    · exact ⟨_, by simp; omega, rfl⟩
    · exact ⟨_, by simp; omega, rfl⟩
  exact hle hb

theorem w109300 (F : MvPolynomial (Fin 4) ℂ) (p : Ideal w704041) {s N : ℕ} (hsN : s ≤ N)
    (hp : w641319 Λ F N ≤ p) {b : w704041} (hb : b ∈ w467740 Λ F s) : b ∈ p := by
  have : w467740 Λ F s ≤ p.restrictScalars ℂ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩
    exact hp (Ideal.mem_sup_right (Ideal.subset_span ⟨κ, hκ.trans hsN, rfl⟩))
  exact this hb

theorem w858290 (F : MvPolynomial (Fin 4) ℂ) (p : Ideal w704041) (N : ℕ) (hp : w641319 Λ F N ≤ p)
    (ws : List (Bool × (Fin 4 → ℂ))) (hws : v225906 (Stab Λ p) Λ.w925005 ws) :
    ∀ (t s : ℕ) (b : w704041), w361913 ws ≤ t → b ∈ w467740 Λ F s → s + t + 1 ≤ N → v987712 Λ ws b ∈ p := by
  induction ws with
  | nil => intro t s b _ hb hst; exact w109300 Λ F p (by omega) hp hb
  | cons x ws ih =>
    intro t s b hc hb hst
    have w023248 : v225906 (Stab Λ p) Λ.w925005 ws := fun y hy => hws y (List.mem_cons_of_mem _ hy)
    have hx := hws x List.mem_cons_self
    rw [w300695] at hc
    rw [w900974]
    cases hx1 : x.1 with
    | true =>
      rw [hx1] at hc
      simp only [if_true] at hc
      exact ih w023248 (t - 1) (s + 1) _ (by omega) (w675631 Λ F s (hx.1 hx1) hb) (by omega)
    | false =>
      rw [hx1] at hc
      rw [w720533]
      exact (hx.2 hx1) _ (ih w023248 t s b (by simpa using hc) hb hst)

theorem w212493 (F : MvPolynomial (Fin 4) ℂ) (p : Ideal w704041) (T' r : ℕ) (hT : 1 ≤ T')
    (hp : w641319 Λ F ((r + 1) * T') ≤ p) : w641319 Λ F (r * T') ≤ w786328 Λ p (Stab Λ p) Λ.w925005 (T' - 1) := by
  refine sup_le ?_ ?_
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩ ws _ _
    cases ws with
    | nil => exact hp (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    | cons x ws => rw [w900974, w620472, w471671]; exact p.zero_mem
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩ ws hws hc
    refine w858290 Λ F p _ hp ws hws (T' - 1) (r * T') _ hc
      (Submodule.subset_span ⟨κ, hκ, rfl⟩) ?_
    rw [add_mul, one_mul]
    omega

theorem w092162 (p : Ideal w704041) {J : Finset (Fin 4)} (h : IsCompl (v799669 J) (Stab Λ p))
    {x : Fin 4 → ℂ} (k : ℕ) (hx : 0 < k → x ∈ Λ.w925005.map (proj h)) :
    ∀ (t : ℕ) (b : w704041), k ≤ t → b ∈ w786328 Λ p (Stab Λ p) Λ.w925005 t →
      (⇑(Λ.w269440 x))^[k] b ∈ w786328 Λ p (Stab Λ p) Λ.w925005 (t - k) := by
  induction k with
  | zero => intro t b _ hb; simpa using hb
  | succ k ih =>
    intro t b hk hb
    rw [Function.iterate_succ_apply']
    have h1 := ih (fun w532320 => hx (Nat.succ_pos k)) t b (by omega) hb
    have e : t - k = (t - (k + 1)) + 1 := by omega
    rw [e] at h1
    exact w216280 Λ p h (hx (Nat.succ_pos k)) h1

theorem w439318 (p : Ideal w704041) {J : Finset (Fin 4)} (h : IsCompl (v799669 J) (Stab Λ p)) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (μ : Fin m →₀ ℕ)
    (hu : ∀ j, 0 < μ j → u j ∈ Λ.w925005.map (proj h)) (L : List (Fin m)) :
    ∀ (t : ℕ) (b : w704041), (L.map μ).sum ≤ t → b ∈ w786328 Λ p (Stab Λ p) Λ.w925005 t →
      (L.foldr (fun j g => (⇑(Λ.w269440 (u j)))^[μ j] ∘ g) id) b ∈
        w786328 Λ p (Stab Λ p) Λ.w925005 (t - (L.map μ).sum) := by
  induction L with
  | nil => intro t b _ hb; simpa using hb
  | cons j L ih =>
    intro t b hs hb
    simp only [List.map_cons, List.sum_cons] at hs ⊢
    simp only [List.foldr_cons, Function.comp_apply]
    have h1 := ih t b (by omega) hb
    have h2 := w092162 Λ p h (μ j) (hu j) _ _ (by omega) h1
    have e : t - (L.map μ).sum - μ j = t - (μ j + (L.map μ).sum) := by omega
    rwa [e] at h2

def w891159 {m : ℕ} (w : Fin m → ℕ) (N : ℕ) : Ideal (MvPowerSeries (Fin m) ℂ) where
  carrier := {f | ∀ d, Finsupp.weight w d < N → MvPowerSeries.coeff d f = 0}
  add_mem' := by
    intro a b ha hb d hd
    rw [map_add, ha d hd, hb d hd, add_zero]
  zero_mem' := by
    intro d _
    simp
  smul_mem' := by
    intro c f hf d hd
    classical
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have : Finsupp.weight w x.2 < N := by
      refine lt_of_le_of_lt ?_ hd
      rw [← hx, map_add]
      exact Nat.le_add_left _ _
    rw [hf _ this, mul_zero]

end w178203

end

end w733392.w556726.w868203

namespace w733392.w556726

open w733392.w556726.Z w733392.w556726.w868203

theorem w164489 (w563910 : w929137) : w592208 := by
  intro l Λ F T' r p J h Γ p1 m u hp hu hΓ γ hγ f hf
  rcases Nat.eq_zero_or_pos T' with hT | hT
  · subst hT
    simp
  have hle : w026291 Λ F (r * T') p J Γ p1 u γ ≤ w891159 (wt (sig Λ h) T') T' := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨z, b, hz, hb, rfl⟩ d hd
    obtain ⟨la, hla, w697603⟩ := hΓ γ hγ
    have hw : Finsupp.weight (wt (sig Λ h) T') d = ∑ j, d j * wt (sig Λ h) T' j := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp [smul_eq_mul]
      · intro i; simp
    have hsupp : ∀ j, 0 < d j → (j : ℕ) < sig Λ h := by
      intro j hj
      by_contra hn
      have h1 : d j * wt (sig Λ h) T' j ≤ ∑ j, d j * wt (sig Λ h) T' j :=
        Finset.single_le_sum (f := fun j => d j * wt (sig Λ h) T' j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
      have h2 : wt (sig Λ h) T' j = T' := by simp [wt, hn]
      rw [h2] at h1
      have : T' ≤ d j * T' := Nat.le_mul_of_pos_left T' hj
      omega
    have hsum : ((List.finRange m).map d).sum ≤ T' - 1 := by
      rw [← Fin.sum_univ_def]
      have : ∑ j, d j = ∑ j, d j * wt (sig Λ h) T' j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases Nat.eq_zero_or_pos (d j) with h0 | h0
        · simp [h0]
        · simp [wt, hsupp j h0]
      omega
    have w959584 := w212493 Λ F p T' r hT hp hb
    have w601594 := w439318 Λ p h u d (fun j hj => hu j (hsupp j hj)) (List.finRange m) (T' - 1)
      b hsum w959584
    have w579418 := w513722 Λ w563910 p h z la hla hz.1 (by rw [w697603]; exact (hz.2.2 γ hγ).1)
      _ (w927589 Λ p _ _ w601594)
    rw [w697603] at w579418
    show (∏ j, ((d j).factorial : ℂ))⁻¹ *
      (MvPolynomial.aeval (Λ.v034202 (z + γ))).toRingHom (w416677 (fun j => Λ.w269440 (u j)) d b) = 0
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w416677]
    rw [w579418, mul_zero]
  exact MvPowerSeries.nat_le_weightedOrder _ (hle hf)

end w733392.w556726

