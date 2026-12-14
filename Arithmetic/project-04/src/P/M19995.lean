import P.M66377

noncomputable section

open MvPolynomial w439130.V.w052580 Filter

namespace w439130.w772194.v795747.w337283

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : v827334 k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem w620716 {b : Fin (Y.M + 1)} {J : Submodule (Y.w667821 b) K} {w : w849910 k K} :
    w ∈ w714957 Y b J ↔ (∀ a ∈ Y.w667821 b, w.1 a ∈ Y.w667821 b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.w667821 b :=
  Iff.rfl

theorem w384780 {b : Fin (Y.M + 1)} {N : Submodule (Y.w667821 b) (w849910 k K)}
    {ω : Module.Dual K (w849910 k K)} : ω ∈ w865887 Y b N ↔ ∀ w ∈ N, ω w ∈ Y.w667821 b :=
  Iff.rfl

theorem w989419 (c : K) (w : w849910 k K) (y : K) : w063778 (c • w) y = c * w063778 w y := by
  simp only [w063778, Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul]
  ring

theorem w139277 {W : Type} [AddCommGroup W] [Module K W] (Y : v827334 k K) (b : Fin (Y.M + 1))
    (E t : ℕ) {R : ℕ} (f : Fin R → W) :
    Submodule.span (Y.w667821 b) (Set.range fun i => (Y.x b ^ E)⁻¹ • f i) =
      Submodule.span (Y.w667821 b) (Set.range fun j : Fin (R * (Y.M + 1)) =>
        (Y.x b ^ (E + t))⁻¹ •
          (Y.x (finProdFinEquiv.symm j).2 ^ t • f (finProdFinEquiv.symm j).1)) := by
  have hb := Y.x_ne b
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    refine ⟨finProdFinEquiv (i, b), ?_⟩
    simp only [Equiv.symm_apply_apply, smul_smul]
    congr 1
    rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hb), mul_one]
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hmem : (Y.x (finProdFinEquiv.symm j).2 / Y.x b) ^ t ∈ Y.w667821 b :=
      pow_mem (w834210 Y b _) t
    have := Submodule.smul_mem (Submodule.span (Y.w667821 b) (Set.range fun i => (Y.x b ^ E)⁻¹ • f i))
      (⟨_, hmem⟩ : Y.w667821 b) (Submodule.subset_span ⟨(finProdFinEquiv.symm j).1, rfl⟩)
    rw [SetLike.mem_coe]
    convert this using 1
    rw [Subalgebra.smul_def]
    simp only [smul_smul]
    congr 1
    rw [div_pow, pow_add, mul_inv, div_eq_mul_inv]
    ring

theorem w561786 (b : Fin (Y.M + 1)) (J : Submodule (Y.w667821 b) K) :
    ((0, 1) : w849910 k K) ∈ w714957 Y b J := by
  refine w620716.2 ⟨fun a _ => ?_, fun h _ => ?_, ?_⟩
  · simp
  · simp
  · simp

theorem w297414 {b : Fin (Y.M + 1)} {J : Submodule (Y.w667821 b) K} {w : w849910 k K}
    (hw : w ∈ w714957 Y b J) (l : Fin (Y.M + 1)) : w063778 w (Y.x l) / Y.x b ∈ Y.w667821 b := by
  obtain ⟨h1, -, h3⟩ := w620716.1 hw
  have hb := Y.x_ne b
  have key : w.1 (Y.x l) = w.1 (Y.x l / Y.x b * Y.x b) := by rw [div_mul_cancel₀ _ hb]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at key
  have : w063778 w (Y.x l) / Y.x b =
      w.1 (Y.x l / Y.x b) + Y.x l / Y.x b * (w.2 + w.1 (Y.x b) / Y.x b) := by
    rw [w063778, key]
    field_simp
    ring
  rw [this]
  exact add_mem (h1 _ (w834210 Y b l)) (mul_mem (w834210 Y b l) h3)

theorem w384582 (hS : w192698 Y₀ Y g d n b₀) (b : Fin (Y.M + 1)) {h : K}
    (hh : h ∈ w685838 Y₀ Y g d (b₀ b) b) : h ∈ Y.w667821 b := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact w929657 hS.homogeneous (hS.w188066 b) l
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact mul_mem a.2 hx

theorem w294475 {b : Fin (Y.M + 1)} {J : Submodule (Y.w667821 b) K} {a h : K}
    (ha : a ∈ Y.w667821 b) (hh : h ∈ J) : a * h ∈ J := by
  simpa [Subalgebra.smul_def] using J.smul_mem ⟨a, ha⟩ hh

theorem w401362 (D : Derivation k K K) {y : K} (hy : y ≠ 0) (m : ℕ) :
    D (y ^ m) = (m : K) * y ^ m * (D y / y) := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    field_simp

theorem w515582 {b : Fin (Y.M + 1)} {J : Submodule (Y.w667821 b) K} {w : w849910 k K} {E : ℕ}
    (hw : (Y.x b ^ E)⁻¹ • w ∈ w714957 Y b J) {h : K} (hh : h ∈ J) (D : ℕ) :
    (w.1 (h * Y.x b ^ D) + (D : K) * w.2 * (h * Y.x b ^ D)) / Y.x b ^ (E + D) ∈ J := by
  obtain ⟨-, h2, h3⟩ := w620716.1 hw
  have hb := Y.x_ne b
  have hmem := add_mem (h2 h hh) (nsmul_mem (w294475 h3 hh) D)
  convert hmem using 1
  rw [nsmul_eq_mul, Derivation.leibniz, w401362 _ hb]
  simp only [Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem w277317 {N : ℕ} (x : Fin N → K) (D : Derivation k K K) (F : MvPolynomial (Fin N) k) :
    D (aeval x F) = ∑ j, aeval x (pderiv j F) * D (x j) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hs : ∀ j, aeval x (pderiv j (p * X i)) =
        aeval x (pderiv j p) * x i + if j = i then aeval x p else 0 := by
      intro j
      rw [Derivation.leibniz, pderiv_X]
      by_cases hji : j = i
      · subst hji
        simp
        ring
      · simp [hji, Ne.symm hji, mul_comm]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp]
    simp_rw [hs, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

theorem w035356 {N : ℕ} (x : Fin N → K) (w : w849910 k K) {F : MvPolynomial (Fin N) k}
    {D : ℕ} (hF : F.IsHomogeneous D) :
    ∑ j, w063778 w (x j) * aeval x (pderiv j F) = w.1 (aeval x F) + (D : K) * w.2 * aeval x F := by
  have he := congrArg (aeval x) hF.sum_X_mul_pderiv
  simp only [map_sum, map_mul, aeval_X, nsmul_eq_mul, map_natCast] at he
  rw [w277317, show (D : K) * w.2 * aeval x F = w.2 * ((D : K) * aeval x F) by ring, ← he,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [w063778]
  ring

theorem w521605 (hF : w343400) (Y : v827334 k K) (e : ℕ) {w : K}
    (hw : ∀ b, w / Y.x b ^ e ∈ Y.w667821 b) :
    ∀ᶠ t in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k, F.IsHomogeneous (e + t) ∧
      aeval Y.x F = Y.x c ^ t * w := by
  have := hF k K Y 1 0 e (fun _ => 1) w fun b => by
    have hm := Submodule.smul_mem (Submodule.span (Y.w667821 b) (Set.range fun _ : Fin 1 =>
      (1 : K) / Y.x b ^ 0)) (⟨_, hw b⟩ : Y.w667821 b) (Submodule.subset_span ⟨0, rfl⟩)
    convert hm using 1
    simp [Subalgebra.smul_def]
  filter_upwards [this] with t ht c
  obtain ⟨A, hA, hAx⟩ := ht c
  exact ⟨A 0, hA 0, by simpa using hAx.symm⟩

theorem w938507 {N : ℕ} {F : MvPolynomial (Fin N) k} {a c : ℕ} (h : a = c)
    (hF : F.IsHomogeneous a) : F.IsHomogeneous c :=
  h ▸ hF

theorem w848259 [CharZero k] (hS : w192698 Y₀ Y g d n b₀) (hT : w164355)
    (hF : w343400) : Nonempty (w001041 Y₀ Y g d b₀) := by
  classical
  obtain ⟨R, w926895, ν, hν⟩ := hT k K (w849910 k K) Y (fun b => w553713 Y₀ Y g d b₀ b)
    (fun b => w969509 b) (w214550 hS)
  obtain ⟨P, E2, ω, hω⟩ := hT k K (Module.Dual K (w849910 k K)) Y
    (fun b => w334086 Y₀ Y g d b₀ b) (fun b => w082921 hS b) (w865589 hS)
  obtain ⟨S, w209888, β, hβ⟩ := hT k K K Y (fun b => w685838 Y₀ Y g d (b₀ b) b)
    (fun b => w177741 b) (w505389 hS)
  have w329500 : ∀ b i, (Y.x b ^ w926895)⁻¹ • ν i ∈ w553713 Y₀ Y g d b₀ b := fun b i => by
    rw [hν b]
    exact Submodule.subset_span ⟨i, rfl⟩
  have w836354 : ∀ b a, (Y.x b ^ E2)⁻¹ • ω a ∈ w334086 Y₀ Y g d b₀ b := fun b a => by
    rw [hω b]
    exact Submodule.subset_span ⟨a, rfl⟩
  have w116073 : ∀ b l, (Y.x b ^ w209888)⁻¹ • β l ∈ w685838 Y₀ Y g d (b₀ b) b := fun b l => by
    rw [hβ b]
    exact Submodule.subset_span ⟨l, rfl⟩
  have w617200 : ∀ i l b, w063778 (ν i) (Y.x l) / Y.x b ^ (w926895 + 1) ∈ Y.w667821 b := fun i l b => by
    have := w297414 (w329500 b i) l
    rw [w989419] at this
    convert this using 1
    have := Y.x_ne b
    rw [pow_succ]
    field_simp
  have w103763 : ∀ i a b, ω a (ν i) / Y.x b ^ (w926895 + E2) ∈ Y.w667821 b := fun i a b => by
    have := (w384780.1 (w836354 b a)) _ (w329500 b i)
    convert this using 1
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    have := Y.x_ne b
    rw [pow_add]
    field_simp
  have huc : ∀ a b, ω a (0, 1) / Y.x b ^ E2 ∈ Y.w667821 b := fun a b => by
    have := (w384780.1 (w836354 b a)) _ (w561786 b _)
    convert this using 1
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [inv_mul_eq_div]
  have w971392 : ∀ l b, β l / Y.x b ^ w209888 ∈ Y.w667821 b := fun l b => by
    have := w384582 hS b (w116073 b l)
    rwa [smul_eq_mul, inv_mul_eq_div] at this
  have hu : ∀ a, ∀ᶠ t in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k,
      F.IsHomogeneous (E2 + t) ∧ aeval Y.x F = Y.x c ^ t * ω a (0, 1) :=
    fun a => w521605 hF Y E2 (huc a)
  have hB : ∀ l, ∀ᶠ t in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k,
      F.IsHomogeneous (w209888 + t) ∧ aeval Y.x F = Y.x c ^ t * β l :=
    fun l => w521605 hF Y w209888 (w971392 l)
  obtain ⟨t, w038255, hut, hBt⟩ :=
    ((eventually_ge_atTop 1).and ((eventually_all.2 hu).and (eventually_all.2 hB))).exists
  choose U w340323 w255646 using hut
  choose w439279 w081617 w500740 using hBt
  let w788783 : Fin R → Fin S → Fin (Y.M + 1) → K := fun i l c' =>
    (ν i).1 (Y.x c' ^ t * β l) + ((w209888 + t : ℕ) : K) * (ν i).2 * (Y.x c' ^ t * β l)
  have hwk : ∀ i l c' b, w788783 i l c' / Y.x b ^ (w209888 + (w926895 + t)) ∈
      Submodule.span (Y.w667821 b) (Set.range fun l' => β l' / Y.x b ^ w209888) := fun i l c' b => by
    have hh : (Y.x c' / Y.x b) ^ t * ((Y.x b ^ w209888)⁻¹ • β l) ∈ w685838 Y₀ Y g d (b₀ b) b :=
      w294475 (pow_mem (w834210 Y b c') t) (w116073 b l)
    have := w515582 (w329500 b i) hh (w209888 + t)
    have e1 : (Y.x c' / Y.x b) ^ t * ((Y.x b ^ w209888)⁻¹ • β l) * Y.x b ^ (w209888 + t) =
        Y.x c' ^ t * β l := by
      have := Y.x_ne b
      rw [smul_eq_mul, div_pow, pow_add]
      field_simp
    rw [e1, show w926895 + (w209888 + t) = w209888 + (w926895 + t) by omega, hβ b] at this
    have w181343 : (Set.range fun l' => β l' / Y.x b ^ w209888) =
        Set.range fun l' => (Y.x b ^ w209888)⁻¹ • β l' := by
      congr 1
      funext l'
      rw [smul_eq_mul, inv_mul_eq_div]
    rw [w181343]
    exact this
  have hK : ∀ i l c', ∀ᶠ T in atTop, ∀ c, ∃ A : Fin S → MvPolynomial (Fin (Y.M + 1)) k,
      (∀ l', (A l').IsHomogeneous (w926895 + t + T)) ∧
        Y.x c ^ T * w788783 i l c' = ∑ l', aeval Y.x (A l') * β l' :=
    fun i l c' => hF k K Y S w209888 (w926895 + t) β (w788783 i l c') (hwk i l c')
  have hσ : ∀ i l, ∀ᶠ T in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k,
      F.IsHomogeneous (w926895 + 1 + (T + t)) ∧
        aeval Y.x F = Y.x c ^ (T + t) * w063778 (ν i) (Y.x l) :=
    fun i l => (tendsto_add_atTop_nat t).eventually (w521605 hF Y (w926895 + 1) (w617200 i l))
  have hθ : ∀ i a, ∀ᶠ T in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k,
      F.IsHomogeneous (w926895 + E2 + (T + t)) ∧ aeval Y.x F = Y.x c ^ (T + t) * ω a (ν i) :=
    fun i a => (tendsto_add_atTop_nat t).eventually (w521605 hF Y (w926895 + E2) (w103763 i a))
  obtain ⟨T, w940100, w437934, w040200⟩ := ((eventually_all.2 fun i => eventually_all.2 (hσ i)).and
    ((eventually_all.2 fun i => eventually_all.2 (hθ i)).and
      (eventually_all.2 fun i => eventually_all.2 fun l => eventually_all.2 (hK i l)))).exists
  choose w421579 w404893 w028527 using w940100
  choose w385834 w412714 w855550 using w437934
  choose Af w937354 w447590 using w040200
  have hkv : ∀ i m c' c, aeval Y.x (∑ w403562, w421579 i w403562 c * pderiv w403562 (w439279 m c')) =
      Y.x c ^ t * ∑ l'', aeval Y.x (Af i m c' c l'') * β l'' := by
    intro i m c' c
    rw [map_sum]
    simp_rw [map_mul, w028527, mul_assoc, ← Finset.mul_sum]
    rw [w035356 Y.x (ν i) (w081617 m c'), w500740, ← w447590 i m c' c]
    simp only [w788783]
    ring
  refine ⟨{
    R := R * (Y.M + 1), P := P * (Y.M + 1), S := S * (Y.M + 1)
    e := w926895 + (T + t) + 1, kf := E2 + (t - 1), eB := w209888 + t
    ν := fun j => Y.x (finProdFinEquiv.symm j).2 ^ (T + t) • ν (finProdFinEquiv.symm j).1
    ω := fun a => Y.x (finProdFinEquiv.symm a).2 ^ t • ω (finProdFinEquiv.symm a).1
    β := fun l => Y.x (finProdFinEquiv.symm l).2 ^ t • β (finProdFinEquiv.symm l).1
    σ := fun j l => w421579 (finProdFinEquiv.symm j).1 l (finProdFinEquiv.symm j).2
    θ := fun j a => X (finProdFinEquiv.symm a).2 ^ t *
      w385834 (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm j).2
    u := fun a => U (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
    B := fun l => w439279 (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
    w473216 := by omega
    w076502 := by omega
    w051546 := fun j l => w938507 (by omega) (w404893 _ _ _)
    w871159 := fun j a => w938507 (by omega) ((isHomogeneous_X_pow _ t).mul (w412714 _ _ _))
    w033337 := fun a => w938507 (by omega) (w340323 _ _)
    w871772 := fun l => w081617 _ _
    w157659 := fun j l => by rw [w028527, w989419]
    w132438 := fun j a => by
      simp only [map_mul, map_pow, aeval_X, w855550, LinearMap.smul_apply, map_smul, smul_eq_mul]
      ring
    w197113 := fun a => by simp only [w255646, LinearMap.smul_apply, smul_eq_mul]
    w757942 := fun l => by rw [w500740, smul_eq_mul]
    w711280 := fun b => (hν b).trans (by
      rw [Nat.add_sub_cancel]; exact w139277 Y b w926895 (T + t) ν)
    w513246 := fun b => (hω b).trans (by
      rw [show E2 + (t - 1) + 1 = E2 + t by omega]; exact w139277 Y b E2 t ω)
    w627126 := fun b => (hβ b).trans (w139277 Y b w209888 t β)
    w990904 := fun j l => ?_ }⟩
  refine ⟨fun l' => if (finProdFinEquiv.symm l').2 = (finProdFinEquiv.symm j).2 then
      Af (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
        (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm l').1 else 0, fun l' => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact w938507 (by omega) (w937354 _ _ _ _ _)
    · exact isHomogeneous_zero _ _ _
  · rw [hkv, map_sum, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Equiv.symm_apply_apply, map_mul, apply_ite (aeval Y.x), map_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, w500740]
    ring

end w439130.w772194.v795747.w337283
