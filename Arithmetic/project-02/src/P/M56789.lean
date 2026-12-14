import P.M64888
import P.M14573
import P.M96234

noncomputable section

namespace w439130.w893729.w508219
open CategoryTheory Module NumberField IsDedekindDomain w285463 w618655

theorem comp₂ {f : ℕ × ℕ → ℝ} (h : w733139 f) : ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ∀ p, f p ≤ A p :=
  let ⟨B, c, _, b⟩ := h
  ⟨fun p => B (p.1 + p.2), c.comp (Primrec.nat_add.to_comp.comp Computable.fst Computable.snd),
    fun p => (le_abs_self _).trans (w569993.1 (b p))⟩

theorem w360522 {α : Type} [v074912 α] {f : α → ℕ} (h : w733139 f) : w733139 fun a => v874003 (1 / (f a + 1)) :=
  w733139.w874928 (.const (v874003 1)) (by fun_prop) fun a => le_add_of_nonneg_left (f a).cast_nonneg

theorem w488354 {f : ℕ × ℕ × w639696 → ℝ} (h : w733139 f) :
    ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ g d n : ℕ, f (g, d, v874003 (1 / (n + 1))) ≤ A (g, d, n) := by
  obtain ⟨B, c, -, b⟩ : w733139 fun p : ℕ × ℕ × ℕ => f (p.1, p.2.1, v874003 (1 / (p.2.2 + 1))) :=
    h.comp (.v908891 (by fun_prop) (.v908891 (by fun_prop) (w360522 (by fun_prop))))
  exact ⟨fun p => B (p.1 + (p.2.1 + p.2.2)), c.comp (Primrec.nat_add.to_comp.comp Computable.fst
    (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))),
    fun g d n => (le_abs_self _).trans (w569993.1 (b (g, d, n)))⟩

theorem w617520 (f : w002254) (h : w672863) : ∃ c : ℕ × ℕ × w639696 → ℝ, w733139 c ∧ ∀ (g d : ℕ) (ε : ℝ),
    2 ≤ g → 0 < ε → ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F), finrank ℚ F ≤ d → C.w236986 = g →
      v838020 C 2 - v838020 C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
        ∑ᶠ (l) (_ : v259673 C l ≠ 0), (w514118 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + c (g, d, v874003 ε) := by
  obtain ⟨c, w525304, h⟩ := h
  have t : w733139 fun p : ℕ × ℕ × w639696 => v874003 (p.2.2.val / 2) :=
    w733139.w874928 (by fun_prop) (by fun_prop) fun _ => one_le_two
  refine ⟨fun p => c (p.1, p.2.1, 2, v874003 (p.2.2.val / 2)),
    w525304.comp (.v908891 (by fun_prop) (.v908891 (by fun_prop) (.v908891 (by fun_prop) t))), fun g d ε hg hε F _ _ C hd e => ?_⟩
  obtain ⟨A, rfl, hA⟩ := h g d 2 (ε / 2) hg le_rfl (half_pos hε)
  obtain ⟨f1, f2⟩ := f F C
  choose r hr hr' using fun l : HeightOneSpectrum (𝓞 F) => Real.lt_sInf_add_pos (Set.insert_nonempty
    (2 * C.w236986 - 2 : ℝ) (w159855 C.w236986 '' {s | w111095 C (l.valuation F).valuationSubring s})) (half_pos hε)
  have h1 := hA F C f1.toFinset r hd e (fun l hl => (f2 l).1 (by simpa using hl)) fun l _ =>
    e ▸ (hr l).imp Eq.ge fun ⟨s, hs, t⟩ => ⟨s, hs, t.le⟩
  have h2 : ∑ l ∈ f1.toFinset, (r l + ε / 2) * Real.log (Ideal.absNorm l.asIdeal) ≤
      ∑ l ∈ f1.toFinset, (w514118 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (by linarith [show r l < w514118 C l + ε / 2 from hr' l]) (Real.log_natCast_nonneg _)
  have h3 : 0 ≤ ε * Real.log |(discr F : ℝ)| :=
    mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  rw [← finsum_mem_eq_finite_toFinset_sum (fun l => (w514118 C l + ε) * Real.log (Ideal.absNorm l.asIdeal)) f1] at h2
  push_cast at h1
  change _ ≤ _ + ∑ᶠ l ∈ {l | v259673 C l ≠ 0}, _ + _
  linarith

theorem w363991 {F : Type} [Field F] [NumberField F] (C : w285463 F) {g : ℕ} (hg : 2 ≤ g) (e : C.w236986 = g)
    (l : HeightOneSpectrum (𝓞 F)) (hl : v259673 C l ≠ 0) : (1 : ℝ) ≤ w353121 C l ∧ (w353121 C l : ℝ) ≤ 2 * g - 2 := by
  have : 1 ≤ w353121 C l ∧ w353121 C l + 2 ≤ 2 * g := by
    obtain t | ⟨ν, -, s⟩ := w133511.w184962 C l
    · rw [w353121, t, e, ENat.mul_top (by simp), min_eq_left le_top, ENat.toNat_coe]
      omega
    · have : ν ≠ 0 := fun z => hl (by rw [s, z, Nat.cast_zero])
      rw [show w353121 C l = min (2 * g - 2) (3 * ν) by
        rw [w353121, s, e, ← ENat.toNat_coe (min _ _), Nat.mono_cast.map_min, Nat.cast_mul, Nat.cast_ofNat]]
      omega
  exact ⟨by exact_mod_cast this.1, le_sub_iff_add_le.2 (by exact_mod_cast this.2)⟩

theorem w483221 (f : w002254) (s : w942832) (h : w672863) (h' : w186957) : ∃ c : ℕ × ℕ × w639696 → ℝ, w733139 c ∧
    ∀ (g d : ℕ) (ε A : ℝ) (F : Type) [Field F] [NumberField F] (C : w285463 F), 2 ≤ g → 0 < ε →
      c (g, d, v874003 ε) ≤ A → finrank ℚ F ≤ d → C.w236986 = g → v798222 C g ε A := by
  obtain ⟨c₁, t₁, h⟩ := w617520 f h
  obtain ⟨c₂, t₂, h'⟩ := h'
  obtain ⟨u, w753228, w012213⟩ : ∃ u : ℕ × ℕ × w639696 → w639696, w733139 u ∧ ∀ p, u p = v874003 (p.2.2.val / 6) :=
    ⟨_, w733139.w874928 (by fun_prop) (by fun_prop) fun _ => by norm_num, fun _ => rfl⟩
  refine ⟨fun p => 5 * |c₁ (p.1, p.2.1, u p)| + |c₂ (p.1, p.2.1, u p)|, by fun_prop,
    fun g d ε A F _ _ C hg hε hA hd e => ?_⟩
  simp only [w012213] at hA
  have δ0 : 0 < ε / 6 := by positivity
  obtain ⟨f1, f2⟩ := f F C
  have h1 := h g d _ hg δ0 F C hd e
  obtain ⟨_, rfl, h'⟩ := h' g d _ hg δ0
  have h2 := (h' F C f1.toFinset _ hd e (fun l hl => (f2 l).1 (by simpa using hl)) rfl).1
  generalize c₁ _ = A₁ at hA h1
  generalize c₂ _ = A₂ at hA h2
  obtain ⟨c, w382967, c0, w383179, c1⟩ := w135607.v739766 hg
  have fs (k : HeightOneSpectrum (𝓞 F) → ℝ) : ∑ᶠ (l) (_ : v259673 C l ≠ 0), k l = ∑ l ∈ f1.toFinset, k l :=
    finsum_mem_eq_finite_toFinset_sum k f1
  have sp (a b : ℝ) : ∑ l ∈ f1.toFinset, (a * w514118 C l + b) * Real.log (Ideal.absNorm l.asIdeal) =
      a * ∑ l ∈ f1.toFinset, w514118 C l * Real.log (Ideal.absNorm l.asIdeal) +
        b * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) := by
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  have w067502 := fun b => by simpa only [one_mul] using sp 1 b
  have hT : ∑ l ∈ f1.toFinset, w514118 C l * Real.log (Ideal.absNorm l.asIdeal) ≤
      (2 * g - 2) * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right ((w133511.w845604 F C l (e ▸ hg)).2.1.trans
      (w363991 C hg e l (f1.mem_toFinset.1 hl)).2) (Real.log_natCast_nonneg _)
  have hC : ∑ l ∈ f1.toFinset, (w514118 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) ≤
      (1 + ε) * ∑ᶠ l, w353121 C l * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [finsum_eq_sum_of_support_subset (s := f1.toFinset) _ fun l hl => by
      simpa using fun z : v259673 C l = 0 => left_ne_zero_of_mul hl (by simp [w353121, z]), Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
    linarith [(w133511.w845604 F C l (e ▸ hg)).2.1,
      mul_le_mul_of_nonneg_left (w363991 C hg e l (f1.mem_toFinset.1 hl)).1 hε.le]
  have hL : 0 ≤ ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD := w135607.w739387 F
  have eL := mul_nonneg hε.le hL
  have w121947 := mul_nonneg hε.le hD
  have a1 := le_abs_self A₁
  have a2 := le_abs_self A₂
  have a3 := abs_nonneg A₁
  have w560602 := abs_nonneg A₂
  rw [fs, w067502] at h1
  rw [w067502] at hC
  rw [w382967] at h2
  have w747348 := mul_le_mul_of_nonneg_left h1 c0.le
  have w583709 := mul_le_mul_of_nonneg_right w383179 eL
  have w462446 := mul_le_mul_of_nonneg_right w383179 w121947
  have w810668 := (mul_le_mul_of_nonneg_left a1 c0.le).trans (mul_le_mul_of_nonneg_right w383179 a3)
  have w623347 := congrArg (· * Real.log |(discr F : ℝ)|) c1
  have w355749 := mul_le_mul_of_nonneg_left hT c0.le
  have w331617 := congrArg (· * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal)) c1
  refine ⟨by linarith, ?_, v240138.le s (w135607.mono h2 ?_), v240138.le s (w135607.mono h2 ?_)⟩
  · rw [fs, w067502]
    linarith
  · rw [fs]
    linarith
  · rw [fs, w382967, sp]
    linarith

theorem v388482 (f : w002254) (s : w942832) (h : w186957) : w233065 := by
  obtain ⟨c, t, h⟩ := h
  obtain ⟨A, w929975, hA⟩ := w488354 t
  refine ⟨A, w929975, fun g d n F _ _ C e hg hd hC he => ?_⟩
  obtain ⟨f1, f2⟩ := f F C
  obtain ⟨_, rfl, h⟩ := h g d (1 / (n + 1)) hg (by positivity)
  obtain ⟨h1, h2⟩ := h F C f1.toFinset _ hd hC (fun l hl => (f2 l).1 (by simpa using hl)) rfl
  have fs (k : HeightOneSpectrum (𝓞 F) → ℝ) : ∑ᶠ (l) (_ : v259673 C l ≠ 0), k l = ∑ l ∈ f1.toFinset, k l :=
    finsum_mem_eq_finite_toFinset_sum k f1
  rw [fs, div_eq_mul_one_div] at he
  have := hA g d n
  exact ⟨v240138.le s (w135607.mono h1 (by linarith)), by linarith⟩

theorem w194281 {g m : ℕ} (hg : 2 ≤ g) (hm : 3 * (2 * g + 1) < m ^ 2 * (g - 1)) :
    (1 / 4 : ℝ) ≤ (g - 1) * m - (2 * g + 1) * 3 / m := by
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => by simp [h] at hm)
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have := (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt hm)
  push_cast [Nat.cast_sub (by omega : 1 ≤ g)] at this
  rw [le_sub_comm, div_le_iff₀ m0]
  rcases le_total (m : ℝ) 4 with h | h
  · linarith
  · have h1 : 4 * (g - 1 : ℝ) - 1 / 4 ≤ (g - 1) * m - 1 / 4 := by nlinarith
    have h2 := mul_le_mul h1 h (by norm_num) (by linarith)
    linarith

theorem w717044 (f : w002254) {c : ℕ × ℕ × w639696 → ℝ} (t : w733139 c)
    (h : ∀ (g d : ℕ) (ε A : ℝ) (F : Type) [Field F] [NumberField F] (C : w285463 F), 2 ≤ g → 0 < ε →
      c (g, d, v874003 ε) ≤ A → finrank ℚ F ≤ d → C.w236986 = g → v798222 C g ε A) : w979106 := by
  obtain ⟨u, w753228, w012213⟩ : ∃ u : ℕ × ℕ → w639696, w733139 u ∧ ∀ p, u p = v874003 (1 / ((8 * p.1 : ℕ) + 1)) :=
    ⟨_, w360522 (by fun_prop), fun _ => rfl⟩
  obtain ⟨A, w929975, hA⟩ := comp₂ (f := fun p => (8 * p.1 + 1) * (4 * p.1 + 3 + |c (p.1, p.2, u p)|)) (by fun_prop)
  refine ⟨A, w929975, fun g d m F _ _ C hg hd hC hm hν => ?_⟩
  have hA := hA (g, d)
  simp only [w012213] at hA
  obtain ⟨ε, w936624⟩ : ∃ ε : ℝ, ε = 1 / ((8 * g : ℕ) + 1) := ⟨_, rfl⟩
  rw [← w936624] at hA
  have ε0 : 0 < ε := by rw [w936624]; positivity
  have w873955 : ε * (8 * g + 1) = 1 := by rw [w936624]; push_cast; field_simp
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have g1 : (0 : ℝ) < g - 1 := by linarith
  have w512593 := w194281 hg hm
  have mp : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at hm
  obtain ⟨κ, e, -, -, c1⟩ := w135607.v739766 hg
  have hk : ∀ l, v259673 C l ≠ 0 → ∃ k : ℕ, w630664 C (l.valuation F).valuationSubring k ∧
      κ * w514118 C l + ε + ε ≤ k := fun l hl => by
    obtain ⟨ν, h1, h2⟩ := v240138.w910270 mp (hν l hl)
    have w450665 : (1 : ℝ) ≤ ν := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => hl
      (le_antisymm (iInf₂_le 0 (w135607.w162542 (by simpa [h] using h1))) bot_le))
    have a1 := ((w133511.w845604 F C l (hC ▸ hg)).2.2 _ h1).trans (w133511.w152516 (hC ▸ hg) (by positivity)).2
    have a2 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ 2 * g + 1 by positivity)
    have a3 := mul_le_mul_of_nonneg_left w450665 (le_trans (by norm_num) w512593)
    refine ⟨_, h2, le_of_mul_le_mul_left ?_ g1⟩
    simp only [div_eq_mul_inv _ (m : ℝ)] at a2 a3 w512593
    push_cast
    linarith [congrArg (· * w514118 C l) c1]
  choose! k h1 h2 using hk
  obtain ⟨f1, -⟩ := f F C
  have fs (k : HeightOneSpectrum (𝓞 F) → ℝ) : ∑ᶠ (l) (_ : v259673 C l ≠ 0), k l = ∑ l ∈ f1.toFinset, k l :=
    finsum_mem_eq_finite_toFinset_sum k f1
  have a1 := (h g d ε _ F C hg ε0 (le_abs_self _) hd hC).w814668 F C (𝟙 _) f1.toFinset k w135607.self
    fun l hl => h1 l (f1.mem_toFinset.1 hl)
  rw [fs, e, finrank_self, Nat.cast_one, one_mul] at a1
  have a3 : ∑ l ∈ f1.toFinset, (κ * w514118 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + ε * ∑ l ∈ f1.toFinset,
      Real.log (Ideal.absNorm l.asIdeal) ≤ ∑ l ∈ f1.toFinset, k l * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (h2 l (f1.mem_toFinset.1 hl)) (Real.log_natCast_nonneg _)
  have hD := w135607.w739387 F
  have a0 := abs_nonneg (c (g, d, v874003 ε))
  rw [fs]
  refine le_trans (le_of_mul_le_mul_left ?_ ε0) (mul_le_mul_of_nonneg_right hA (by linarith))
  rw [← mul_assoc, ← mul_assoc, w873955, one_mul]
  have w560602 := mul_le_mul_of_nonneg_right (show ε ≤ 1 by nlinarith) hD
  linarith [mul_nonneg a0 hD]

end w439130.w893729.w508219

namespace w439130.w618655
open w893729 w508219

theorem w905454 : w223725 := fun f s h h' => by
  obtain ⟨c, t, b⟩ := w508219.w483221 f s h h'
  obtain ⟨A, w929975, hA⟩ := w488354 t
  exact ⟨⟨A, w929975, fun g d n F _ _ C hg hd e => b g d _ _ F C hg (by positivity) (hA g d n) hd e⟩, v388482 f s h',
    w717044 f t b⟩

end w439130.w618655
