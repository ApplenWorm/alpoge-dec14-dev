module
public import P.M95510
public import P.M00286
public import P.M08896
public import P.M49943
public import P.M93241

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem w158882 {A B : w131897 → Prop} (h : ∀ o, A o → B o) : v780494 A ≤ v780494 B :=
  measureReal_mono fun o ho => h o ho

private theorem w450725 (w : w178017 L) (P : Nat.Primes) (m : ℕ) (x : 𝓞 L) :
    w357961.w080701.v040221 (P : ℕ) m (w.w293067 P (m + 1) x) = w.w293067 P m x := by
  unfold w178017.w293067
  split_ifs with hP
  · exact w.w088361 P hP m x
  · simp [w357961.w080701.v040221]

private theorem w685921 (w : w178017 L) (P : Nat.Primes) {j n : ℕ} (hjn : j ≤ n) (x : 𝓞 L) :
    w357961.w080701.v040221 (P : ℕ) j (w.w293067 P n x) = w.w293067 P j x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjn
  clear hjn
  induction k with
  | zero =>
    show w357961.w080701.v040221 (P : ℕ) j (w.w293067 P j x) = _
    rw [w659106 (P := P) (Nat.le_refl j)]
    exact RingHom.congr_fun (RingHom.ext_zmod (ZMod.castHom _ (ZMod ((P : ℕ) ^ j))) (RingHom.id _)) _
  | succ k ih =>
    have e1 : w357961.w080701.v040221 (P : ℕ) j (w.w293067 P (j + k + 1) x) =
        w357961.w080701.v040221 (P : ℕ) j (w357961.w080701.v040221 (P : ℕ) (j + k) (w.w293067 P (j + k + 1) x)) := by
      rw [w659106 (P := P) (by omega : j ≤ j + k + 1), w659106 (P := P) (by omega : j ≤ j + k),
        w659106 (P := P) (by omega : j + k ≤ j + k + 1)]
      exact RingHom.congr_fun (RingHom.ext_zmod (ZMod.castHom _ (ZMod ((P : ℕ) ^ j)))
        ((ZMod.castHom (pow_dvd_pow (P : ℕ) (by omega : j ≤ j + k)) (ZMod ((P : ℕ) ^ j))).comp
          (ZMod.castHom (pow_dvd_pow (P : ℕ) (by omega : j + k ≤ j + k + 1)) (ZMod ((P : ℕ) ^ (j + k)))))) _
    show w357961.w080701.v040221 (P : ℕ) j (w.w293067 P (j + k + 1) x) = _
    rw [e1, w450725, ih]

private theorem w511602 {w : w178017 L} {P : Nat.Primes} {n : ℕ} {τ τ' : ℝ} {E E' : w131897 → ZMod ((P : ℕ) ^ n)}
    {V : w131897 → 𝓞 L} (h : v780494 (fun o => E o ≠ w.w293067 P n (V o)) ≤ τ) (h' : v780494 (fun o => E' o ≠ w.w293067 P n (V o)) ≤ τ') :
    v780494 (fun o => E o ≠ E' o) ≤ τ + τ' := by
  have hsub : {o | E o ≠ E' o} ⊆ {o | E o ≠ w.w293067 P n (V o)} ∪ {o | E' o ≠ w.w293067 P n (V o)} := by
    intro o ho
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact ho (hc.1.trans hc.2.symm)
  calc v780494 (fun o => E o ≠ E' o) = w682678.real {o | E o ≠ E' o} := rfl
    _ ≤ w682678.real ({o | E o ≠ w.w293067 P n (V o)} ∪ {o | E' o ≠ w.w293067 P n (V o)}) := measureReal_mono hsub
    _ ≤ w682678.real {o | E o ≠ w.w293067 P n (V o)} + w682678.real {o | E' o ≠ w.w293067 P n (V o)} := measureReal_union_le _ _
    _ ≤ τ + τ' := add_le_add h h'

theorem w178017.w098394.v040221 {w : w178017 L} {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) {t : ℝ}
    {E : σ → w131897 → ZMod ((P : ℕ) ^ n)} {V : σ → w131897 → 𝓞 L} (h : w.w098394 P n t E V) :
    w.w098394 P j t (fun α o => w357961.w080701.v040221 (P : ℕ) j (E α o)) V := by
  refine ⟨w185481 hjn h.1, fun α => le_trans ?_ (h.2 α)⟩
  refine w158882 fun o hA hB => hA ?_
  show w357961.w080701.v040221 (P : ℕ) j (E α o) = w.w293067 P j (V α o)
  rw [hB]; exact w685921 w P hjn _

theorem w178017.w463243.v729508 {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : w263960 ω S n a) {V : σ → w131897 → 𝓞 L} {B e : ℝ}
    (h : w.w463243 ω S n a V B e) {σ' : Type} [Fintype σ'] [DecidableEq σ'] (V' : σ' → w131897 → 𝓞 L) :
    w.w463243 ω S n (fun P => Sum.elim (a P) 0) (Sum.elim V V') B e := by
  unfold w178017.w463243 w178017.w006080 at h ⊢
  obtain ⟨y, f, hy, w029106, w596599, hf⟩ := h
  refine ⟨y, f, hy, w029106, w596599, fun P hP E hE => ?_⟩
  have h7 : 7 ≤ (P : ℕ) := ω.w899016 P hP
  have hsa : ∀ x, w849085 n (Sum.elim (a P) (0 : σ' → ℕ → ℝ → ℝ≥0) x) := by
    rintro (α | β)
    · exact (hst.1 P hP).1 α
    · exact w797619 n
  have h0 : w.v886128.v896483 P n (fun β => Sum.elim (a P) (0 : σ' → ℕ → ℝ → ℝ≥0) (Sum.inr β))
      (fun β => E (Sum.inr β)) = 0 :=
    w.v886128.w469567 P h7 (w051669 Sum.inr_injective hE.1)
  rw [w.v886128.w333059 P h7 hsa hE.1, h0, w360789]
  exact hf P hP (fun α => E (Sum.inl α)) ⟨w051669 Sum.inl_injective hE.1, fun α => hE.2 (Sum.inl α)⟩

theorem w178017.w463243.w441007 {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : w263960 ω S n a) (hb : w263960 ω S n b) {r : ℝ} (hr : 0 ≤ r)
    (hab : ∀ P ∈ ω.S, ∑ α, Cone.w521941 (P : ℕ) n (a P α) (b P α) ≤ r ^ 2) {V : σ → w131897 → 𝓞 L} {B e : ℝ}
    (h : w.w463243 ω S n a V B e) : w.w463243 ω S n b V B (e + r) := by
  unfold w178017.w463243 w178017.w006080 at h ⊢
  obtain ⟨y, f, hy, w029106, w596599, hf⟩ := h
  refine ⟨y, fun P => f P + r, hy, fun P => add_nonneg (w029106 P) hr, ?_, fun P hP E hE => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.w654244, one_mul]
    linarith
  · have h7 : 7 ≤ (P : ℕ) := ω.w899016 P hP
    have hd := w.v886128.w908778 P h7 (ha.1 P hP).1 (hb.1 P hP).1 hE.1
    have hdr : dist (w.v886128.v896483 P n (a P) E) (w.v886128.v896483 P n (b P) E) ≤ r := by
      have h2 := hab P hP
      rw [← hd] at h2
      nlinarith [dist_nonneg (x := w.v886128.v896483 P n (a P) E) (y := w.v886128.v896483 P n (b P) E)]
    calc dist (w.v040221 P y) (w.v886128.v896483 P n (b P) E)
        ≤ dist (w.v040221 P y) (w.v886128.v896483 P n (a P) E) +
          dist (w.v886128.v896483 P n (a P) E) (w.v886128.v896483 P n (b P) E) := dist_triangle _ _ _
      _ ≤ f P + r := add_le_add (hf P hP E hE) hdr

theorem w178017.w463243.v310850 {w : w178017 L} {ω : v052466} {S : ℝ} {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : w263960 ω S j a) {V : σ → w131897 → 𝓞 L} {B e : ℝ}
    (h : w.w463243 ω S j a V B e) : w.w463243 ω S n a V B e := by
  unfold w178017.w463243 w178017.w006080 at h ⊢
  obtain ⟨y, f, hy, w029106, w596599, hf⟩ := h
  refine ⟨y, f, hy, w029106, w596599, fun P hP E hE => ?_⟩
  rw [w.v886128.w813023 P hjn (hst.1 P hP).1 hE.1]
  exact hf P hP _ (hE.v040221 hjn)

theorem w178017.w463243.v388482 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → w131897 → 𝓞 L} (ht : w.w733139 ω S n a V) (hst : w263960 ω S j a)
    {B e : ℝ} (h : w.w463243 ω S n a V B e) : w.w463243 ω S j a V B (e + 1 / S) := by
  unfold w178017.w463243 w178017.w006080 at h ⊢
  obtain ⟨y, f, hy, w029106, w596599, hf⟩ := h
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have w691372 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have w943294 : 0 ≤ S⁻¹ := inv_nonneg.mpr hS0.le
  have w965514 : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hS
  refine ⟨y, fun P => f P + 1 / S, hy, fun P => add_nonneg (w029106 P) (by positivity), ?_, fun P hP E hE => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.w654244, one_mul]
    linarith
  · obtain ⟨-, hcard, htP⟩ := ht
    obtain ⟨-, -, w683593, H, hH⟩ := htP P hP
    have w837062 := hH.v040221 (j := j) hjn
    have w835137 := hst.1 P hP
    have h1 : dist (w.v040221 P y) (w.v886128.v896483 P j (a P) (fun α o => w357961.w080701.v040221 (P : ℕ) j (H α o))) ≤ f P := by
      rw [← w.v886128.w813023 P hjn w835137.1 hH.1]
      exact hf P hP H hH
    have w551961 : 0 ≤ v918804 S := by unfold v918804; positivity
    have hτ1 : v918804 S ≤ S⁻¹ := by unfold v918804; exact pow_le_of_le_one w943294 w691372 (by norm_num)
    have w011886 : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have w044308 : (j : ℝ) * Real.log P ≤ S :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) w011886) w683593
    have w713276 : ∀ α, v780494 (fun o => w357961.w080701.v040221 (P : ℕ) j (H α o) ≠ E α o) ≤ v918804 S + v918804 S := fun α =>
      w511602 (w837062.2 α) (hE.2 α)
    have h2 := w.v886128.w016761 P w835137.1 w835137.2 w837062.1 hE.1 (by linarith) (by linarith) w713276
    have w336326 : 0 ≤ w001460 (v918804 S + v918804 S) (j * Real.log P) := Real.sqrt_nonneg _
    have h3 := w265178 hS (by linarith) (by linarith : v918804 S + v918804 S ≤ 5 * v918804 S)
      (mul_nonneg (Nat.cast_nonneg _) w011886) w044308
    have h4 : 4 * S * (Fintype.card σ : ℝ) * w001460 (v918804 S + v918804 S) (j * Real.log P) ≤
        4 * S * S * w001460 (v918804 S + v918804 S) (j * Real.log P) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by positivity)) w336326
    have h5 : S⁻¹ ^ 4 ≤ 1 / S := by
      rw [one_div]; exact pow_le_of_le_one w943294 w691372 (by norm_num)
    calc dist (w.v040221 P y) (w.v886128.v896483 P j (a P) E)
        ≤ dist (w.v040221 P y) (w.v886128.v896483 P j (a P) (fun α o => w357961.w080701.v040221 (P : ℕ) j (H α o))) +
          dist (w.v886128.v896483 P j (a P) (fun α o => w357961.w080701.v040221 (P : ℕ) j (H α o))) (w.v886128.v896483 P j (a P) E) :=
          dist_triangle _ _ _
      _ ≤ f P + 1 / S := by linarith

end w883580.Field.v690086
