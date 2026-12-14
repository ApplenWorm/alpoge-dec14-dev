module
public import P.M91504
public import P.M23111
public import P.M00967
public import P.M02951
public import P.M37888
public import P.M81243

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w184827
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w227162

def w050890 {ν : Type} [DecidableEq ν] (C : ν → Type) (Γ : Type) (i₀ : ν) :
    Γ × (∀ i, C i) ≃ C i₀ × (Γ × ∀ j : {i // i ≠ i₀}, C j.1) where
  toFun p := (p.2 i₀, p.1, fun j => p.2 j.1)
  invFun r := (r.2.1, fun i => if h : i = i₀ then cast (congrArg C h.symm) r.1 else r.2.2 ⟨i, h⟩)
  left_inv p := by
    obtain ⟨g, f⟩ := p
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases h : i = i₀
    · subst h; simp
    · simp [h]
  right_inv r := by
    obtain ⟨x, g, f⟩ := r
    refine Prod.ext (by simp) (Prod.ext rfl (funext fun j => ?_))
    simp [j.2]

theorem w289568 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (x y : X) :
    w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  have h1 := w903466.w909958 x y
  have h2 := w903466.w248048 x y
  have h3 := w903466.w603083 x
  have h4 := w903466.w603083 y
  have h5 := w903466.w603083 (x ⊞₂ y)
  have w911673 : w225675 (x ⊞₂ y) ^ 2 ≤ (w225675 x + w225675 y) ^ 2 := by nlinarith [le_abs_self (w530770 x y)]
  exact (pow_le_pow_iff_left₀ h5 (by positivity) two_ne_zero).1 w911673

theorem w438323 {h : Ext L} {ρ ρ' o o' : ℝ} {z : h.W.M.F} (hz : w682062 h ρ o z) (hρ : ρ ≤ ρ') (ho : o ≤ o') :
    w682062 h ρ' o' z := by
  obtain ⟨z', hz', hd⟩ := hz
  exact ⟨z', hz'.mono hρ, hd.trans ho⟩

end w227162

open w227162

theorem w046455 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (b : ν → w354910 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (w220291 : ∀ i, w131897 → w778835 E.w.D (q i)) {Γ : Type} [Fintype Γ] (T' : w131897 → Γ) (v : E.S.R.F),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.w323743 m (b i) (q i)) →
      w369767 (fun ω => (T' ω, fun i => w220291 i ω)) → v050344 T' v →
      w530770 (E.S.v040221 (E.w158919 b q w220291)) v ≤ w225675 v * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cS, hS⟩ := w339574 (L := L) (κ + 3) (k + κ)
  obtain ⟨w229224, hR⟩ := w170708 (L := L)
  obtain ⟨w908345, hT⟩ := w033484 (L := L) κ
  obtain ⟨cN, hN⟩ := w902757.w283708 (L := L)
  refine ⟨cS + w229224 + w908345 + cN + κ + 2, ?_⟩
  intro E hE ν _ _ m b q _ w220291 Γ _ T' v hν hb hU w573381
  have ok : ∀ c' : ℕ, c' ≤ cS + w229224 + w908345 + cN + κ + 2 → E.v364617 c' := fun c' h => w541013.v364617.mono h hE
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos w081952
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w404670 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos w857782
  have hZT : E.Z ^ κ ≤ E.sc.T :=
    le_trans (pow_le_pow_right₀ w081952 (by omega : κ ≤ cS + w229224 + w908345 + cN + κ + 2)) hE.2.1
  have w270027 : E.S.v040221 (0 : E.w.W.M.F) = 0 := by
    have h : E.S.v040221 ((0 : ℝ≥0) • (0 : E.w.W.M.F)) = (0 : ℝ≥0) • E.S.v040221 0 :=
      w920300.w379801.w704844.w048352 E.S _ _
    rw [w903466.v720974, w903466.v720974] at h
    exact h
  have key : ∀ n : ℕ, ∀ (μ : Type) [Fintype μ] [DecidableEq μ], Fintype.card μ = n →
      ∀ (b : μ → w354910 L) (q : μ → ℕ) [∀ i, NeZero (q i)] (w220291 : ∀ i, w131897 → w778835 E.w.D (q i)),
      (Fintype.card μ : ℝ) ≤ E.Z ^ κ → (∀ i, E.w323743 m (b i) (q i)) →
      w369767 (fun ω => (T' ω, fun i => w220291 i ω)) →
      w225675 (E.w158919 b q w220291) ≤ Fintype.card μ * E.Z ^ 2 ∧
      (0 < Fintype.card μ → w682062 E.w.toExt (Fintype.card μ * Real.sqrt E.sc.T)
        (Fintype.card μ * (E.sc.T ^ 3)⁻¹) (E.w158919 b q w220291)) ∧
      w530770 (E.S.v040221 (E.w158919 b q w220291)) v ≤ Fintype.card μ * (w225675 v * (E.Z ^ (k + κ))⁻¹) := by
    intro n
    induction n with
    | zero =>
      intro μ _ _ hμ b q _ w220291 _ _ _
      have w076856 : E.w158919 b q w220291 = 0 := by
        have h := Finset.univ_eq_empty_iff.2 (Fintype.card_eq_zero_iff.1 hμ)
        simp [w541013.w158919, w381257, h]
      refine ⟨?_, fun h => by omega, ?_⟩
      · rw [w076856, hμ]; simp
      · rw [w076856, w270027, hμ]; simp
    | succ n ih =>
      intro μ _ _ hμ b q _ w220291 hcard hb hU
      obtain ⟨i₀⟩ : Nonempty μ := Fintype.card_pos_iff.1 (by omega)
      have w439582 : Fintype.card {i : μ // i ≠ i₀} = n := by
        have h := Fintype.card_congr (Equiv.optionSubtypeNe i₀)
        rw [Fintype.card_option] at h
        omega
      have w559366 : (Fintype.card {i : μ // i ≠ i₀} : ℝ) ≤ E.Z ^ κ := by
        refine le_trans ?_ hcard
        rw [w439582, hμ]
        push_cast
        linarith
      have w123776 : ∀ i, w733139 E.w E.sc E.w229224 E.B m (b i) := fun i =>
        ⟨(hb i).1, (hb i).2.1, E.g, E.w654594, E.w989337, (hb i).2.2.2.1⟩
      have w264725 : w369767 (fun ω i => w220291 i ω) := w063112.w949131 (E := T') hU
      have w969483 : ∀ i, w369767 (w220291 i) := fun i => (w834876.1 w264725).1 i
      have hy : ∀ i, w521195 (E.ℛ.w293067 (b i) (q i) (w220291 i)) := fun i =>
        E.ℛ.w252960 (w220291 i) (w123776 i) (hb i).2.2.2.2 (w969483 i)
      have hf : ∀ i, v050344 (w220291 i) (E.ℛ.w293067 (b i) (q i) (w220291 i)) := fun i =>
        E.ℛ.fix (w220291 i) (w123776 i) (hb i).2.2.2.2 (w969483 i)
      let e : Option {i : μ // i ≠ i₀} ≃ μ := Equiv.optionSubtypeNe i₀
      have hA : w369767 (fun o (j : Option {i : μ // i ≠ i₀}) => w220291 (e j) o) :=
        w063112.w523873 w264725 (Equiv.piCongrLeft' (fun i => w778835 E.w.D (q i)) e.symm)
      have hC : w369767 (fun ω => (w220291 i₀ ω, (T' ω, fun j : {i : μ // i ≠ i₀} => w220291 j.1 ω))) :=
        w063112.w523873 hU (w050890 (fun i => w778835 E.w.D (q i)) Γ i₀)
      have hB : w369767 (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => w220291 j.1 ω)) :=
        w063112.w949131 hC
      obtain ⟨z, w080598⟩ : ∃ z, z = E.w158919 (fun j : {i : μ // i ≠ i₀} => b j.1) (fun j => q j.1)
          (fun j => w220291 j.1) := ⟨_, rfl⟩
      have hsplit : E.w158919 b q w220291 = E.ℛ.w293067 (b i₀) (q i₀) (w220291 i₀) ⊞₂ z := by
        rw [w080598]
        unfold w541013.w158919
        rw [← v476373.w222469 w264725 (fun i => E.ℛ.w293067 (b i) (q i) (w220291 i)) hy hf e]
        rw [v476373.w352778 (X := fun j o => w220291 (e j) o) hA ((fun i => E.ℛ.w293067 (b i) (q i) (w220291 i)) ∘ e)
          (fun j => hy (e j)) (fun j => hf (e j))]
        all_goals rfl
      obtain ⟨w790648, w861785, w274438⟩ := ih {i : μ // i ≠ i₀} w439582 (fun j => b j.1) (fun j => q j.1)
        (fun j => w220291 j.1) w559366 (fun j => hb j.1) hB
      rw [← w080598] at w790648 w861785 w274438
      have w333658 : Fintype.card {i : μ // i ≠ i₀} = 0 → z = 0 := fun h0 => by
        have h := Finset.univ_eq_empty_iff.2 (Fintype.card_eq_zero_iff.1 h0)
        rw [w080598]
        simp [w541013.w158919, w381257, h]
      have hR₀ := hR E (ok _ (by omega)) m (q i₀) (b i₀) (w220291 i₀) (hb i₀) (w969483 i₀)
      have w543532 := hT E (ok _ (by omega)) (ν := {i : μ // i ≠ i₀}) (μ := Empty) m (fun j => b j.1)
        (fun j => q j.1) (fun j => w220291 j.1) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun j => j.elim)
        w559366 (by rw [Fintype.card_eq_zero]; simpa using pow_nonneg w019127.le κ) (fun j => hb j.1)
        (fun j => w969483 j.1) (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
      have w270907 : E.v970510 z := by
        rw [w080598]
        simpa [w381257, w541013.w158919, one_smul] using w543532
      have w830813 : w225675 z ≤ E.Z ^ (κ + 3) := by
        calc w225675 z ≤ _ := w790648
          _ ≤ E.Z ^ κ * E.Z ^ 2 := mul_le_mul_of_nonneg_right w559366 (by positivity)
          _ ≤ E.Z ^ (κ + 3) := by rw [← pow_add]; exact pow_le_pow_right₀ w081952 (by omega)
      have w170478 : w682062 E.w.toExt (E.Z ^ (κ + 3) * Real.sqrt E.sc.T) (E.sc.T ^ 2)⁻¹ z := by
        rcases Nat.eq_zero_or_pos (Fintype.card {i : μ // i ≠ i₀}) with h0 | hpos
        · have h1 := v476373.w429746 (κ := 0) zero_le_one hR₀
          rw [w903466.v720974, ← w333658 h0] at h1
          exact w438323 h1 (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ w081952))
            (inv_anti₀ (pow_pos w404670 2) (pow_le_pow_right₀ w857782 (by norm_num)))
        · refine w438323 (w861785 hpos) ?_ ?_
          · exact mul_le_mul_of_nonneg_right (le_trans w559366 (pow_le_pow_right₀ w081952 (by omega)))
              (Real.sqrt_nonneg _)
          · have hc : (Fintype.card {i : μ // i ≠ i₀} : ℝ) ≤ E.sc.T := le_trans w559366 hZT
            have h3 : E.sc.T * (E.sc.T ^ 3)⁻¹ = (E.sc.T ^ 2)⁻¹ := by
              field_simp
            rw [← h3]
            exact mul_le_mul_of_nonneg_right hc (inv_nonneg.2 (pow_nonneg w404670.le 3))
      have w188996 : w369767 (fun ω (j : {i : μ // i ≠ i₀}) => w220291 j.1 ω) := w063112.w949131 hB
      have hfz : v050344 (fun ω (j : {i : μ // i ≠ i₀}) => w220291 j.1 ω) z := by
        rw [w080598]
        exact v476373.w185167 w188996 (fun j => E.ℛ.w293067 (b j.1) (q j.1) (w220291 j.1)) (fun j => hy j.1)
          (fun j => hf j.1)
      have w164261 : v050344 (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => w220291 j.1 ω)) z :=
        hfz.mono (fun ω ω' h => congrArg Prod.snd h)
      have w599514 : v050344 (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => w220291 j.1 ω)) v :=
        w573381.mono (fun ω ω' h => congrArg Prod.fst h)
      have w424931 := hS E (ok _ (by omega)) m (q i₀) (b i₀) (w220291 i₀)
        (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => w220291 j.1 ω)) z v (hb i₀) hC w164261 w599514 w270907.1.1 w830813 w170478
      have w213056 : (Fintype.card μ : ℝ) = Fintype.card {i : μ // i ≠ i₀} + 1 := by
        rw [hμ, w439582]; push_cast; ring
      rw [hsplit, w213056]
      refine ⟨?_, fun _ => ?_, ?_⟩
      · calc w225675 (E.ℛ.w293067 (b i₀) (q i₀) (w220291 i₀) ⊞₂ z)
            ≤ w225675 (E.ℛ.w293067 (b i₀) (q i₀) (w220291 i₀)) + w225675 z := w289568 _ _
          _ ≤ E.Z ^ 2 + Fintype.card {i : μ // i ≠ i₀} * E.Z ^ 2 :=
            add_le_add (hN E (ok _ (by omega)) m (q i₀) (b i₀) (w220291 i₀) (hb i₀) (w969483 i₀)) w790648
          _ = (Fintype.card {i : μ // i ≠ i₀} + 1) * E.Z ^ 2 := by ring
      · rcases Nat.eq_zero_or_pos (Fintype.card {i : μ // i ≠ i₀}) with h0 | hpos
        · rw [w333658 h0, w903466.w360789, h0]
          simpa using hR₀
        · exact w438323 (v476373.w996571 hR₀ (w861785 hpos)) (le_of_eq (by ring)) (le_of_eq (by ring))
      · calc _ ≤ w530770 (E.S.v040221 z) v + w225675 v * (E.Z ^ (k + κ))⁻¹ := w424931
          _ ≤ Fintype.card {i : μ // i ≠ i₀} * (w225675 v * (E.Z ^ (k + κ))⁻¹) + w225675 v * (E.Z ^ (k + κ))⁻¹ := by
            linarith [w274438]
          _ = (Fintype.card {i : μ // i ≠ i₀} + 1) * (w225675 v * (E.Z ^ (k + κ))⁻¹) := by ring
  obtain ⟨-, -, hI⟩ := key _ ν rfl b q w220291 hν hb hU
  have w867565 : 0 ≤ w225675 v * (E.Z ^ (k + κ))⁻¹ :=
    mul_nonneg (w903466.w603083 v) (inv_nonneg.2 (pow_nonneg w019127.le _))
  calc _ ≤ Fintype.card ν * (w225675 v * (E.Z ^ (k + κ))⁻¹) := hI
    _ ≤ E.Z ^ κ * (w225675 v * (E.Z ^ (k + κ))⁻¹) := mul_le_mul_of_nonneg_right hν w867565
    _ = w225675 v * (E.Z ^ k)⁻¹ := by
      have h1 := pow_pos w019127 κ
      have h2 := pow_pos w019127 k
      rw [pow_add]
      field_simp

end w920300.w541013.w184827

end
