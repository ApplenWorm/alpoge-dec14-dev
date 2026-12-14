module
public import P.M46938
public import P.M24412
public import P.M44052
public import P.M72997
public import P.M26592
public import P.M90108
public import P.M07784

@[expose] public section

noncomputable section
namespace w387988.w898504.w652534
open Finset NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K)))

theorem w423125 (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P)
    (a a' : K) :
    v711957 P (Function.update n q (n q + 1)) a = v711957 P (Function.update n q (n q + 1)) a' ↔
      v711957 P n a = v711957 P n a' ∧ a - a' ∈ w944816.w775179 q (n q + 1) := by
  have hle : n ≤ Function.update n q (n q + 1) := by
    intro q'
    by_cases h : q' = q
    · subst h
      simp
    · simp [Function.update_of_ne h]
  constructor
  · intro h
    refine ⟨w722867.w382510 P hle h, ?_⟩
    have h' := congrFun h q
    rw [w944816.w861951 q _ a a' hq] at h'
    simpa using h'
  · rintro ⟨h, hx⟩
    funext q'
    by_cases hq' : q' ∈ P
    · rw [w944816.w861951 q' _ a a' hq']
      by_cases w985840 : q' = q
      · subst w985840
        simpa using hx
      · have h' := congrFun h q'
        rw [w944816.w861951 q' _ a a' hq'] at h'
        simpa [Function.update_of_ne w985840] using h'
    · simp [v711957, hq']

theorem w957309 (n : HeightOneSpectrum (𝓞 K) → ℤ) (s : K) {a a' : K} (h : v711957 P n a = v711957 P n a') :
    v711957 P n (s - a) = v711957 P n (s - a') := by
  funext q
  by_cases hq : q ∈ P
  · rw [w944816.w861951 q _ _ _ hq]
    have h' := congrFun h q
    rw [w944816.w861951 q _ a a' hq] at h'
    have := (w944816.w775179 q (n q)).neg_mem h'
    simpa [sub_sub_sub_cancel_left] using this
  · simp [v711957, hq]

abbrev w235732 (n : HeightOneSpectrum (𝓞 K) → ℤ) (q : HeightOneSpectrum (𝓞 K)) (a : K) :
    K ⧸ w944816.w775179 q (n q + 1) :=
  QuotientAddGroup.mk a

theorem w245837 (n : HeightOneSpectrum (𝓞 K) → ℤ) (q : HeightOneSpectrum (𝓞 K)) (a a' : K) :
    w235732 n q a = w235732 n q a' ↔ a - a' ∈ w944816.w775179 q (n q + 1) := by
  rw [w235732, w235732, QuotientAddGroup.eq]
  constructor
  · intro h
    have := (w944816.w775179 q (n q + 1)).neg_mem h
    simpa [neg_add_eq_sub] using this
  · intro h
    have := (w944816.w775179 q (n q + 1)).neg_mem h
    simpa [neg_add_eq_sub] using this

theorem w993494 {Ω β : Type} (hL : w003576) {μ : w403676 Ω} (hμ : μ.w249543)
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (a : Ω → K) (Y₀ : Ω → β) :
    μ.w974530 a (fun ω => (Y₀ ω, v711957 P n (a ω))) -
        μ.w974530 a (fun ω => (Y₀ ω, v711957 P (Function.update n q (n q + 1)) (a ω))) =
      μ.w974530 (fun ω => w235732 n q (a ω)) (fun ω => (Y₀ ω, v711957 P n (a ω))) := by
  set x : Ω → K ⧸ w944816.w775179 q (n q + 1) := fun ω => w235732 n q (a ω) with hx
  set Y : Ω → β × (HeightOneSpectrum (𝓞 K) → Set K) := fun ω => (Y₀ ω, v711957 P n (a ω)) with hY
  set Y' : Ω → β × (HeightOneSpectrum (𝓞 K) → Set K) :=
    fun ω => (Y₀ ω, v711957 P (Function.update n q (n q + 1)) (a ω)) with hY'
  have h1 : μ.w974530 a Y = μ.w974530 (fun ω => (a ω, x ω)) Y := by
    refine w985996.w451522 hL hμ a (fun ω => (a ω, x ω)) Y ?_ ?_
    · intro ω _ ω' _ h
      have ha : a ω = a ω' := (Prod.ext_iff.1 h).2
      simp only [hx, ha]
    · intro ω _ ω' _ h
      exact (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1
  have h2 := (hL μ a Y x hμ).2.2.2.2.2
  have h3 : μ.w974530 a (fun ω => (Y ω, x ω)) = μ.w974530 a Y' := by
    refine w985996.w651252 hL hμ a _ Y' ?_ ?_
    · intro ω _ ω' _ h
      simp only [Prod.mk.injEq, hY, hx] at h
      simp only [hY', Prod.mk.injEq]
      exact ⟨h.1.1, (w423125 P n hq _ _).2 ⟨h.1.2, (w245837 n q _ _).1 h.2⟩⟩
    · intro ω _ ω' _ h
      simp only [hY', Prod.mk.injEq] at h
      have hr := (w423125 P n hq _ _).1 h.2
      simp only [hY, hx, Prod.mk.injEq]
      exact ⟨⟨h.1, hr.1⟩, (w245837 n q _ _).2 hr.2⟩
  linarith

theorem w656302 {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (w403676.v656763 s).w249543 := by
  refine ⟨fun _ => by simp [w403676.v656763], ?_⟩
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [w403676.v656763, this]

theorem w246003 {Ω₁ Ω₂ : Type} (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (h₂ : μ₂.w249543) (E : Ω₁ → Prop) :
    (μ₁.v227210 μ₂).w987722 (fun ω => E ω.1) = μ₁.w987722 E := by
  rw [w848626.w530038]
  dsimp only
  rw [← sum_mul, h₂.2, one_mul]

theorem w051316 {Ω₁ Ω₂ : Type} (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (h₁ : μ₁.w249543) (E : Ω₂ → Prop) :
    (μ₁.v227210 μ₂).w987722 (fun ω => E ω.2) = μ₂.w987722 E := by
  rw [w848626.w530038]
  unfold w403676.w987722
  rw [sum_filter]
  refine sum_congr rfl fun ω₂ _ => ?_
  by_cases h : E ω₂
  · simp only [h, filter_true_of_mem fun _ _ => trivial, ite_true]
    rw [h₁.2, mul_one]
  · simp [h]

theorem w676432 {Ω α β : Type} (hL : w003576) {μ : w403676 Ω} (hμ : μ.w249543) (X : Ω → α) (Y : Ω → β) :
    μ.w974530 X Y = μ.w974530 X (fun ω => ((), Y ω)) :=
  w985996.w651252 hL hμ X Y _ (fun _ _ _ _ h => by rw [h])
    (fun _ _ _ _ h => (Prod.ext_iff.1 h).2)

theorem w668191 (hL : w003576) {ε κ κ' : ℝ} (hA : w652399 ε κ) (A B C : Finset K) (σ : v750023 K)
    (R₀ : ℕ) (hσ : σ.w587621 P A B C ε κ' R₀) (hB : B.Nonempty) (hC : C.Nonempty) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) :
    κ < (((w403676.v656763 σ.A').v227210 (w403676.v656763 B)).v003468 fun ω => (ω.1 + ω.2, v711957 P σ.n ω.1)).w987722
      fun p => p.1.1 - p.2.1 ∉ w944816.w775179 q (σ.n q + 1) := by
  set n := σ.n
  set n' := Function.update n q (n q + 1)
  set μ₁ := w403676.v656763 σ.A'
  set μ₂ := w403676.v656763 B
  set L := w403676.v656763 (σ.A' ×ˢ B ×ˢ C)
  have h₁ : μ₁.w249543 := w656302 hσ.1.2.1
  have h₂ : μ₂.w249543 := w656302 hB
  have w895930 : (μ₁.v227210 μ₂).w249543 := by
    refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
    have := w246003 μ₁ μ₂ h₂ (fun _ => True)
    simp only [w403676.w987722, filter_true_of_mem (fun _ _ => trivial)] at this
    rw [this, h₁.2]
  have w074652 : L.w249543 := w656302 (hσ.1.2.1.product (hB.product hC))
  set W : K × K → K × (HeightOneSpectrum (𝓞 K) → Set K) := fun ω => (ω.1 + ω.2, v711957 P n ω.1) with hW
  set x : K → K ⧸ w944816.w775179 q (n q + 1) := w235732 n q with hx
  have hlt := w725692.w122433 P A B C σ ε κ' R₀ hσ hq
  have w351366 : σ.w630835 P B C - (⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ : v750023 K).w630835 P B C =
      (μ₁.v227210 μ₂).w974530 (fun ω => x ω.1) W := by
    have e₁ : L.w974530 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, v711957 P n ω.1)) =
        (μ₁.v227210 μ₂).w974530 (fun ω => ω.1) (fun ω => (ω.1 + ω.2, v711957 P n ω.1)) :=
      w099631.w282982 _ _ _ _ _ _ fun E =>
        w099631.w127741 σ.A' B C hC fun w085426 => E (w085426.1, (w085426.1 + w085426.2, v711957 P n w085426.1))
    have e₂ : L.w974530 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, v711957 P n' ω.1)) =
        (μ₁.v227210 μ₂).w974530 (fun ω => ω.1) (fun ω => (ω.1 + ω.2, v711957 P n' ω.1)) :=
      w099631.w282982 _ _ _ _ _ _ fun E =>
        w099631.w127741 σ.A' B C hC fun w085426 => E (w085426.1, (w085426.1 + w085426.2, v711957 P n' w085426.1))
    have e₃ := w993494 P hL w895930 n hq (fun ω => ω.1) (fun ω => ω.1 + ω.2)
    simp only [v750023.w630835, v750023.v008408]
    linarith
  have w849384 : σ.w250974 P B C - (⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ : v750023 K).w250974 P B C =
      μ₁.w974530 x (v711957 P n) + μ₂.w974530 x (v711957 P n) := by
    have ta : ∀ m : HeightOneSpectrum (𝓞 K) → ℤ,
        L.w974530 (fun ω => ω.1) (fun ω => v711957 P m ω.1) = μ₁.w974530 (fun a => a) (v711957 P m) :=
      fun m => w099631.w282982 _ _ _ _ _ _ fun E => by
        rw [w099631.w127741 σ.A' B C hC fun w085426 => E (w085426.1, v711957 P m w085426.1)]
        exact w246003 μ₁ μ₂ h₂ fun a => E (a, v711957 P m a)
    have tb : ∀ m : HeightOneSpectrum (𝓞 K) → ℤ,
        L.w974530 (fun ω => ω.2.1) (fun ω => v711957 P m ω.2.1) = μ₂.w974530 (fun b => b) (v711957 P m) :=
      fun m => w099631.w282982 _ _ _ _ _ _ fun E => by
        rw [w099631.w127741 σ.A' B C hC fun w085426 => E (w085426.2, v711957 P m w085426.2)]
        exact w051316 μ₁ μ₂ h₁ fun b => E (b, v711957 P m b)
    have w986238 := w993494 P hL h₁ n hq (fun a => a) (fun _ => ())
    have w779527 := w993494 P hL h₂ n hq (fun b => b) (fun _ => ())
    rw [← w676432 hL h₁, ← w676432 hL h₁, ← w676432 hL h₁] at w986238
    rw [← w676432 hL h₂, ← w676432 hL h₂, ← w676432 hL h₂] at w779527
    simp only [v750023.w250974, v750023.v008408]
    rw [ta n, ta n', tb n, tb n']
    linarith
  have w557112 : (μ₁.v227210 μ₂).w321621 W (fun ω => (v711957 P n ω.1, v711957 P n ω.2, x ω.1 + x ω.2)) := by
    intro ω _ ω' _ h
    simp only [hW, Prod.mk.injEq] at h
    have hb : ω.2 = ω.1 + ω.2 - ω.1 := by ring
    have hb' : ω'.2 = ω'.1 + ω'.2 - ω'.1 := by ring
    have hr : v711957 P n ω.2 = v711957 P n ω'.2 := by
      rw [hb, hb', h.1]
      exact w957309 P n _ h.2
    have hs : x ω.1 + x ω.2 = x ω'.1 + x ω'.2 := by
      simp only [hx, w235732, ← QuotientAddGroup.mk_add, h.1]
    simp only [Prod.mk.injEq]
    exact ⟨h.2, hr, hs⟩
  have w000881 : (fun p : (K × K) × (K × K) => x p.1.1 ≠ x p.2.1) =
      fun p => p.1.1 - p.2.1 ∉ w944816.w775179 q (σ.n q + 1) :=
    funext fun p => propext (by rw [ne_eq, hx, w245837])
  by_contra hle
  push Not at hle
  rw [← w000881] at hle
  have w569935 := hA μ₁ μ₂ x (v711957 P n) x (v711957 P n) W h₁ h₂ w557112 hle
  rw [← w351366, ← w849384] at w569935
  linarith

end w387988.w898504.w652534
