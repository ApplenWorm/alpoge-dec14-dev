import P.M28137
import P.M80493

open scoped BigOperators
open Classical
noncomputable section
namespace w439130.Flat.v033979
open MvPolynomial NumberField v896959 w439130.w906888 Module IsDedekindDomain

namespace w274618
variable {F : Type} [Field F] [NumberField F]

section Choice
variable {r : ℕ} (hcc : w915604) (hr : 2 ≤ r)

def v500975 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : v943885 r :=
  (hcc r (w481695 a b v) (w563511 v) (top a b v) hr).choose

def w491099 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  (hcc r (w481695 a b v) (w563511 v) (top a b v) hr).choose_spec.choose

theorem w589191 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) :
    (v500975 hcc hr a b v).v761929 = top a b v ∧ w077896 (v500975 hcc hr a b v) (w481695 a b v) (w563511 v) (w491099 hcc hr a b v) ∧
      r * w630835 (v500975 hcc hr a b v) (w481695 a b v) (w563511 v) (w491099 hcc hr a b v) ≤
        r * min (w481695 a b v) 1 + (r + 2) * w563511 v + w481695 a b v :=
  (hcc r (w481695 a b v) (w563511 v) (top a b v) hr).choose_spec.choose_spec

def w020375 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  w630835 (v500975 hcc hr a b v) (w481695 a b v) (w563511 v) (w491099 hcc hr a b v)

def w767388 (θ : ℝ) (a b : 𝓞 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (f : v943885 r) (t : Fin 5 → 𝓞 F) : Prop :=
  w813601 f θ a b t ∧
  (∀ v ∈ S, v500975 hcc hr a b v = f →
    f.w827823 (w893233 f a b t v) (w893233 f a b t v 0 + w893233 f a b t v 1 - w020375 hcc hr a b v) ∧
    ∑ s, w893233 f a b t v s ≤ 6 * v121985 v (a * b * (a + b)) + 3 * w020375 hcc hr a b v) ∧
  ∀ v : InfinitePlace F, f = .inr (low a b v) →
    f.w827823 (w570704 f θ a b t v)
      (w570704 f θ a b t v 0 + w570704 f θ a b t v 1 - (w570704 f θ a b t v 0 / r + 6 * r)) ∧
    ∑ s, w570704 f θ a b t v s ≤ 3 * w570704 f θ a b t v 0 + 20 * r

theorem w284972 (hfin : w365438) (hinf : w217262) {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : v696127 x θ a b)
    (hθ : 4 * r ≤ θ) (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : ∀ v, v ∈ S ↔ a * b * (a + b) ∈ v.asIdeal)
    (f : v943885 r) : ∃ t, w767388 hcc hr θ a b S f t := by
  rcases f with w085608 | j
  · obtain ⟨t, hF, ht⟩ := hfin F x θ a b r (.inl w085608) (S.filter fun v => v500975 hcc hr a b v = .inl w085608) (w481695 a b)
      (w491099 hcc hr a b) hb (by simp) (by
        intro v w573381
        obtain ⟨w573381, hc⟩ := Finset.mem_filter.1 w573381
        obtain ⟨hfr, w318535, -⟩ := w589191 hcc hr a b v
        rw [hc] at hfr w318535
        refine ⟨(hS v).1 w573381, ?_, w318535⟩
        rw [hfr]
        exact w197157 a b v)
    refine ⟨t, hF, fun v w573381 hc => ?_, fun v h => absurd h (by simp)⟩
    unfold w020375
    rw [hc]
    exact ht v (Finset.mem_filter.2 ⟨w573381, hc⟩)
  · obtain ⟨t, hF, ht⟩ := hinf F x θ a b r j hr hθ hb
    refine ⟨t, hF, fun v _ hc => ?_, fun v h => ?_⟩
    · have := (w589191 hcc hr a b v).2.1.1
      rw [hc] at this
      simp at this
    · obtain rfl : j = low a b v := Sum.inr_injective h
      have := ht v (w671802 a b v)
      exact ⟨this.1, this.2.2⟩

end Choice

section Cover
variable {r : ℕ} (hcc : w915604) (hr : 2 ≤ r) (θ : ℝ) (a b : 𝓞 F) (S : Finset (HeightOneSpectrum (𝓞 F)))
  (t : v943885 r → Fin 5 → 𝓞 F)

def v779970 : w667447 r → 𝓞 F := Sum.elim ![a, b] fun x => t x.1 x.2

theorem w260992 (f : v943885 r) {g : MvPolynomial (w667447 r) ℤ} (hg : rename (w069986 f) g = g) :
    aeval (v779970 a b t) g = aeval (w420708 a b (t f)) g := by
  have : w420708 a b (t f) = v779970 a b t ∘ w069986 f := by
    funext l; rcases l with i | ⟨g, i⟩ <;> rfl
  rw [this, ← aeval_rename, hg]

theorem w600678 {f : v943885 r} (hF : w813601 f θ a b (t f)) : aeval (w420708 a b (t f)) f.v791575 ≠ 0 := by
  unfold v943885.v791575
  split_ifs with hs
  · intro h0
    have hn := (hF.form 5).1
    have hL := (hF.form 2).1
    have := hF.rel
    simp only [v943885.v748800, v943885.v791575, if_pos hs, map_sub, map_mul, map_pow] at this
    rw [h0, zero_mul, mul_zero, zero_pow (v107074 f), mul_zero, sub_zero] at this
    exact pow_ne_zero _ (mul_ne_zero hn hL) this
  · simp

theorem w037721 {f : v943885 r} (hF : w813601 f θ a b (t f)) : aeval (v779970 a b t) f.lead ≠ 0 := by
  rw [w260992 a b t f (w029050 f)]
  simp only [v943885.lead, map_mul, map_pow]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (w600678 θ a b t hF)) (pow_ne_zero _ (hF.form 5).1))
    (pow_ne_zero _ (hF.form 2).1)

theorem w869445 {f : v943885 r} (hF : w813601 f θ a b (t f)) (hθ : 0 ≤ θ) :
    w168457 (aeval (v779970 a b t) f.lead) ≤ f.w014387 * θ := by
  rw [w260992 a b t f (w029050 f)]
  simp only [v943885.lead, map_mul, map_pow]
  have hu : w168457 (aeval (w420708 a b (t f)) f.v791575) ≤ (if f.shift then 7 else 0) * θ := by
    unfold v943885.v791575
    split_ifs with hs
    · have := (hF.flat.2 3).2
      have h7 : f.v668546 3 = 7 := by rcases f with f | f <;> rfl
      simpa [v943885.w185648, w420708, h7] using this
    · simp [w915336]
  have hn := (hF.form 5).2
  have hL := (hF.form 2).2
  have h1 := w120012 (aeval (w420708 a b (t f)) f.v791575 ^ 2 * aeval (w420708 a b (t f)) (f.w185648 2) ^ f.e)
    (aeval (w420708 a b (t f)) f.top ^ (f.e - 1))
  have h2 := w120012 (aeval (w420708 a b (t f)) f.v791575 ^ 2) (aeval (w420708 a b (t f)) (f.w185648 2) ^ f.e)
  have h3 := w783478 (aeval (w420708 a b (t f)) f.v791575) 2
  have h4 := w783478 (aeval (w420708 a b (t f)) (f.w185648 2)) f.e
  have h5 := w783478 (aeval (w420708 a b (t f)) f.top) (f.e - 1)
  have w574061 : f.v489398 5 = f.w185648 2 := rfl
  have e2 : f.v489398 2 = f.top := rfl
  have w705478 : f.w393435 5 = f.v668546 2 := rfl
  rw [w574061, w705478] at hn
  rw [e2] at hL
  have w815067 : (f.w014387 : ℝ) = (if f.shift then 14 else 0) + f.e * f.v668546 2 + ((f.e - 1 : ℕ) : ℝ) * f.w393435 2 := by
    unfold v943885.w014387; split_ifs <;> push_cast <;> ring
  rw [w815067]
  have : ((if f.shift then 7 else 0 : ℝ)) * 2 = (if f.shift then 14 else 0) := by split_ifs <;> norm_num
  have hn' : (f.e : ℝ) * w168457 (aeval (w420708 a b (t f)) (f.w185648 2)) ≤ f.e * (f.v668546 2 * θ) :=
    mul_le_mul_of_nonneg_left hn (by positivity)
  have hL' : ((f.e - 1 : ℕ) : ℝ) * w168457 (aeval (w420708 a b (t f)) f.top) ≤ ((f.e - 1 : ℕ) : ℝ) * (f.w393435 2 * θ) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  push_cast at h3
  nlinarith

variable (F) in
abbrev w877358 : Type := HeightOneSpectrum (𝓞 F) ⊕ InfinitePlace F

def w421570 (f : v943885 r) : w877358 F → Fin 6 → ℝ := Sum.elim (w893233 f a b (t f)) (w570704 f θ a b (t f))

def w464261 (f : v943885 r) : w877358 F → ℝ
  | .inl v => w421570 θ a b t f (.inl v) 0 + w421570 θ a b t f (.inl v) 1 - w020375 hcc hr a b v
  | .inr v => w421570 θ a b t f (.inr v) 0 + w421570 θ a b t f (.inr v) 1 - (w421570 θ a b t f (.inr v) 0 / r + 6 * r)

def w197077 (f : v943885 r) : w877358 F → Prop
  | .inl v => v ∈ S ∧ v500975 hcc hr a b v = f
  | .inr v => f = .inr (low a b v)

def w330111 (f : v943885 r) (w : w877358 F) : ℝ :=
  v440608 r * (f.w750065 (w421570 θ a b t f w) + w464261 hcc hr θ a b t f w +
    (1 / 2 - 1 / (2 * v440608 r)) * w421570 θ a b t f w 1) - ∑ s, w421570 θ a b t f w s

def use (f : v943885 r) : Finset (Fin 6 → Fin (v440608 r * w807820 r + 1)) :=
  Finset.univ.filter fun ψ => ∀ w, w197077 hcc hr a b S f w → w330111 hcc hr θ a b t f w ≤ ∑ s, (ψ s : ℕ) * w421570 θ a b t f w s

def up (v : HeightOneSpectrum (𝓞 F)) : ℕ := ⌈w330111 hcc hr θ a b t (v500975 hcc hr a b v) (.inl v)⌉₊

def w542240 (v : InfinitePlace F) : ℝ :=
  w330111 hcc hr θ a b t (.inr (low a b v)) (.inr v) -
    v440608 r * v943885.w750065 (Sum.inr (low a b v) : v943885 r) (w421570 θ a b t (.inr (low a b v)) (.inr v))

theorem w953884 (f : v943885 r) : aeval (w420708 a b (t f)) f.v206528 = ![a, b, a + b] f.v761929 := by
  unfold v943885.v206528; generalize f.v761929 = j; fin_cases j <;> simp [w420708]

theorem w681289 (f : v943885 r) : aeval (w420708 a b (t f)) f.snd = ![b, a, a] f.v761929 := by
  unfold v943885.snd; generalize f.v761929 = j; fin_cases j <;> simp [w420708]

theorem w644288 {f : v943885 r} (hF : w813601 f θ a b (t f)) (v : HeightOneSpectrum (𝓞 F)) {G : ℝ}
    (hG : f.w827823 (w893233 f a b (t f) v) G) : v121985 v (aeval (w420708 a b (t f)) f.v791575) = 0 := by
  have hu := w600678 θ a b t hF
  unfold v943885.v791575 at hu ⊢
  split_ifs with hs
  · rw [if_pos hs] at hu
    have w713276 : ∀ s, aeval (w420708 a b (t f)) (f.v489398 s) ≠ 0 := fun s => (hF.form s).1
    have hrel := hF.rel
    simp only [v943885.v748800, v943885.v791575, if_pos hs, map_sub, map_mul, map_pow, sub_eq_zero] at hrel
    have h5 : aeval (w420708 a b (t f)) (f.w185648 2) ≠ 0 := w713276 5
    have h2 : aeval (w420708 a b (t f)) f.top ≠ 0 := w713276 2
    have h3 : aeval (w420708 a b (t f)) (f.w185648 0) ≠ 0 := w713276 3
    have h4 : aeval (w420708 a b (t f)) (f.w185648 1) ≠ 0 := w713276 4
    have h1 : aeval (w420708 a b (t f)) f.snd ≠ 0 := w713276 1
    have := congrArg (v121985 v) hrel
    rw [v182947 v (mul_ne_zero h5 h2), v232594 v h5 h2,
      v232594 v (pow_ne_zero _ h3) (pow_ne_zero _ (mul_ne_zero h4 (mul_ne_zero hu h1))), v182947 v h3,
      v182947 v (mul_ne_zero h4 (mul_ne_zero hu h1)), v232594 v h4 (mul_ne_zero hu h1), v232594 v hu h1] at this
    have hr := hG.rel
    have e : (f.e : ℝ) * v121985 v (aeval (w420708 a b (t f)) (f.w185648 3)) = 0 := by
      have := congrArg (fun n : ℕ => (n : ℝ)) this
      simp only [Nat.cast_add, Nat.cast_mul] at this
      simp only [w893233] at hr
      have w574061 : f.v489398 5 = f.w185648 2 := rfl
      have e2 : f.v489398 2 = f.top := rfl
      have w694113 : f.v489398 3 = f.w185648 0 := rfl
      have w033666 : f.v489398 4 = f.w185648 1 := rfl
      have e1 : f.v489398 1 = f.snd := rfl
      rw [w574061, e2, w694113, w033666, e1] at hr
      linear_combination hr - this
    have he : (f.e : ℝ) ≠ 0 := by exact_mod_cast v107074 f
    exact_mod_cast (mul_eq_zero.1 e).resolve_left he
  · simp [v976526]

theorem w436553 {f : v943885 r} (hF : w813601 f θ a b (t f)) (v : HeightOneSpectrum (𝓞 F)) {G : ℝ}
    (hG : f.w827823 (w893233 f a b (t f) v) G) :
    (v121985 v (aeval (v779970 a b t) (f.lead ^ v440608 r)) : ℝ) = v440608 r * f.w750065 (w893233 f a b (t f) v) := by
  have hu := w600678 θ a b t hF
  have h5 : aeval (w420708 a b (t f)) (f.w185648 2) ≠ 0 := (hF.form 5).1
  have h2 : aeval (w420708 a b (t f)) f.top ≠ 0 := (hF.form 2).1
  rw [map_pow, w260992 a b t f (w029050 f)]
  simp only [v943885.lead, map_mul, map_pow]
  rw [v182947 v (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ h5)) (pow_ne_zero _ h2)),
    v232594 v (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ h5)) (pow_ne_zero _ h2),
    v232594 v (pow_ne_zero _ hu) (pow_ne_zero _ h5), v182947 v hu, v182947 v h5, v182947 v h2,
    w644288 θ a b t hF v hG]
  simp only [v943885.w750065, w893233]
  have w574061 : f.v489398 5 = f.w185648 2 := rfl
  have e2 : f.v489398 2 = f.top := rfl
  rw [w574061, e2]
  push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (v107074 f))]
  ring

theorem w447237 (ht : ∀ f, w767388 hcc hr θ a b S f (t f)) (v : HeightOneSpectrum (𝓞 F)) (w573381 : v ∈ S) :
    v440608 r * w481695 a b v + (5 * v440608 r / 2 - 1 / 2) * v121985 v (![b, a, a] (top a b v)) -
      (v440608 r + 3) * w020375 hcc hr a b v - 6 * v121985 v (a * b * (a + b)) ≤
    (up hcc hr θ a b t v : ℝ) - v121985 v (aeval (v779970 a b t) ((v500975 hcc hr a b v).lead ^ v440608 r)) := by
  have hfr := (w589191 hcc hr a b v).1
  have w974735 : w330111 hcc hr θ a b t (v500975 hcc hr a b v) (.inl v) ≤ up hcc hr θ a b t v := Nat.le_ceil _
  generalize hf : v500975 hcc hr a b v = f at hfr w974735 ⊢
  obtain ⟨hG, hsum⟩ := (ht f).2.1 v w573381 hf
  rw [w436553 θ a b t (ht f).1 v hG]
  have hT : (0 : ℝ) < v440608 r := by exact_mod_cast v910855 r (by omega)
  have h0 : w893233 f a b (t f) v 0 = v121985 v (![b, a, a] (top a b v)) + w481695 a b v := by
    show (v121985 v (aeval (w420708 a b (t f)) f.v206528) : ℝ) = _
    rw [w953884, hfr, w197157]; push_cast; ring
  have h1 : w893233 f a b (t f) v 1 = v121985 v (![b, a, a] (top a b v)) := by
    show (v121985 v (aeval (w420708 a b (t f)) f.snd) : ℝ) = _
    rw [w681289, hfr]
  have hg : w464261 hcc hr θ a b t f (.inl v) = w893233 f a b (t f) v 0 + w893233 f a b (t f) v 1 -
      w020375 hcc hr a b v := rfl
  have hn : w330111 hcc hr θ a b t f (.inl v) = v440608 r * (f.w750065 (w893233 f a b (t f) v) +
      w464261 hcc hr θ a b t f (.inl v) + (1 / 2 - 1 / (2 * v440608 r)) * w893233 f a b (t f) v 1) -
      ∑ s, w893233 f a b (t f) v s := rfl
  rw [hn, hg, h0, h1] at w974735
  have e : (v440608 r : ℝ) * (1 / (2 * v440608 r)) = 1 / 2 := by field_simp
  nlinarith [e, hsum, w974735]

theorem w547638 (hr1 : 1 ≤ r) (f : v943885 r) : f.e ≤ r ^ 2 := by
  rcases f with ⟨_, _, i, _⟩ | j
  · simp only [v943885.e, Sum.elim_inl]; exact i.isLt
  · simp only [v943885.e, Sum.elim_inr]; exact Nat.one_le_pow _ _ (by omega)

theorem w525017 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (w573381 : x ∈ v.asIdeal) : 1 ≤ v121985 v x := by
  unfold v121985
  refine (FiniteMultiplicity.of_not_isUnit ?_ ?_).le_multiplicity_of_pow_dvd ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hx
  · rw [pow_one, Ideal.dvd_span_singleton]; exact w573381

theorem v536413 (ht : ∀ f, w767388 hcc hr θ a b S f (t f)) (v : HeightOneSpectrum (𝓞 F)) (w573381 : v ∈ S)
    (hN : 1 ≤ v121985 v (a * b * (a + b))) (hex : w481695 a b v ≤ v121985 v (a * b * (a + b))) :
    (up hcc hr θ a b t v : ℝ) ≤ 16 * v440608 r * (r ^ 2 + 2) * ((v121985 v (a * b * (a + b)) : ℝ) + w563511 v) := by
  have hN1 : (1 : ℝ) ≤ v121985 v (a * b * (a + b)) := by exact_mod_cast hN
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hLr : (w020375 hcc hr a b v : ℝ) ≤ 3 * v121985 v (a * b * (a + b)) + 2 * w563511 v := by
    have h1 : (r : ℝ) * w020375 hcc hr a b v ≤ r * ((min (w481695 a b v) 1 : ℕ) : ℝ) + (r + 2) * w563511 v + w481695 a b v := by
      exact_mod_cast (w589191 hcc hr a b v).2.2
    have w159613 : ((min (w481695 a b v) 1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
    have hM : (w481695 a b v : ℝ) ≤ v121985 v (a * b * (a + b)) := by exact_mod_cast hex
    have hδ : (0 : ℝ) ≤ w563511 v := by positivity
    have w456038 : (r : ℝ) * ((min (w481695 a b v) 1 : ℕ) : ℝ) ≤ r := by nlinarith
    have w475049 : (r + 2 : ℝ) * w563511 v ≤ 2 * r * w563511 v := by nlinarith
    have w303567 : (w481695 a b v : ℝ) ≤ r * v121985 v (a * b * (a + b)) := by nlinarith
    by_contra hc
    push_neg at hc
    nlinarith [mul_lt_mul_of_pos_left hc (by linarith : (0 : ℝ) < r)]
  have hfr := (w589191 hcc hr a b v).1
  have hc : (up hcc hr θ a b t v : ℝ) ≤ max (w330111 hcc hr θ a b t (v500975 hcc hr a b v) (.inl v)) 0 + 1 := by
    unfold up
    rcases le_or_gt (w330111 hcc hr θ a b t (v500975 hcc hr a b v) (.inl v)) 0 with h | h
    · have h0 := le_max_right (w330111 hcc hr θ a b t (v500975 hcc hr a b v) (.inl v)) 0
      rw [Nat.ceil_eq_zero.2 h]
      push_cast
      linarith
    · have := Nat.ceil_lt_add_one h.le; rw [max_eq_left h.le]; linarith
  obtain ⟨f, hf⟩ : ∃ f, v500975 hcc hr a b v = f := ⟨_, rfl⟩
  rw [hf] at hfr hc
  obtain ⟨hG, hsum⟩ := (ht f).2.1 v w573381 hf
  have hn : w330111 hcc hr θ a b t f (.inl v) = v440608 r * (f.w750065 (w893233 f a b (t f) v) +
      (w893233 f a b (t f) v 0 + w893233 f a b (t f) v 1 - w020375 hcc hr a b v) +
      (1 / 2 - 1 / (2 * v440608 r)) * w893233 f a b (t f) v 1) - ∑ s, w893233 f a b (t f) v s := rfl
  rw [hn] at hc
  have ho := hG.nonneg
  have hT : (1 : ℝ) ≤ v440608 r := by
    have h1 : 1 ≤ r := by omega
    have := v910855 r h1
    exact_mod_cast this
  have he : (f.e : ℝ) ≤ r ^ 2 := by
    have h1 : 1 ≤ r := by omega
    exact_mod_cast w547638 h1 f
  have he1 : (1 : ℝ) ≤ f.e := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (v107074 f)
  have w940935 := Fin.sum_univ_six (w893233 f a b (t f) v)
  have w262360 : (0 : ℝ) ≤ w020375 hcc hr a b v := by positivity
  have hlo : f.w750065 (w893233 f a b (t f) v) ≤ r ^ 2 * ∑ s, w893233 f a b (t f) v s := by
    unfold v943885.w750065
    rw [w940935]
    nlinarith [ho 0, ho 1, ho 2, ho 3, ho 4, ho 5]
  have hq : (0 : ℝ) ≤ 1 / (2 * v440608 r) := by positivity
  have w660186 : f.w750065 (w893233 f a b (t f) v) +
      (w893233 f a b (t f) v 0 + w893233 f a b (t f) v 1 - w020375 hcc hr a b v) +
      (1 / 2 - 1 / (2 * v440608 r)) * w893233 f a b (t f) v 1 ≤ (r ^ 2 + 2) * ∑ s, w893233 f a b (t f) v s := by
    rw [w940935] at hlo ⊢
    nlinarith [ho 0, ho 1, ho 2, ho 3, ho 4, ho 5]
  have w131380 : ∑ s, w893233 f a b (t f) v s ≤ 15 * v121985 v (a * b * (a + b)) + 6 * w563511 v := by
    linarith
  have w192596 : 0 ≤ ∑ s, w893233 f a b (t f) v s := Finset.sum_nonneg fun s _ => ho s
  have hA : (1 : ℝ) ≤ v440608 r * (r ^ 2 + 2) := by nlinarith
  have hδ : (0 : ℝ) ≤ w563511 v := by positivity
  have w456038 : (v440608 r : ℝ) * (f.w750065 (w893233 f a b (t f) v) +
      (w893233 f a b (t f) v 0 + w893233 f a b (t f) v 1 - w020375 hcc hr a b v) +
      (1 / 2 - 1 / (2 * v440608 r)) * w893233 f a b (t f) v 1) ≤ v440608 r * ((r ^ 2 + 2) * ∑ s, w893233 f a b (t f) v s) :=
    mul_le_mul_of_nonneg_left w660186 (by linarith)
  have w475049 : (v440608 r : ℝ) * ((r ^ 2 + 2) * ∑ s, w893233 f a b (t f) v s) ≤
      v440608 r * (r ^ 2 + 2) * (15 * v121985 v (a * b * (a + b)) + 6 * w563511 v) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left w131380 (by linarith)
  have w303567 : (1 : ℝ) ≤ v440608 r * (r ^ 2 + 2) * v121985 v (a * b * (a + b)) := by nlinarith
  have w824431 : (0 : ℝ) ≤ v440608 r * (r ^ 2 + 2) * w563511 v := by positivity
  have hmax : max (v440608 r * (f.w750065 (w893233 f a b (t f) v) +
      (w893233 f a b (t f) v 0 + w893233 f a b (t f) v 1 - w020375 hcc hr a b v) +
      (1 / 2 - 1 / (2 * v440608 r)) * w893233 f a b (t f) v 1) - ∑ s, w893233 f a b (t f) v s) 0 ≤
      v440608 r * (r ^ 2 + 2) * (15 * v121985 v (a * b * (a + b)) + 6 * w563511 v) :=
    max_le (by linarith) (by positivity)
  have hfin : (up hcc hr θ a b t v : ℝ) ≤ v440608 r * (r ^ 2 + 2) * (15 * v121985 v (a * b * (a + b)) + 6 * w563511 v) + 1 := by
    linarith
  linarith

theorem w095222 (ht : ∀ f, w767388 hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    (100000 * r - 100003 : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) -
      (600000 * r ^ 2 + 20 * r) ≤ w542240 hcc hr θ a b t v := by
  unfold w542240
  generalize hj : low a b v = j
  have hG := (ht (.inr j)).2.2 v (by rw [hj])
  obtain ⟨hG, hsum⟩ := hG
  have hT : (v440608 r : ℝ) = 100000 * r := by unfold v440608; push_cast; ring
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h0 : w570704 (Sum.inr j : v943885 r) θ a b (t (.inr j)) v 0 =
      θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (w420708 a b (t (.inr j))) (v943885.v206528 (Sum.inr j : v943885 r)) : 𝓞 F) : F)) = _
    rw [w953884]; simp [v943885.v761929]
  have hlo : v943885.w750065 (Sum.inr j : v943885 r) (w421570 θ a b t (.inr j) (.inr v)) = w421570 θ a b t (.inr j) (.inr v) 5 := by
    simp [v943885.w750065, v943885.e]
  unfold w330111
  rw [hlo]
  show (100000 * r - 100003 : ℝ) * _ - _ ≤ v440608 r * (w570704 _ θ a b (t (.inr j)) v 5 +
    (w570704 _ θ a b (t (.inr j)) v 0 + w570704 _ θ a b (t (.inr j)) v 1 -
      (w570704 _ θ a b (t (.inr j)) v 0 / r + 6 * r)) + (1 / 2 - 1 / (2 * v440608 r)) * w570704 _ θ a b (t (.inr j)) v 1) -
    ∑ s, w570704 _ θ a b (t (.inr j)) v s - v440608 r * w570704 _ θ a b (t (.inr j)) v 5
  rw [← h0]
  have w122121 := hG.nonneg 1
  have w116903 := hG.nonneg 0
  have w172530 : (v440608 r : ℝ) ≠ 0 := ne_of_gt (by rw [hT]; linarith)
  have w421475 : (r : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have e : (v440608 r : ℝ) * (1 / (2 * v440608 r)) = 1 / 2 := by field_simp
  have e2 : (v440608 r : ℝ) * (w570704 (Sum.inr j : v943885 r) θ a b (t (.inr j)) v 0 / r) =
      100000 * w570704 (Sum.inr j : v943885 r) θ a b (t (.inr j)) v 0 := by
    rw [hT]; field_simp
  have w965737 : 0 ≤ (v440608 r : ℝ) * w570704 (Sum.inr j : v943885 r) θ a b (t (.inr j)) v 1 := by positivity
  rw [hT] at w965737 e e2 ⊢
  nlinarith [e, e2, hsum, w965737, w122121, w116903]

theorem w177141 (ht : ∀ f, w767388 hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    0 ≤ θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F)) := by
  generalize hj : low a b v = j
  have hG := ((ht (.inr j)).2.2 v (by rw [hj])).1.nonneg 0
  have h0 : w570704 (Sum.inr j : v943885 r) θ a b (t (.inr j)) v 0 =
      θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (w420708 a b (t (.inr j))) (v943885.v206528 (Sum.inr j : v943885 r)) : 𝓞 F) : F)) = _
    rw [w953884]; simp [v943885.v761929]
  rw [h0] at hG; exact hG

theorem w507972 (ht : ∀ f, w767388 hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    |w542240 hcc hr θ a b t v| ≤ (8 * v440608 r + 3) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) +
      (46 * v440608 r + 20) * r := by
  unfold w542240
  generalize hj : low a b v = j
  obtain ⟨hG, hsum⟩ := (ht (.inr j)).2.2 v (by rw [hj])
  have h0 : w570704 (Sum.inr j : v943885 r) θ a b (t (.inr j)) v 0 =
      θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (w420708 a b (t (.inr j))) (v943885.v206528 (Sum.inr j : v943885 r)) : 𝓞 F) : F)) = _
    rw [w953884]; simp [v943885.v761929]
  have hlo : v943885.w750065 (Sum.inr j : v943885 r) (w421570 θ a b t (.inr j) (.inr v)) = w421570 θ a b t (.inr j) (.inr v) 5 := by
    simp [v943885.w750065, v943885.e]
  unfold w330111
  rw [hlo]
  show |v440608 r * (w570704 _ θ a b (t (.inr j)) v 5 +
    (w570704 _ θ a b (t (.inr j)) v 0 + w570704 _ θ a b (t (.inr j)) v 1 -
      (w570704 _ θ a b (t (.inr j)) v 0 / r + 6 * r)) + (1 / 2 - 1 / (2 * v440608 r)) * w570704 _ θ a b (t (.inr j)) v 1) -
    ∑ s, w570704 _ θ a b (t (.inr j)) v s - v440608 r * w570704 _ θ a b (t (.inr j)) v 5| ≤ _
  rw [← h0]
  have ho := hG.nonneg
  have w940935 := Fin.sum_univ_six (w570704 (Sum.inr j : v943885 r) θ a b (t (.inr j)) v)
  have hT : (1 : ℝ) ≤ v440608 r := by
    have h1 : 1 ≤ r := by omega
    have := v910855 r h1
    exact_mod_cast this
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  set o := w570704 (Sum.inr j : v943885 r) θ a b (t (.inr j)) v with w296684
  have e2 : (v440608 r : ℝ) * ((1 / 2 - 1 / (2 * v440608 r)) * o 1) = v440608 r * o 1 / 2 - o 1 / 2 := by
    field_simp
  have p1 : 0 ≤ (v440608 r : ℝ) * (o 0 - o 0 / r) := mul_nonneg (by linarith) (sub_nonneg.2 (div_le_self (ho 0) hr1))
  have w737899 : o 1 ≤ 3 * o 0 + 20 * r := by
    rw [w940935] at hsum; linarith [ho 0, ho 2, ho 3, ho 4, ho 5]
  have p2 : (v440608 r : ℝ) * o 1 ≤ v440608 r * (3 * o 0 + 20 * r) := mul_le_mul_of_nonneg_left w737899 (by linarith)
  have w042049 : 0 ≤ (v440608 r : ℝ) * o 1 := mul_nonneg (by linarith) (ho 1)
  have w182631 : 0 ≤ (v440608 r : ℝ) * (o 0 / r) := mul_nonneg (by linarith) (div_nonneg (ho 0) (by linarith))
  have w682313 : 0 ≤ (v440608 r : ℝ) * o 0 := mul_nonneg (by linarith) (ho 0)
  have w734003 : 0 ≤ (v440608 r : ℝ) * r := by nlinarith
  have w192596 : 0 ≤ ∑ s, o s := Finset.sum_nonneg fun s _ => ho s
  rw [abs_le]
  constructor <;> nlinarith [e2, p1, p2, w042049, w182631, w682313, w734003, hsum, w192596, ho 0, ho 1]

theorem w070221 (ht : ∀ f, w767388 hcc hr θ a b S f (t f)) (f : v943885 r) (w : w877358 F) (hw : w197077 hcc hr a b S f w) :
    f.w827823 (w421570 θ a b t f w) (w464261 hcc hr θ a b t f w) := by
  rcases w with v | v
  · exact ((ht f).2.1 v hw.1 hw.2).1
  · exact ((ht f).2.2 v hw).1

end Cover
end w274618

end w439130.Flat.v033979
