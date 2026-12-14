import P.M74046
import P.M46515

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)

variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem w311924 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) :=
  (ZMod.isUnit_iff_coprime _ _).2 <|
    ((Nat.coprime_primes q.2 P.2).2 fun e => h (Subtype.ext e.symm)).pow_right k

theorem w810262 (h : K.w919035) (hs : w554842 K dep τ)
    (R : w348423 K dep τ) (q : Nat.Primes) (m : ℕ) (g : w354531)
    (hoff : w587580 (w982874 g R.Z) (w975189 (w078492 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z) (K.π
        / 4)) :
    v288354.w202722 K.level R.I R.v761929 g⁻¹ (10 * K.π) 1 := by
  set u : ℤ := ((q : ℕ) : ℤ) ^ m
  set L : w536022 dep → w226370 :=
      fun β ω => w975189 (w078492 K dep τ u) R.Z (w766202 K dep τ β) ω
  have hπ : 0 < K.π := h.w987722.1
  obtain ⟨B, hB, w264725⟩ := (w444176.w977628 h (g := 1) (Z' := R.Z ∘ Sum.inr)
    (w386967 R.Z (w719274 K dep) 0 R.w024166 Function.Embedding.inr)
    (fun α => (w006251 h (.inr α)).2) (w525460 h hs).2.2).1
  have w122445 : w587580 L (w982874 g R.v761929) (K.π / 4) :=
    w938751 _ _ _ (w472476 _ _ _ hoff fun β v => v (w766202 K dep τ β))
  refine ⟨insert q B, ?_, fun P hP w982678 => ?_⟩
  · have : ((insert q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le q B
    linarith
  have w158248 : P ≠ q := fun e => w982678 (e ▸ Finset.mem_insert_self q B)
  obtain ⟨E₀, w636585⟩ := w264725 P hP fun h => w982678 (Finset.mem_insert_of_mem h)
  obtain ⟨E, hE, hind⟩ := (v288354.w819794 w776761 w464206
      w982958.w485728).2.2.2.2.2.2.1 _
    (R.Z ∘ Sum.inr) R.I R.I' E₀ K.π (fun α => R.w993046 α) R.w821279 w636585
  let U := (w311924 w158248 n).unit ^ m
  let f : w036615 dep → (w480783 K dep → ℤ) → ℤ := fun β => (w842430 hs u β).choose
  let Y : w080701.w063112.w934409 R.I → w480783 K dep → ℤ :=
    fun c x => R.Z (.inl x) (v973109 R.I c)
  let w : w536022 dep → (ZMod ((P : ℕ) ^ n))ˣ := fun α =>
    if α.2 then 1 else U ^ w183528 K τ (G.w036615.v153197 α.1)
  let s : w080701.w063112.w934409 R.I → w536022 dep → ZMod ((P : ℕ) ^ n) := fun c α =>
    if α.2 then 0 else ((f α.1 (Y c) : ℤ) : ZMod ((P : ℕ) ^ n))
  let e : w080701.w063112.w934409 R.I →
      (w536022 dep → ZMod ((P : ℕ) ^ n)) ≃ (w536022 dep → ZMod ((P : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  obtain ⟨hU, hI⟩ := w080701.Indep.w381272 hE.1 hind e
  let E₁ : w536022 dep → w131897 → ZMod ((P : ℕ) ^ n) := fun α ω =>
    e (w080701.w886509 R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (.inr α) ω : ℤ) : ZMod ((P : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    rintro ω hω ⟨β, _ | _⟩
    · have hY : Y (w080701.w886509 R.I ω) = (fun α => R.Z α ω) ∘ Sum.inl :=
        funext fun x => w080701.w063112.w977548 (R.w279447 x) ω
      change s (w080701.w886509 R.I ω) (β, false) + (w (β, false) : ZMod ((P : ℕ) ^ n)) *
        E (β, false) ω = _
      simp only [s, w, L, U, w975189, Bool.false_eq_true, ↓reduceIte, hY, hω,
        (w842430 hs u β).choose_spec (fun α => R.Z α ω)]
      push_cast [Units.val_pow_eq_pow_val, IsUnit.unit_spec, u]
      ring
    · change s (w080701.w886509 R.I ω) (β, true) + (w (β, true) : ZMod ((P : ℕ) ^ n)) *
        E (β, true) ω = _
      simp [s, w, L, hω, w975189, w766202, w078492]
  have w371426 : w239044 ((P : ℕ) ^ n) L E₁ K.π := by
    refine ⟨hU, le_trans (MeasureTheory.measureReal_mono fun ω hω => ?_) hE.2⟩
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have w530396 := w806348 _ (w982874 g R.v761929) E₁ _ (w847934 _ _ _ E₁ K.π (K.π /
      4) w371426 w122445)
    (fun β => (R.w024166.1 (w766202 K dep τ β)).w205776 g) g⁻¹
  have w266882 : w982874 g⁻¹ (w982874 g R.v761929) = R.v761929 := by
    funext β
    change w205776 (g⁻¹ * g) (R.v761929 β) = R.v761929 β
    rw [inv_mul_cancel]
    rfl
  rw [w266882] at w530396
  refine ⟨fun α => w205776 g⁻¹ (E₁ α), w645023 _ _ _ _ _ w530396 (by linarith), ?_⟩
  have hfix : (fun ω α => w205776 g⁻¹⁻¹ (w205776 g⁻¹ (E₁ α)) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change w205776 (g⁻¹⁻¹ * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [inv_mul_cancel]
    rfl
  rwa [hfix]

namespace w319818
variable {R : w348423 K dep τ} {q : Nat.Primes} {m : ℕ}

private theorem w460869 (h : K.w919035) (hs : w554842 K dep τ)
    (hg : w319818 R q m) (l : ι) :
    τ l * K.J ≤ (m * w183528 K τ l : ℕ) * Real.log (q : ℕ) ∧
      (m * w183528 K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, hr, hlo, hhi⟩ := w614258 hs l
  have w551961 : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have hr' : (w183528 K τ l : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hr
  have hQ := h.w473987 (i := 0) (j := 13) (by norm_num)
  have w513829 : (K.Q : ℝ) ^ 13 * K.w861225 = K.J := h.w486559
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
    h.w889977 K.J (by norm_num)
  have hb' : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.w861225 :=
    h.w402796 h.w705503.le (by norm_num)
  have hX := h.w169921.1
  have hL := h.w026634
  rw [Nat.cast_mul, mul_comm (m : ℝ), mul_assoc]
  have hx0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by nlinarith [hg.lo]
  constructor
  · nlinarith [mul_le_mul hlo hg.lo (by nlinarith) (by positivity), mul_le_mul_of_nonneg_left
      (h.w108856 13).le w551961]
  · nlinarith [mul_le_mul hr' (hg.hi.trans (by linarith : _ ≤ K.w861225)) hx0 (by positivity)]

private theorem w282390 (h : K.w919035) (hs : w554842 K dep τ)
    (hg : w319818 R q m) {z : ι → ℤ}
    (hz : w989505 K q (fun l => m * w183528 K τ l) z) (β : w036615 dep) :
    |(z (G.w036615.v153197 β) : ℝ)| * Real.exp (w719274 K dep (.inr (β, true)) + K.w544112) ≤
      Real.exp (w719274 K dep (w766202 K dep τ (β, false))) := by
  set r := w183528 K τ (G.w036615.v153197 β)
  have hW : w719274 K dep (w766202 K dep τ (β, false)) = K.w070873 + r * K.w861225 :=
    w197139 β (w614258 hs _).2.1
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (w614258 hs _).1
  have hq : (0 : ℝ) < (q : ℕ) := Nat.cast_pos.2 q.2.pos
  have w462571 : ((q : ℕ) : ℝ) ^ (m * r) ≤ Real.exp (r * K.w861225) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp, Nat.cast_mul]
    have := mul_le_mul_of_nonneg_left (hg.hi.trans (sub_le_self _ h.w169921.1))
      (by positivity : (0 : ℝ) ≤ r)
    linarith
  rw [hW, show w719274 K dep (.inr (β, true)) = K.w544112 from rfl]
  calc |(z (G.w036615.v153197 β) : ℝ)| * Real.exp (K.w544112 + K.w544112)
      ≤ Real.exp (r * K.w861225) * Real.exp (K.J / (K.Q : ℝ) ^ 12) *
          Real.exp (K.w544112 + K.w544112) := by gcongr; exact (hz _).trans (by gcongr)
    _ ≤ Real.exp (K.w070873 + r * K.w861225) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith [h.w169921.2.2.2.1]

theorem w292467 (h : K.w919035) (hs : w554842 K dep τ) (hg : w319818 R q m) :
    (∀ l, τ l * K.J ≤ (m * w183528 K τ l : ℕ) * Real.log (q : ℕ) ∧
        (m * w183528 K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧
      ∃ mv : (ι → ℤ) → w354531, mv 0 = 1 ∧
        ∀ z, w989505 K q (fun l => m * w183528 K τ l) z →
          w587580 (w982874 (mv z) R.Z) (w975189 (w521337 K dep τ z) R.Z) K.π ∧
            w587580 (w982874 (mv z) R.v761929) (G.v099498 dep z R.v761929) K.π := by
  refine ⟨hg.w460869 h hs, ?_⟩
  have hsep : w180949 (fun β : w036615 dep => w766202 K dep τ (β, false))
      fun β => (.inr (β, true) : w028244 K dep) :=
    ⟨fun β β' e => (Prod.mk.inj (w779453 hs e)).1,
      fun β β' e => Bool.false_ne_true (Prod.mk.inj (w779453 hs e)).2⟩
  have hex : ∀ z, ∃ g : w354531, w989505 K q (fun l => m * w183528 K τ l) z →
      w587580 (w982874 g R.Z) (w975189 (w521337 K dep τ z) R.Z) K.π := fun z => by
    by_cases hz : w989505 K q (fun l => m * w183528 K τ l) z
    · obtain ⟨g, hg'⟩ := h.w174597 (fun β => z (G.w036615.v153197 β)) hsep hs.w345748
        R.w024166 (hg.w282390 h hs hz)
      exact ⟨g, fun _ => hg'.trans (by linarith [h.w987722.1])⟩
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else (hex z).choose, by simp, fun z hz => ?_⟩
  have key : w587580 (w982874 (if z = 0 then 1 else (hex z).choose) R.Z)
      (w975189 (w521337 K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      have e : w975189 (w521337 K dep τ 0) R.Z = R.Z := by
        funext x ω
        simp [w975189, w521337, w582202]
      rw [e, show w982874 1 R.Z = R.Z from rfl]
      simp [w587580, w080701.v780494, h.w987722.1.le]
    · exact (hex z).choose_spec hz
  refine ⟨key, ?_⟩
  have e : G.v099498 dep z R.v761929 =
      fun α ω => w975189 (w521337 K dep τ z) R.Z (w766202 K dep τ α) ω := by
    funext α ω
    have e := congrFun (w093456 hs z fun x => R.Z x ω) α
    rcases α with ⟨β, _ | _⟩ <;> simpa [G.v099498, w348423.v761929, w975189] using e.symm
  rw [e]
  exact w472476 _ _ _ key fun α v => v (w766202 K dep τ α)

end w319818

end w403962.w816080
