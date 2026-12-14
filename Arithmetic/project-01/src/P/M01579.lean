import P.M64548
import P.M98241
import P.M16305

set_option autoImplicit false

noncomputable section
namespace w810138.v028199
open Matrix Complex w123946

variable {g : ℕ}

theorem w409831 {n : Type} (τ : w300491 g) (Z : Matrix (w613553 g) n ℂ) : w805591 τ * Z = 0 ↔ w018871 τ * Z = 0 := by
  have e1 : w018871 τ = fromRows (1 : w300491 g) (0 : w300491 g) * w805591 τ := by
    simp [w018871, w805591, fromRows_mul_fromCols]
  have e2 : w805591 τ = fromCols (1 : w300491 g) (0 : w300491 g) * w018871 τ := by
    simp [w018871, w805591, fromCols_mul_fromBlocks]
  exact ⟨fun h => by rw [e1, Matrix.mul_assoc, h, Matrix.mul_zero],
    fun h => by rw [e2, Matrix.mul_assoc, h, Matrix.mul_zero]⟩

theorem w915349 {n : Type} (τ : w300491 g) (Z : Matrix n (w613553 g) ℂ) :
    Z * w073643 τ = 0 ↔ Z * (1 - w018871 τ) = 0 := by
  have e0 : 1 - w018871 τ = fromBlocks 0 τ 0 1 := by
    rw [sub_eq_iff_eq_add, ← fromBlocks_one, w018871, fromBlocks_add]
    simp
  have e1 : 1 - w018871 τ = w073643 τ * fromCols (0 : w300491 g) (1 : w300491 g) := by
    rw [e0, w073643, fromRows_mul_fromCols]
    simp
  have e2 : w073643 τ = (1 - w018871 τ) * fromRows (0 : w300491 g) (1 : w300491 g) := by
    rw [e0, w073643, fromBlocks_mul_fromRows]
    simp
  exact ⟨fun h => by rw [e1, ← Matrix.mul_assoc, h, Matrix.zero_mul],
    fun h => by rw [e2, ← Matrix.mul_assoc, h, Matrix.zero_mul]⟩

theorem w584887 (v : w662671 g ℂ) (τ : w300491 g) : w746031 v τ ↔ w646443 (w326220 fun e => v e.1 e.2) (w018871 τ) := by
  have h : ∀ Y : v460876 g ℂ, w805591 τ * Y * w073643 τ = 0 ↔ w018871 τ * Y * (1 - w018871 τ) = 0 := fun Y => by
    rw [w915349, Matrix.mul_assoc, w409831, Matrix.mul_assoc]
  refine forall_congr' fun Y => ?_
  rw [h, h, w409831, w409831, w915349, w915349]
  rfl

theorem w552932 (ha : w787185) (M : ℕ) (hM : 0 < M) {K : ℕ} (w : Fin K → Fin g → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) {c : ℝ} (hc : 0 < c) (i : w529675 g M) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (w745872 ζ) = w814753 M (v918804 w ζ) i) ∧
      ∀ q ∈ closure (w745872 '' {ζ | w135607 c (v918804 w ζ)}), AnalyticAt ℂ F q := by
  let a : Fin g → ℚ := fun j => -(((i (.inr j) : ℕ) : ℚ) / M)
  let b : Fin g → ℚ := fun j => ((i (.inl j) : ℕ) : ℚ) / M
  obtain ⟨F, h1, h2⟩ := w413139.w290733 ha M hM w hw (fun j => ((i (.inr j) : ℕ) : ℤ))
    (fun n => ex ((∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) : ℂ)) (fun n => by
      generalize (∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) = x
      rw [ex, Complex.norm_exp]
      simp) c hc
  refine ⟨F, fun ζ => (h1 ζ).trans (tsum_congr fun n => ?_), h2⟩
  simp only [ex, ← Complex.exp_add]
  congr 1
  simp only [a, b, dotProduct, sub_eq_add_neg]
  push_cast
  ring

theorem w577959 {c : ℝ} (hc : 0 < c) {τ : w300491 g} (h : v354052 c τ) : w767388 c c⁻¹ (c * c) τ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1.1, fun a b => (h5 a b).trans (by norm_num), fun m => le_trans ?_ (h4 m),
    fun a => (τ a a).im, fun a => hc.trans_le (h2 a), fun a b => ?_, fun m => (h4 m).trans_eq ?_⟩
  · rw [mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (h2 a) (sq_nonneg _)) hc.le
  · rw [le_inv_mul_iff₀ hc]
    exact h3 a b
  · simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, mul_assoc]

theorem w973256 (d : w202744 g → ℂ) (τ : w300491 g) :
    w746031 (Matrix.of fun x y => d (x, y)) τ ↔ w646443 (w326220 d) (w018871 τ) := w584887 _ _

theorem w791192 (v : w662671 g ℤ) (τ : w300491 g) :
    w746031 (v.map (Int.cast : ℤ → ℂ)) τ ↔ w646443 (w326220 fun e => ((v e.1 e.2 : ℤ) : ℂ)) (w018871 τ) :=
  w584887 _ _

theorem w360779 (Q : w300491 g → Prop) (v : w662671 g ℤ) (p : w300491 g)
    (h : v930162 (fun d τ => Q τ ∧ w646443 (w326220 d) (w018871 τ)) (fun e => v e.1 e.2) p) :
    ∃ (τ : ℂ → w300491 g) (w : ℂ → w662671 g ℂ),
      w676963 τ ∧ w750543 (w536605 w) ∧ τ 0 = p ∧ w 0 = v.map (Int.cast : ℤ → ℂ) ∧ w890648 1 (w536605 w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, (τ t ∈ w499241 g ∧ Q (τ t)) ∧ w746031 (w t) (τ t) := by
  obtain ⟨τ, d, h1, h2, h3, h4, h5, w911673, h7⟩ := h
  have he : w536605 (fun t => Matrix.of fun x y => d t (x, y)) = d := rfl
  refine ⟨τ, fun t => Matrix.of fun x y => d t (x, y),
    ⟨fun q => h1 q.1 q.2, fun t ht => ⟨(h7 t ht).1, (h7 t ht).2.1⟩, h5⟩, ?_, h3, ?_, ?_,
    fun t ht => ⟨⟨⟨(h7 t ht).1, (h7 t ht).2.1⟩, (h7 t ht).2.2.1⟩,
      (w973256 (d t) (τ t)).2 (h7 t ht).2.2.2⟩⟩
  · rw [he]
    exact h2
  · ext x y
    exact congrFun h4 (x, y)
  · rw [he]
    intro j
    obtain ⟨H, hH, hz⟩ := w911673 (j 0) (j 1)
    refine ⟨H, hH, fun t ht => ?_⟩
    have : (fun i => d t (j i)) = ![d t (j 0), d t (j 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [this]
    exact hz t ht

theorem w856846 (ha : w787185) (M : ℕ) (hM : 0 < M) {K : ℕ} (w : Fin K → Fin g → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) {c : ℝ} (hc : 0 < c) (P : MvPolynomial (w529675 g M) ℂ) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (w745872 ζ) = MvPolynomial.eval (w814753 M (v918804 w ζ)) P) ∧
      ∀ q ∈ closure (w745872 '' {ζ | w135607 c (v918804 w ζ)}), AnalyticAt ℂ F q := by
  choose F h1 h2 using w552932 ha M hM w hw hc
  refine ⟨fun x => MvPolynomial.eval (fun j => F j x) P, fun ζ => ?_,
    fun q hq => w274650 F q (fun j => h2 j q hq) _⟩
  exact congrArg (fun x => MvPolynomial.eval x P) (funext fun j => h1 j ζ)

theorem w175165 (h0 : w239087) (hch : w831040) (ha : w787185) (M : ℕ) (hM : 0 < M) {α : Type} [Fintype α]
    (β : Type) [Fintype β] (P : α → MvPolynomial (w529675 g M) ℂ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (a : β → α → ℂ) (V : Set (w300491 g)),
      V = {τ ∈ w499241 g | ∀ k, ∑ i, a k i * MvPolynomial.eval (w814753 M τ) (P i) = 0} →
      ∀ (T : ℝ) (S : Finset (w300491 g)) (v : w300491 g → w662671 g ℤ), 1 ≤ T →
      (∀ p ∈ S, p ∈ V ∧ v354052 c p ∧ w746031 ((v p).map (Int.cast : ℤ → ℂ)) p ∧
        ∀ a b, |(v p a b : ℝ)| ≤ T) →
      C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → w300491 g) (w : ℂ → w662671 g ℂ),
        w676963 τ ∧ w750543 (w536605 w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ w890648 1 (w536605 w) ∧
          ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ w746031 (w t) (τ t) := by
  obtain ⟨C, hC⟩ := w965712 h0 hch β (fun i τ => MvPolynomial.eval (w814753 M τ) (P i)) hε (2 * M)
    (by omega) c⁻¹ hc (mul_pos hc hc)
    (fun K w hw i => w856846 ha M hM w hw (mul_pos hc hc) (P i))
  refine ⟨C, fun a V hV T S v hT hS hcard => ?_⟩
  have hV' : ∀ τ, τ ∈ V ↔ τ ∈ w499241 g ∧ ∀ k, ∑ i, a k i * MvPolynomial.eval (w814753 M τ) (P i) = 0 :=
    fun τ => by rw [hV]; rfl
  obtain ⟨p, hp, p', hp', hD⟩ := hC a T S (fun p e => v p e.1 e.2) hT
    (fun p hp => ⟨w577959 hc (hS p hp).2.1, ((hV' p).1 (hS p hp).1).2,
      (w791192 (v p) p).1 (hS p hp).2.2.1, fun e => (hS p hp).2.2.2 e.1 e.2⟩) hcard
  obtain ⟨τ, w, h1, h2, h3, h4, h5, w911673⟩ := w360779
    (fun τ => ∀ k, ∑ i, a k i * MvPolynomial.eval (w814753 M τ) (P i) = 0) (v p') p hD
  exact ⟨p, hp, p', hp', τ, w, h1, h2, h3, h4, h5, fun t ht => ⟨(hV' _).2 (w911673 t ht).1, (w911673 t ht).2⟩⟩

theorem w549177 (h0 : w239087) (hch : w831040) (ha : w787185) : w810138.w859593 := by
  intro g
  refine ⟨1, one_pos, fun M hM _ V c ε ⟨𝒯, w228200, hV⟩ hc hε => ?_⟩
  obtain ⟨n, P, hP⟩ := w553333 {Q : MvPolynomial (w529675 g M) ℂ |
    (fun τ => MvPolynomial.eval (w814753 M τ) Q) ∈ 𝒯}
  obtain ⟨C, hC⟩ := w175165 h0 hch ha M hM (Fin n) P hc hε
  refine ⟨C, hC (fun k i => if k = i then 1 else 0) V ?_⟩
  rw [hV]
  ext τ
  refine and_congr_right fun _ => ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hP]
  refine ⟨fun h Q hQ => h _ hQ, fun h f hf => ?_⟩
  obtain ⟨k, Q, -, -, rfl⟩ := w228200 hf
  exact h Q hf

end w810138.v028199
