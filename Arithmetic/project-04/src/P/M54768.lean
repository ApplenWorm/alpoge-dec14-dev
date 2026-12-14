import P.M33989
import P.M72690
set_option autoImplicit false

noncomputable section
namespace w258468.w046367.W
open MvPolynomial Set
open w803620 (w588642 w161820 w392597 ht)
open w740347.w196953.J (w707046)
open Fintype (card)
open w258468.W (w488775 E)
theorem w222762 {q s a : ℕ} (h : a ≤ E q s) : w488775 7 (q + 1 + 1 + 1 + 1) s (s * a * (2 * s + 1)) :=
  w488775.mul (w488775.mul w488775.v570375 (w488775.mono h (by omega))) (w488775.v639272 (w488775.mul w488775.v952775 w488775.v570375))
theorem w868153 (w361913 : w258468.W.w008321) (w059429 : w258468.W.w943397) (w170514 : w258468.w786402) (w267368 : w258468.w630782) (w676138 : w803620.w846000) (w824676 : w803620.w999701) (w102785 : w803620.w866873) (w107538 : w803620.w951829) (w840570 : w803620.w931621) : w258468.W.w009565 := by
  obtain ⟨c, cc, hc⟩ := w361913
  refine ⟨fun s => s * c s * (2 * s + 1), fun s => w488775.mono (w222762 (cc s)) (by norm_num), ?_⟩
  intro s k K _ _ _ _ fg σ _ _ z D w357546 _ _ _ M w618418 x l u x1 top _ rel w170323 w733006 m m0 w222759 O b J π ⟨pd, go⟩ un
  replace hc := hc s k K fg σ z D w357546
  beta_reduce
  generalize c s = a at hc ⊢
  have w656176 : ∀ {m m' w w' g g'}, w161820 D m w g → w161820 D m' w' g' → w161820 D (m + m') (fun O => w O * w' O) (g * g') := fun p q O d =>
    ((w840570 k K fg σ z D w357546 O d).2.2 _ _ _ (p O d)).2.1 _ _ _ (q O d)
  have gp : ∀ {m w g}, w161820 D m w g → ∀ n, w161820 D (m * n) (fun O => w O ^ n) (g ^ n) := fun p n => by
    induction n with
    | zero => exact fun O _ => ⟨0, fun _ => O.zero_mem, by simp⟩
    | succ n ih => simpa only [pow_succ, Nat.mul_succ] using w656176 ih p
  obtain ⟨g, w586492, w605533⟩ := w733006 m m0
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le w222759.le
  obtain ⟨g', w606692, w863533⟩ := w733006 m' (by omega)
  have ⟨w277002, w698452, v, i, w269440, _⟩ := pd
  have w726233 := (w102785 k K fg σ O v i w269440).1
  have pos : ∀ {a : K}, a ≠ 0 → 0 < O.valuation a := fun h => zero_lt_iff.2 ((map_ne_zero _).2 h)
  have w382937 : ∀ {w}, (∀ m g γ, w588642 D O m g γ ↔ O.valuation g ≤ γ * O.valuation w ^ m) → ∀ (q : K) n (u : σ → K), (∀ j, u j ∈ O) → O.valuation (q * w707046 D u ^ n) ≤ O.valuation (q * w ^ n) :=
    fun iff q n u hu => by
      have := (iff 1 (w707046 D u) 1).1 ⟨u, hu, by simp⟩
      rw [one_mul, pow_one] at this
      rw [map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul_right (pow_le_pow_left' this n) _
  have key : ∀ w ≠ (0 : K), (∀ m g γ, w588642 D O m g γ ↔ O.valuation g ≤ γ * O.valuation w ^ m) → (∀ i, x (J i) / x b ∈ O) → AlgebraicIndependent k (fun i => x (J i) / x b) →
      (∀ p ≠ (0 : MvPolynomial σ k), O.valuation π ^ (s * p.totalDegree) ≤ O.valuation (aeval (fun i => x (J i) / x b) p)) →
      w915440 D ((m + m') * (2 * s + 1)) O π ∨ O.valuation (π ^ (s * a * (2 * s + 1)) * x b ^ s * w ^ m) ≤ O.valuation g := fun w w579066 iff w983405 w465623 low => by
    refine (lt_or_ge (O.valuation g) _).imp_left fun lt j t' ht' => ?_
    rcases Nat.eq_zero_or_pos j with rfl | w271445
    · rw [pow_zero]
      exact w803620.w106561.1 ht' O w726233
    have le : ∀ l, O.valuation (x l) ≤ O.valuation (x b) := fun l => by
      rw [← div_le_one₀ (pos w277002), ← map_div₀]
      exact (O.valuation_le_one_iff _).2 (w698452 l)
    have hb : ht x O = O.valuation (x b) := le_antisymm (max_le (by obtain ⟨l, e⟩ := x1; simpa [e] using le l) (Finset.sup_le fun l _ => le l))
      ((Finset.le_sup (f := fun l => O.valuation (x l)) (Finset.mem_univ b)).trans (le_max_right _ _))
    have tm : (g * g' * u ^ (2 * s)) ^ j ∈ w392597 D ((m + m') * ((2 * s + 1) * j)) := w803620.w106561.2 fun U d => by
      have h : ht x U ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
      have := gp (w656176 (w656176 w605533 w863533) (gp w170323.2.2.1 (2 * s))) j U d
      beta_reduce at this
      rwa [← pow_add, ← two_mul, ← mul_pow, mul_inv_cancel₀ h, one_pow, one_pow, show (m + m' + (m + m') * (2 * s)) * j = (m + m') * ((2 * s + 1) * j) by ring] at this
    rw [mul_assoc] at ht' ⊢
    obtain ⟨p, p0, dp, hp⟩ := hc ((Fintype.card_le_of_injective J fun a a' e => w465623.injective (congrArg (x · / x b) e)).trans ((Fintype.card_fin M).trans_le w618418))
      _ x _ u b J w170323 w465623 _ (by positivity) t' ht' _ tm
    replace hp := hp O w726233.2
    rw [show ht (fun i => x (J i) / x b) O = 1 from max_eq_left (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (w983405 i)), one_pow, ← mul_div_assoc,
      map_div₀, div_le_one₀ (pos (pow_ne_zero _ (mul_ne_zero (mul_ne_zero w586492 w606692) (pow_ne_zero _ w170323.2.1)))), map_mul] at hp
    have a1 := ((pow_le_pow_right_of_le_one' un.2.1.le (Nat.mul_le_mul_left s dp)).trans (low p p0))
    have n := mul_ne_zero (mul_ne_zero (pow_ne_zero (s * a * (2 * s + 1)) un.1) (pow_ne_zero s w277002)) (pow_ne_zero m w579066)
    have a2 := un.2.2 (g / _) (by rwa [map_div₀, div_lt_one₀ (pos n)])
    rw [map_div₀, div_le_iff₀ (pos n)] at a2
    have a3 := (iff _ _ _).1 (w863533 O w726233)
    have w560602 := (iff _ _ _).1 (w170323.2.2.1 O w726233)
    refine (iff _ _ _).2 (le_of_mul_le_mul_left (((mul_le_mul_left a1 _).trans hp).trans ?_) (pow_pos (pos un.1) _))
    simp only [map_mul, map_pow, hb] at a2 a3 w560602 ⊢
    refine (pow_le_pow_left' (mul_le_mul' (mul_le_mul' a2 a3) (pow_le_pow_left' w560602 _)) j).trans_eq ?_
    simp only [← map_inv₀, ← map_pow, ← map_mul]
    refine congrArg O.valuation ?_
    rw [mul_pow (x b)⁻¹, inv_pow, show π * (π ^ (s * a * (2 * s + 1)) * x b ^ s * w ^ m) * (x b ^ s * w ^ m') * ((x b ^ (2 * s))⁻¹ * (w ^ (m + m')) ^ (2 * s)) =
      π * π ^ (s * a * (2 * s + 1)) * w ^ m * w ^ m' * (w ^ (m + m')) ^ (2 * s) * (x b ^ (2 * s) * (x b ^ (2 * s))⁻¹) by ring, mul_inv_cancel₀ (pow_ne_zero _ w277002)]
    ring
  generalize s * a * (2 * s + 1) = e at key ⊢
  by_cases w160708 : w351783 k O fun a => x (J a) / x b
  · obtain ⟨w579066, iff, low⟩ := w170514 k K fg σ z D w357546 O _ w726233.2 w160708
    have st : ∀ e m c g, w161820 D m (fun O => ht x O ^ c) g → O.valuation (π ^ e * x b ^ c * (w707046 D fun a => x (J a) / x b) ^ m) ≤ O.valuation g →
        ∃ g', w161820 D (m + 2 * e) (fun O => ht x O ^ (c + 4 * card σ * e)) g' ∧
          O.valuation (x b ^ (c + 4 * card σ * e) * (w707046 D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g' := fun e => by
      induction e with
      | zero => exact fun m c g p q => ⟨g, p, by simpa using q⟩
      | succ e ih =>
        intro m c g p q
        obtain ⟨g', p', q'⟩ := w267368 k K fg σ z D w357546 _ x O b J π m c e g x1 pd w160708 un p q
        rw [show m + 2 * (e + 1) = m + 2 + 2 * e by ring, show c + 4 * card σ * (e + 1) = c + 4 * card σ + 4 * card σ * e by ring]
        exact ih _ _ g' p' q'
    refine (key _ w579066 iff w160708.1 (let ⟨_, f, _⟩ := w160708.2; f.tb.1) fun p p0 =>
      (pow_le_pow_right_of_le_one' un.2.1.le (Nat.le_mul_of_pos_left _ (b.pos.trans_le w618418))).trans (low π un p p0)).imp_right fun h => ?_
    obtain ⟨G, p, q⟩ := st e m s g w605533 h
    exact ⟨0, Nat.zero_le _, fun _ => rfl, G, p, fun u hu => by rw [pow_zero, one_mul]; exact (w382937 iff _ _ u hu).trans q⟩
  obtain ⟨sub, i', w738747⟩ := go.resolve_left w160708
  obtain ⟨low, -, up⟩ := (w059429 k K fg σ z D w357546 _ x top s _ i' x1 rel sub).2 O π w738747 un
  have du := (w102785 k K fg σ O v i w269440).2.2.2.1 π un
  have iff := fun m g γ => (w840570 k K fg σ z D w357546 O w726233).2.1 _ i m g γ du (by rwa [Function.update_self])
  replace up := up _ (w102785 k K fg σ O _ i du).2.1
  generalize w707046 D (Function.update v i π) = w at iff up
  have w579066 : w ≠ 0 := by
    rintro rfl
    simpa using (iff _ _ _).1 (w840570 k K fg σ z D w357546 O w726233).1
  have w253539 : (w707046 D fun a => x (J a) / x b) ≠ 0 := (map_ne_zero O.valuation).1 ((pos (mul_ne_zero (pow_ne_zero s un.1) w579066)).trans_le up).ne'
  refine (key w w579066 iff (w102785 k K fg σ O _ i' w738747).2.1 w738747.1.1 low).imp_right fun h => ⟨_, le_rfl, fun q => (w160708 q).elim,
    g * ((x b ^ (2 * card σ) * w707046 D fun a => x (J a) / x b) ^ 2) ^ e, ?_, fun u hu => (w382937 iff _ _ u hu).trans ?_⟩
  · clear h key
    induction e with
    | zero => simpa using w605533
    | succ e ih =>
      rw [show m + 2 * (e + 1) = m + 2 * e + 2 by ring, show s + 4 * card σ * (e + 1) = s + 4 * card σ * e + 4 * card σ by ring, pow_succ _ e, ← mul_assoc g]
      exact (w069090.w672876 w676138 w824676 w107538 w840570 w357546 w277002 (y := fun a => x (J a) / x b) (u := fun a => x (J a) / x b) (i := i) (fun j => ⟨J j, rfl⟩) (fun j _ => ⟨J j, rfl⟩) w253539 ih).1
  · rw [show π ^ (e * (2 * s + 1)) * x b ^ (s + 4 * card σ * e) * w ^ (m + 2 * e) = π ^ e * x b ^ s * w ^ m * ((x b ^ (2 * card σ) * (π ^ s * w)) ^ 2) ^ e by ring,
      map_mul, map_mul _ g, map_pow _ _ e, map_pow _ _ e, map_pow _ _ 2, map_pow _ _ 2, map_mul _ (x b ^ _), map_mul _ (x b ^ _)]
    exact mul_le_mul' h (pow_le_pow_left' (pow_le_pow_left' (mul_le_mul_right up _) 2) e)
end w258468.w046367.W
