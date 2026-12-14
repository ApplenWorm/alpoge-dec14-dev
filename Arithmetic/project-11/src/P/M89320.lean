import P.M04338
import P.M45836
import P.M86219

noncomputable section
namespace w403962.w820376.w057328
open w439130 w439130.V w357961 w357961.w560388.w846893 MvPolynomial NumberField Module
open w439130.v896959 (w168457 w627752)
open w439130.V.v801307 w439130.V.v801307.w739217 w439130.V.v801307.w715458
open w439130.V.w618655
open Fintype (card)

private theorem w486352 {σ F : Type} [Field F] [NumberField F] {κ : ℕ} {R R' : ℝ}
    {y : σ → 𝓞 F} (h : w487073.v801307.w655542 κ R y) (hR : R ≤ R') :
        w487073.v801307.w655542 κ R' y := by
  obtain ⟨H, h0, hh, hc, he⟩ := h
  exact ⟨H, h0, hh, fun a => (hc a).trans hR, he⟩

set_option maxHeartbeats 700000 in
theorem w554575 (w392772 : w487073.v801307.w911012) {G : ℕ → ℕ}
    (hG : ∀ b, b < G b) (wide : w225078 G) (algebra : w003258.w615660 G)
    (short : w003258.w854760 G)
    (bound : w003258.w709533 G) {γ α β σ : Type} [Fintype α] [Fintype β]
    [Finite σ] [DecidableEq σ] (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {n k d a a' κ E g w915899 W₀ w369169 T A K₁ k' : ℕ} {Γ : ℕ → ℕ} {r r₁ ρ : ℝ}
    [Fintype (w003258.w067918.w209972 σ κ)] (hn : 0 < n) (hg1 : 1 ≤ g)
    (w931121 : a + E ≤ g) (hκ : κ ≤ g)
    (hden : v992012 g den) (hnum : ∀ l, v992012 g (num l)) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (w227885 : r ≤ r₁) (w177481 : (short d (w003258.w067918.w209972 σ κ)).choose ≤ w915899)
    (w783065 : W₀ = κ * k + w915899 + 2)
    (w773064 : w369169 = G g * (k + 1) + 2 * d) (hT : T = k + a * k + (d + 1 + E) * w369169 + 2 * W₀)
    (hA : A = (algebra d g n k a a' κ E hn).choose * T + 1 + a' * W₀ + d * a' * W₀)
    (hΓ : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j)
    (hK₁ : K₁ = k + d * (2 * w369169 + W₀ +
      Fintype.card (w003258.w067918.w209972 σ κ) * W₀ +
      (Fintype.card (w003258.w067918.w209972 σ κ)).factorial))
    (hk' : G (d + g + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j) + k + 2 + T +
      ∑ j ∈ Finset.range d, Γ j + G (g + 1) + K₁ ≤ k') (w660213 : 0 < k')
    (w401770 : 0 < ρ) (w653026 : ρ ≤ 1) (w749410 : ρ ≤ r / (4 * (w915899 + 1)))
    (w499485 : ρ ≤ 1 / (8 * E * d ^ 2 + 1))
    (w821099 : ρ ≤ (wide d
      (w487073.v801307.w195809 α β (w003258.w067918.w209972 σ κ))
      (β ⊕ Bool ⊕ (w003258.w067918.w209972 σ κ) ×
          (w003258.w067918.w209972 σ κ)) n (d + 1) k' hn w660213).choose /
      (G (g + 1) + 1)) :
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
      w487073.v801307.w980936 den num k ρ J c z τ M → 0 ≤ γ' →
      (d * γ' + 1) * J ≤ a * w439130.v023688 (Algebra.norm ℤ (z (.inl u))) →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∀ s : 𝓞 F →+* WittVector p (w080701.w702044 p),
        w759676.w128597 p _ n (β := β) (w487073.v801307.specialize (s ∘ c) den) ≠ 0 →
        w487073.v801307.w363468 p _ n (w487073.v801307.specialize (s ∘ c) den)
            (fun l => w487073.v801307.specialize (s ∘ c) (num l)) e u τ γ' a
          a' κ E k) →
      w487073.v801307.w655542 κ (r₁ * J) fun i => z (.inl (e i)) := by
  intro F _ _ hd J γ' c z τ M w167635 hγ' hu hK
  have := Fintype.ofFinite σ
  have w727006 := w487073.v801307.w692435
  obtain ⟨w958743, hN₀⟩ := bound γ α den g hden
  have hbq :=
      fun q => bound γ (w487073.v801307.w195809 α β
          (w003258.w067918.w209972 σ κ))
    (w824710 den num e u a E Subtype.val q) (g + 1)
    (w003258.w067918.w595856 den num e u Subtype.val hg1 w931121 hκ
        (fun b => b.2) hden hnum q)
  obtain ⟨-, hc₀⟩ := (algebra d g n k a a' κ E hn).choose_spec
  generalize (algebra d g n k a a' κ E hn).choose = c₀ at hA hc₀
  obtain ⟨-, hC⟩ := (short d (w003258.w067918.w209972 σ κ)).choose_spec
  generalize (short d (w003258.w067918.w209972 σ κ)).choose = w779472 at w177481 hC
  obtain ⟨w846097, w193087⟩ :=
    (wide d (w487073.v801307.w195809 α β (w003258.w067918.w209972 σ κ))
      (β ⊕ Bool ⊕ (w003258.w067918.w209972 σ κ) ×
          (w003258.w067918.w209972 σ κ)) n (d + 1) k' hn w660213).choose_spec
  generalize (wide d (w487073.v801307.w195809 α β (w003258.w067918.w209972 σ κ))
    (β ⊕ Bool ⊕ (w003258.w067918.w209972 σ κ) ×
        (w003258.w067918.w209972 σ κ)) n (d + 1) k' hn w660213).choose = ρ'
    at w821099 w846097 w193087
  classical
  have w953708 : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le w846097) (by positivity)
  generalize hN₂ : G (g + 1) = N₂ at hbq hk' w821099
  have hgk : g + 1 ≤ k' := by have := hG (g + 1); omega
  set m := Fintype.card (w003258.w067918.w209972 σ κ) with hm
  by_contra w864593
  have w970660 : 1 ≤ w627752 F := (w727006 F).1
  have w298106 : 1 ≤ ρ * J := w970660.trans w167635.discr
  have w632629 : 0 < J := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h w401770.le
    linarith
  have w224490 : ρ * J ≤ J := mul_le_of_le_one_left w632629.le w653026
  have hJ1 : 1 ≤ J := w298106.trans w224490
  have w036293 : w627752 F ≤ J := w167635.discr.trans w224490
  have w365541 : ¬ w487073.v801307.w655542 κ (r * J) fun i => z (.inl (e i)) := fun h =>
    w864593 (w486352 h (mul_le_mul_of_nonneg_right w227885 w632629.le))
  have w110546 : 1 ≤ d := by
    have : 0 < finrank ℚ F := Module.finrank_pos
    omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast w110546
  have w168132 : k ≤ k' := by omega
  have w697104 : (2 : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 ≤ k')
  have w579332 : ∀ l, w168457 (z l) ≤ k * J := fun l =>
    (w167635.size l).1.trans (mul_le_mul_of_nonneg_right (w167635.size l).2 w632629.le)
  have w551961 : ∀ l, 0 ≤ τ l := fun l => le_of_mul_le_mul_right
    (by rw [zero_mul]; exact (w779849 w727006 (z l)).trans (w167635.size l).1) w632629
  set D : 𝓞 F := w002467 c (z ∘ Sum.inl) den with hD
  have w313210 : eval (z ∘ Sum.inl) (w487073.v801307.specialize c den) = D := w133095 c _ den
  have hD0 : D ≠ 0 := w167635.w330723
  have w428043 : w168457 D ≤ G g * ((k + 1) * J) :=
    have w492424 : (0 : ℝ) ≤ k * J := by positivity
    (hN₀ F c ((k + 1) * J) (by linarith) (fun j => by have := w167635.small j; linarith)).2
      (z ∘ Sum.inl) (fun l => by have := w579332 (.inl l); simp only [Function.comp]; linarith)
  obtain ⟨ζ, w396909, w860525, w345378⟩ := w003258.w067918.w853522 w392772 D hD0
  rw [hd] at w860525 w345378
  set w123711 : 𝓞 F := ζ * D with w405861
  have w080215 : w123711 ≠ 0 := mul_ne_zero w396909 hD0
  set U : 𝓞 F := z (.inl u) ^ a * w123711 ^ E with hU
  set y : (w003258.w067918.w209972 σ κ) → 𝓞 F :=
    fun b => eval (fun s => z (.inl (e s))) (monomial b.1 1) with hy
  have w260282 : ∀ b, w168457 (y b) ≤ κ * k * J := fun b => by
    have := w238956 w727006 b.1 (fun s => z (.inl (e s))) (k * J) (fun s => w579332 _)
    rw [b.2] at this
    linarith
  obtain ⟨w, hw1, w642201, w674641⟩ := w003258.w067918.w512350
      (r * J + κ * k * J + w915899 * w627752 F) (by positivity)
  have w144644 : (w915899 : ℝ) * w627752 F ≤ r * J / 4 := by
    have h1 : (w915899 : ℝ) * w627752 F ≤ w915899 * (ρ * J) :=
      mul_le_mul_of_nonneg_left w167635.discr (Nat.cast_nonneg _)
    have h2 : ρ * (4 * (w915899 + 1)) ≤ r := (le_div_iff₀ (by positivity)).mp w749410
    have h3 := mul_le_mul_of_nonneg_right h2 w632629.le
    have h4 : 0 ≤ ρ * J := by positivity
    linarith
  have hind : ∀ cc : (w003258.w067918.w209972 σ κ) → 𝓞 F, (∀ i, w168457 (cc i) ≤ r * J)
      →
      ∑ i, cc i * y i = 0 → cc = 0 :=
    fun cc hc hs => w710942 w727006 κ (r * J) (by positivity) _ w365541 cc hc hs
  obtain ⟨t, v, w557112, w240261⟩ := hC F hd y w (r * J) (κ * k * J) (by positivity) w260282
    (by linarith [mul_le_mul_of_nonneg_right w177481 (by linarith : (0 : ℝ) ≤ w627752 F)]) hind
  set mm : (w003258.w067918.w209972 σ κ) →
      (w003258.w067918.w209972 σ κ) → 𝓞 F :=
    fun b i => t b * y i + (w : 𝓞 F) * v b i with w921261
  have w539626 : w168457 (w : 𝓞 F) = Real.log w := by
    have := w337652 w727006 (F := F) (w : ℤ)
    rw [Int.cast_natCast] at this
    rw [this, w439130.v023688]
    push_cast
    rw [abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hw1)]
  have hmm : ∀ b i, w168457 (mm b i) ≤ Real.log w - r * J / 4 := fun b i => by
    have h1 := (w240261 b i).1
    have h2 : w779472 * w627752 F ≤ w915899 * w627752 F := mul_le_mul_of_nonneg_right w177481 (by linarith)
    change w168457 (t b * y i + (w : 𝓞 F) * v b i) ≤ _
    linarith
  have w592986 : (W₀ : ℝ) = κ * k + w915899 + 2 := by rw [w783065]; push_cast; ring
  have w410617 : r * J + κ * k * J + w915899 * J + J ≤ W₀ * J := by
    rw [w592986]
    have := mul_le_of_le_one_left w632629.le hr1
    linarith
  have w413845 : (w915899 : ℝ) * w627752 F ≤ w915899 * J := mul_le_mul_of_nonneg_left w036293 (Nat.cast_nonneg _)
  have w595197 : Real.log w ≤ W₀ * J := by linarith
  have w888521 : r * J ≤ Real.log w := by
    have : 0 ≤ κ * k * J + w915899 * w627752 F := by positivity
    linarith
  have w952661 : (w369169 : ℝ) = G g * (k + 1) + 2 * d := by rw [w773064]; push_cast; ring
  have w758293 : w168457 D ≤ w369169 * J := by
    have : (0 : ℝ) ≤ 2 * d * J := by positivity
    rw [w952661]
    linarith
  have w269491 : w168457 w123711 ≤ w369169 * J := by
    have : w168457 D + 2 * d * w627752 F ≤ w369169 * J := by
      rw [w952661]
      linarith [mul_le_mul_of_nonneg_left w036293 (by positivity : (0 : ℝ) ≤ 2 * d)]
    linarith
  have w355561 : w168457 ζ ≤ d * w369169 * J := by
    have h1 := w915451 w727006 ζ D hD0
    rw [hd] at h1
    have h2 : ((d : ℝ) - 1) * w168457 D ≤ ((d : ℝ) - 1) * (w369169 * J) :=
      mul_le_mul_of_nonneg_left w758293 (by linarith)
    linarith
  have w600352 : w168457 U ≤ a * k * J + E * w369169 * J := by
    have h1 := w137327 w727006 (z (.inl u) ^ a) (w123711 ^ E)
    have h2 := w200685 w727006 (z (.inl u)) a
    have h3 := w200685 w727006 w123711 E
    have h4 : (a : ℝ) * w168457 (z (.inl u)) ≤ a * (k * J) :=
      mul_le_mul_of_nonneg_left (w579332 _) (by positivity)
    have h5 : (E : ℝ) * w168457 w123711 ≤ E * (w369169 * J) := mul_le_mul_of_nonneg_left w269491 (by positivity)
    linarith
  have w804688 : ∀ b i, w168457 (mm b i) ≤ W₀ * J := fun b i => by
    have := hmm b i
    linarith [mul_nonneg hr0.le w632629.le]
  have hTR : (T : ℝ) = k + a * k + (d + 1 + E) * w369169 + 2 * W₀ := by rw [hT]; push_cast; ring
  have w697923 : (T : ℝ) * J = k * J + a * k * J + (d + 1 + E) * w369169 * J + 2 * W₀ * J := by
    rw [hTR]; ring
  have hnn : 0 ≤ k * J ∧ 0 ≤ a * k * J ∧ 0 ≤ w369169 * J ∧ 0 ≤ d * w369169 * J ∧ 0 ≤ E * w369169 * J ∧
      0 ≤ W₀ * J :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩
  set w594299 := w575590 z ζ w123711 U (w : 𝓞 F) t v y with hzx
  have w016997 : ∀ x, w168457 (w594299 (.inr x)) ≤ T * J := by
    rintro (j | b | ⟨b, i, _ | _⟩)
    · fin_cases j
      · change w168457 ζ ≤ T * J
        linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
      · change w168457 w123711 ≤ T * J
        linarith [hnn.1, hnn.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
      · change w168457 U ≤ T * J
        linarith [hnn.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.2]
      · change w168457 (w : 𝓞 F) ≤ T * J
        rw [w539626]
        linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
    · change w168457 (t b) ≤ T * J
      have := (w240261 b b).2.1
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1]
    · change w168457 (v b i) ≤ T * J
      have := (w240261 b i).2.2
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1]
    · change w168457 (mm b i) ≤ T * J
      have := w804688 b i
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
  set w796490 : w487073.v801307.w195809 α β (w003258.w067918.w209972 σ κ) → ℝ :=
    Sum.elim τ (fun x => w168457 (w594299 (.inr x)) / J) with w040810
  have w351924 : w796490 (.inr (.inl 3)) = Real.log w / J := by
    change w168457 (w : 𝓞 F) / J = _
    rw [w539626]
  have w613162 : w796490 (.inr (.inl 1)) = w168457 w123711 / J := rfl
  have w602379 : (k : ℝ) ≤ T := by exact_mod_cast (by rw [hT]; omega : k ≤ T)
  have w678500 : ∀ l, 0 ≤ w796490 l ∧ w796490 l ≤ T := by
    rintro (l | x)
    · exact ⟨w551961 l, (w167635.size l).2.trans w602379⟩
    · exact ⟨div_nonneg (w779849 w727006 _) w632629.le, (div_le_iff₀ w632629).mpr (w016997 x)⟩
  set rr :=
      fun q : β ⊕ Bool ⊕ (w003258.w067918.w209972 σ κ) ×
          (w003258.w067918.w209972 σ κ) =>
    w487073.v801307.specialize c (w824710 den num e u a E Subtype.val q) with w227885
  have w881007 : ∀ l, eval (z ∘ Sum.inl) (w487073.v801307.specialize c den) * z (.inr l) =
      eval (z ∘ Sum.inl) (w487073.v801307.specialize c (num l)) :=
    fun l => by rw [w133095, w133095]; exact w167635.rel l
  have w192203 : ∀ q, (rr q).totalDegree ≤ k' ∧ (∀ a₀, w168457 ((rr q).coeff a₀) ≤ ρ' * J) ∧
      eval w594299 (rr q) = 0 := by
    intro q
    refine ⟨((hbq q).1 (𝓞 F) c).trans hgk, fun a₀ => ?_, ?_⟩
    · have hb := ((hbq q).2 F c (ρ * J) w298106 (fun j => w167635.small j)).1 a₀
      have h2 : ρ * (N₂ + 1) ≤ ρ' := (le_div_iff₀ (by positivity)).mp w821099
      have h3 := mul_le_mul_of_nonneg_right h2 w632629.le
      linarith
    · have := w621375 (w487073.v801307.specialize c den)
        (fun l => w487073.v801307.specialize c (num l)) e u a E
        Subtype.val z ζ (w : 𝓞 F) t v w881007 q
      rw [w313210] at this
      change eval w594299 (w487073.v801307.specialize c (w824710 den num e u a E Subtype.val q)) = 0
      rw [w878584]
      exact this
  set P : 𝓞 F := w123711 * D * (w : 𝓞 F) * (Matrix.of mm).det with hP
  have w226332 : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ d := by
    have h := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 F) (w : ℤ)
    rw [RingOfIntegers.rank F, hd] at h
    rw [← h]
    congr 1
    simp
  have hw0 : (w : 𝓞 F) ≠ 0 := by
    intro h
    have := w226332
    rw [h, Algebra.norm_zero] at this
    exact (pow_ne_zero d (by exact_mod_cast (by omega : w ≠ 0) : (w : ℤ) ≠ 0)) this.symm
  have hP0 : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero w080215 hD0) hw0) w557112
  set M' : ℤ := M * Algebra.norm ℤ P with hM'
  have w759163 : M' ≠ 0 := mul_ne_zero w167635.modulus.1 (Algebra.norm_ne_zero_iff.mpr hP0)
  have w951294 : w439130.v023688 M' ≤ k' * J := by
    have h1 := w291279 M (Algebra.norm ℤ P)
    have h2 := w047811 w727006 P
    rw [hd] at h2
    have h3 := w137327 w727006 (w123711 * D * (w : 𝓞 F)) (Matrix.of mm).det
    have h4 := w137327 w727006 (w123711 * D) (w : 𝓞 F)
    have h5 := w137327 w727006 w123711 D
    have w911673 := w177862 w727006 (Matrix.of mm) (W₀ * J) (by positivity) (fun b i => w804688 b i)
    rw [← hm] at w911673
    have h7 : w168457 P ≤ 2 * w369169 * J + W₀ * J + m * (W₀ * J) + m.factorial := by
      rw [w539626] at h4
      simp only [hP]
      linarith
    have w376869 : (m.factorial : ℝ) ≤ m.factorial * J := le_mul_of_one_le_right (by positivity) hJ1
    have w004267 : (d : ℝ) * w168457 P ≤ d * (2 * w369169 * J + W₀ * J + m * (W₀ * J) + m.factorial * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have w754179 : (K₁ : ℝ) * J ≤ k' * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K₁ ≤ k')) w632629.le
    have w206190 : (K₁ : ℝ) * J =
        k * J + d * (2 * w369169 * J + W₀ * J + m * (W₀ * J) + m.factorial * J) := by
      rw [hK₁]; push_cast; ring
    have h12 := w167635.modulus.2
    linarith
  set s : ℝ := Real.log w / J - r / 4 with hs
  have w249494 : Real.log w / J ≤ W₀ := (div_le_iff₀ w632629).mpr w595197
  have w841415 : r ≤ Real.log w / J := (le_div_iff₀ w632629).mpr w888521
  set w335218 : ℕ → ℝ := fun j => if j = 0 then d * (γ' + E * w796490 (.inr (.inl 1))) else
    c₀ * T + ∑ i ∈ Finset.range j, ((a' + Γ i) * s + Γ i * (d - 1) * w796490 (.inr (.inl 3)))
    with w083891
  have w220495 : ∀ i, 0 ≤ (a' + Γ i) * s + Γ i * (d - 1) * w796490 (.inr (.inl 3)) := fun i => by
    rw [w351924]
    have : 0 ≤ s := by rw [hs]; linarith
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  have w309070 : ∀ j < d + 1, (fun j => if j = 0 then 1 else Γ (j - 1)) j ≤ k' ∧ 0 ≤ w335218 j ∧
      w335218 j + 1 / k' ≤ (fun j => if j = 0 then 1 else Γ (j - 1)) j *
        (w439130.v023688 (Algebra.norm ℤ (w594299 ((fun j => (Sum.inr (Sum.inl (if j = 0 then 2 else 3)) :
          w487073.v801307.w195809 α β (w003258.w067918.w209972 σ κ))) j))) /
              J) := by
    intro j hj
    rcases j with _ | j
    · have w736210 : 0 ≤ w168457 w123711 / J := div_nonneg (w779849 w727006 _) w632629.le
      have w515105 : w594299 (.inr (.inl 2)) = U := rfl
      have hB : 0 ≤ (d : ℝ) * (γ' + E * (w168457 w123711 / J)) := by positivity
      suffices hA' : (d : ℝ) * (γ' + E * (w168457 w123711 / J)) + 1 / k' ≤ w439130.v023688 (Algebra.norm ℤ U) / J by
        refine ⟨by simp; omega, by simpa [w083891, w613162] using hB, by simpa [w083891, w613162, w515105] using hA'⟩
      have w272783 : Algebra.norm ℤ (z (.inl u)) ≠ 0 := by
        intro h
        rw [h] at hu
        simp only [w439130.v023688, Int.cast_zero, abs_zero, max_eq_left zero_le_one, Real.log_one,
          mul_zero] at hu
        have : 0 < (d * γ' + 1) * J := by positivity
        linarith
      have w130061 : Algebra.norm ℤ w123711 ≠ 0 := Algebra.norm_ne_zero_iff.mpr w080215
      have w679236 : w439130.v023688 (Algebra.norm ℤ U) =
          a * w439130.v023688 (Algebra.norm ℤ (z (.inl u))) + E * w439130.v023688 (Algebra.norm ℤ w123711) := by
        rw [hU, map_mul, map_pow, map_pow, w676886 (pow_ne_zero _ w272783) (pow_ne_zero _ w130061),
          w956097 w272783, w956097 w130061]
      rw [w679236, le_div_iff₀ w632629]
      have w036682 : ((d : ℝ) * (γ' + E * (w168457 w123711 / J)) + 1 / k') * J =
          d * γ' * J + d * E * w168457 w123711 + J / k' := by
        field_simp
      rw [w036682]
      have h1 : (d : ℝ) * E * w168457 w123711 ≤ d * E * (w168457 D + 2 * d * w627752 F) :=
        mul_le_mul_of_nonneg_left w860525 (by positivity)
      have h2 : (E : ℝ) * (d * (w168457 D - 2 * d * w627752 F)) ≤ E * w439130.v023688 (Algebra.norm ℤ w123711) :=
        mul_le_mul_of_nonneg_left w345378 (by positivity)
      have h3 : (d : ℝ) ^ 2 * E * w627752 F ≤ d ^ 2 * E * (ρ * J) :=
        mul_le_mul_of_nonneg_left w167635.discr (by positivity)
      have h4 : ρ * (8 * E * d ^ 2 + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp w499485
      have h5 : 8 * E * (d : ℝ) ^ 2 * ρ * J ≤ J := by
        have := mul_le_mul_of_nonneg_right h4 w632629.le
        linarith [mul_nonneg w401770.le w632629.le]
      have w911673 : J / k' ≤ J / 2 := div_le_div_of_nonneg_left w632629.le (by norm_num) w697104
      linarith
    · have w080892 : j < d := by omega
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, w083891]
      have w462811 : Γ j ≤ ∑ i ∈ Finset.range d, Γ i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr w080892)
      refine ⟨by omega, by
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range (j + 1)) => w220495 i
        have : 0 ≤ (c₀ : ℝ) * T := by positivity
        linarith, ?_⟩
      change _ ≤ (Γ j : ℝ) * (w439130.v023688 (Algebra.norm ℤ (w : 𝓞 F)) / J)
      have w383388 : w439130.v023688 (Algebra.norm ℤ (w : 𝓞 F)) = d * Real.log w := by
        rw [w226332, w956097 (by exact_mod_cast (by omega : w ≠ 0)), w439130.v023688]
        push_cast
        rw [abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hw1)]
      rw [w383388, Finset.sum_range_succ, w351924]
      simp only [w351924] at w220495
      have hsum : ∑ i ∈ Finset.range j, ((a' + Γ i) * s + Γ i * (d - 1) * (Real.log w / J)) ≤
          j * ((a' : ℝ) * W₀) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) := by
        refine (Finset.sum_le_sum (g := fun i => (a' : ℝ) * W₀ + W₀ * d * Γ i)
          fun i _ => ?_).trans_eq (by rw [Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum])
        have h1 : ((a' : ℝ) + Γ i) * s ≤ (a' + Γ i) * W₀ :=
          mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (by positivity)
        have h2 : (Γ i : ℝ) * (d - 1) * (Real.log w / J) ≤ Γ i * (d - 1) * W₀ :=
          mul_le_mul_of_nonneg_left w249494 (mul_nonneg (by positivity) (by linarith))
        linarith
      have hG' := hΓ j
      have w180920 : (A : ℝ) = c₀ * T + 1 + a' * W₀ + d * a' * W₀ := by rw [hA]; push_cast; ring
      rw [w180920] at hG'
      have h3 : (j : ℝ) * (a' * W₀) ≤ d * (a' * W₀) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast w080892.le) (by positivity)
      have h4 : (a' : ℝ) * s ≤ a' * W₀ :=
        mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (by positivity)
      have h5 : 1 / (k' : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have w904030 : (Γ j : ℝ) * s = Γ j * (Real.log w / J) - r / 4 * Γ j := by rw [hs]; ring
      have w911673 : (Γ j : ℝ) * (d * Real.log w / J) = Γ j * d * (Real.log w / J) := by ring
      linarith only [hsum, hG', h3, h4, h5, w904030, w911673]
  obtain ⟨p, hp, w776740, w729626, hkp, hnorm, w307406⟩ := w193087 F hd J w594299 rr
    (fun j => .inr (.inl (if j = 0 then 2 else 3))) (fun j => if j = 0 then 1 else Γ (j - 1)) w796490
    w335218 M' (w167635.discr.trans (mul_le_mul_of_nonneg_right (w821099.trans (div_le_self w953708.le
      (by linarith [(Nat.cast_nonneg N₂ : (0 : ℝ) ≤ N₂)]))) w632629.le))
    (by
      rintro (l | x)
      · exact ⟨(w167635.size l).1, (w167635.size l).2.trans (by exact_mod_cast w168132)⟩
      · refine ⟨le_of_eq (by simp only [w040810, Sum.elim_inr]; field_simp), ?_⟩
        exact (w678500 (.inr x)).2.trans (by exact_mod_cast (by omega : T ≤ k')))
    w192203 w309070 w759163 w951294
  have := hp
  have w003307 : ∀ i, WittVector.constantCoeff (w776740 i P) ≠ 0 := by
    intro i h
    apply w729626
    have h1 : WittVector.constantCoeff (∏ j, w776740 j P) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h
    rw [hnorm P, map_intCast] at h1
    exact dvd_mul_of_dvd_right ((CharP.intCast_eq_zero_iff (w080701.w702044 p) p _).mp h1) M
  have hcc : ∀ i, WittVector.constantCoeff (w776740 i D) ≠ 0 := fun i => by
    have := w003307 i
    rw [hP, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at this
    exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul this))
  have heval : ∀ i, eval
      (fun l => w776740 i (z (.inl l))) (w487073.v801307.specialize (w776740 i ∘ c) den) = w776740 i D :=
    fun i => by
      rw [w133095, hD, w377777]
      rfl
  have w594804 : ∀ i, w759676.w128597 p (w080701.w702044 p) n (β := β)
      (w487073.v801307.specialize (w776740 i ∘ c) den) ≠ 0 := by
    intro i h0
    have h1 := w834034 (K := w080701.w702044 p) (S := w080701.w702044 p) hn
      (w487073.v801307.specialize (w776740 i ∘ c) den) (fun l => w776740 i (z l))
    rw [h0, map_zero] at h1
    have h2 : w759676.w092630 p (w080701.w702044 p) ((fun l => w776740 i (z l)) ∘ Sum.inl)
        (w487073.v801307.specialize (w776740 i ∘ c) den) = w776740 i D := by
      rw [← heval i]
      simp only [w759676.w092630, coe_eval₂Hom, Algebra.algebraMap_self, WittVector.map_id]
      rfl
    rw [h2] at h1
    exact hcc i (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h1.symm)
  have w901158 := w307406
  have w990265 : (fun q : (β ⊕ Bool ⊕ (w003258.w067918.w209972 σ κ) ×
      (w003258.w067918.w209972 σ κ)) × Fin d =>
      eval₂ ((WittVector.map C).comp (w776740 q.2))
        (fun l => w317477 p (fun _ : w487073.v801307.w195809 α β
            (w003258.w067918.w209972 σ κ) × Fin d => n)
          (w080701.w702044 p) (l, q.2)) (rr q.1)) =
      fun q => eval₂ (WittVector.map C)
        (fun l => w317477 p (fun _ : w487073.v801307.w195809 α β
            (w003258.w067918.w209972 σ κ) × Fin d => n)
          (w080701.w702044 p) (l, q.2))
        (w487073.v801307.w101214 (w487073.v801307.specialize (w776740 q.2 ∘ c) den)
            (fun l => w487073.v801307.specialize (w776740 q.2 ∘ c) (num l))
          e u a E Subtype.val q.1) := by
    funext q
    rw [← eval₂_map, w227885, w420577, w878584]
  rw [w990265] at w901158
  obtain ⟨i, hi⟩ := hc₀ Γ k'
      (by omega) p (w080701.w702044 p) α β σ (w003258.w067918.w209972 σ κ)
    (fun i => w487073.v801307.specialize (w776740 i ∘ c) den)
        (fun i l => w487073.v801307.specialize (w776740 i ∘ c) (num l)) e u
    Subtype.val w796490 γ' T s w335218 (fun i => w958743 _ _) Subtype.val_injective
    (fun b hb => ⟨⟨b, hb⟩, rfl⟩) w678500
    (fun b i => by
      change w168457 (mm b i) / J ≤ s
      rw [div_le_iff₀ w632629, hs, sub_mul, div_mul_cancel₀ _ w632629.ne']
      linarith [hmm b i])
    (fun i => hK p (by omega) (fun h => w729626 (dvd_mul_of_dvd_left h _)) (w776740 i) (w594804 i))
    (le_of_eq (by rw [w083891]; simp))
    (fun j hj => le_of_eq (by rw [w083891]; simp))
    (fun q => w776740 q.2 (w594299 q.1)) w901158
  have hdet' : (Matrix.of fun b j => w776740 i (w594299 (.inr (.inr (.inr (b, j, true)))))).det =
      w776740 i (Matrix.of mm).det := by
    rw [RingHom.map_det]
    rfl
  have w728137 : w776740 i w123711 * eval
      (fun l => w776740 i (z (.inl l))) (w487073.v801307.specialize (w776740 i ∘ c) den) *
      w776740 i (w : 𝓞 F) * (Matrix.of fun b j => w776740 i (w594299 (.inr (.inr (.inr (b, j, true)))))).det =
      w776740 i P := by
    rw [heval, hdet', hP]
    simp only [map_mul]
  exact w003307 i (by rw [← w728137]; exact hi)

end w403962.w820376.w057328
