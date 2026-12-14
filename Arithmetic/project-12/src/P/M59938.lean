module

public import P.M20778
public import P.M16933
import P.M98293
import P.M77172

@[expose] public section

open Finset Filter Topology

namespace w357961

open w080086

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {X Y : Λ → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def v412880.w407020 {P : Type} (F : v412880 P) (x : (∀ v, X v) → ℚ) (y : Λ → P) (s H c : ℝ) : Prop :=
  ∃ᶠ l : ℕ in atTop, ∀ θ : ℝ, ∃ (D : (∀ v, Fin l → X v) → ℚ) (Z : (∀ v, Fin l → X v) → ℤ),
    (∀ z, |θ * w857491 l x z - D z - Z z| ≤ Real.exp (-c * l)) ∧ (∀ z, |(D z : ℝ)| ≤ Real.exp (H * l)) ∧
      F.val (w156992 D y) ≤ s * l

private theorem w141764 (Q : Type) [DecidableEq Q] (l : ℕ) : w857491 l (w412903 Q) = w412903 (Fin l → Q) := by
  funext z
  simp only [w857491, w412903, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff]
  exact if_congr forall_comm rfl rfl

private theorem w212153 (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q],
    q₀ ≤ Fintype.card Q → ∀ F : Flat, F.w078039 → ∀ s : ℝ,
      F.w623087 (w412903 Q) w246940 (1 / 2) (1 / (Fintype.card Q : ℝ) ^ 6) ((Fintype.card Q : ℝ) ^ K) s →
      8 * ((4 - ε) * Real.log (Fintype.card Q)) ≤ s := by
  obtain ⟨q₀, hq₀⟩ := w296995 K ε hε
  refine ⟨q₀, fun Q _ _ hQ F hF s ⟨D, Z, h1, h2, h3⟩ => ?_⟩
  obtain ⟨G, hG, w245098⟩ := F.w424372 (fun p => !₂[0, -3] + (8 : ℝ) • p) (c := 8) (by norm_num) fun p q => by
    rw [dist_add_left, dist_smul₀]
    norm_num
  have hpos : (fun p : v297605 => !₂[0, -3] + (8 : ℝ) • p) ∘ w339124 = w246940 := funext fun l => by
    ext i
    by_cases hi : i = l.1 <;> cases hl : l.2 <;> simp [w339124, w246940, hi, hl]
  have w107972 := hG (w156992 D w339124)
  rw [v412880.w772218, hpos] at w107972
  have := hq₀ Q hQ G (w245098 _ hF) D Z (fun z => by simpa only [one_div_mul_eq_div] using h1 z) h2
  linarith

private theorem w908234 (F : Flat) (pos : Λ → v297605) (e : w651222 → Λ) {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ} (hb : Integral b) {B s H c η acc : ℝ} {l J : ℕ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hη : 0 ≤ η) (w513829 : (J : ℝ) ≤ Real.exp (η * l))
    (h : w186463 (1 / 2) acc J (w857491 l (push e (w412903 Q))) (w857491 l (w595371 x b)))
    (ha : ∀ θ, F.w623087 (w857491 l x) pos θ (Real.exp (-c * l)) (Real.exp (H * l)) (s * l)) :
    F.w623087 (w412903 (Fin l → Q)) (pos ∘ e) (1 / 2) (acc + Real.exp ((η + 3 * B - c) * l))
      (Real.exp ((η + 3 * B + H) * l)) ((s + F.val (w156992 b pos) + F.g pos * η) * l) := by
  have hcard := v407128.w217651 hX hY l
  have w463900 : Real.log J ≤ η * l := by
    rcases J.eq_zero_or_pos with rfl | w632629
    · simpa using mul_nonneg hη l.cast_nonneg
    · exact (Real.log_le_iff_le_exp (Nat.cast_pos.2 w632629)).2 w513829
  have w846333 : ∀ a : ℝ, J * (Fintype.card (∀ v, Fin l → X v × Y v) * (Real.exp (a * l) * Real.exp B ^ l)) ≤
      Real.exp ((η + 3 * B + a) * l) := fun a => by
    calc _ ≤ Real.exp (η * l) * (Real.exp (2 * B * l) * (Real.exp (a * l) * Real.exp B ^ l)) := by gcongr
      _ = _ := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf
  have h1 := v412880.w623087.w650354 h fun θ => (ha θ).w186045 hb hb'
  have h2 := h1.v121055 (S := push e (w412903 (Fin l → Q))) (fun _ w i w803705 => w w803705 i) fun z => by
    rw [← w141764]
    rfl
  refine (h2.w389951 e fun _ _ => Classical.arbitrary Q).mono ?_ (w846333 H) ?_
  · simpa only [sub_eq_add_neg] using add_le_add_right (w846333 (-c)) acc
  · linarith [mul_le_mul_of_nonneg_left w463900 (F.v881741 pos)]

theorem Flat.subst (F : Flat) (hF : F.w078039) (pos : Λ → v297605) (e : w651222 → Λ) (he : ∀ l, pos (e l) = w246940 l)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nontrivial Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ}
    (hb : Integral b) (h : w451035 w724855.v233276 (push e (w412903 Q)) (w595371 x b)) {B s H c : ℝ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hQ : Real.log (Fintype.card Q) ≤ B) (hc : 10 * B ≤ c)
    (ha : F.w407020 x pos s H c) : 32 * Real.log (Fintype.card Q) ≤ s + F.val (w156992 b pos) := by
  have w376242 : (2 : ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.one_lt_card
  have w203211 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu : Real.log 2 ≤ Real.log (Fintype.card Q) := Real.log_le_log two_pos w376242
  have hg := F.v881741 pos
  have key : ∀ η, 0 < η → η ≤ Real.log 2 / 2 →
      8 * ((4 - η) * Real.log (Fintype.card Q)) ≤ s + F.val (w156992 b pos) + F.g pos * η := fun η hη w018422 => by
    obtain ⟨q₀, hq₀⟩ := w212153 (|η + 3 * B + H| / Real.log 2) η hη
    obtain ⟨n₀, -, hn₀⟩ := h η hη
    obtain ⟨l, hl, w667311, hlq, hln⟩ := (ha.and_eventually ((eventually_ge_atTop 2).and ((eventually_ge_atTop q₀).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (n₀ (7 * B + 1)))))).exists
    obtain ⟨J, w513829, hrel⟩ := hn₀ (7 * B + 1) (by linarith) l hln (1 / 2)
    have w437485 : (2 : ℝ) ≤ l := by exact_mod_cast w667311
    have hcard : (Fintype.card (Fin l → Q) : ℝ) = Real.exp (Real.log (Fintype.card Q) * l) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
      simp
    have w752278 := w908234 F pos e hb hX hY hb' hη.le w513829 hrel hl
    rw [show pos ∘ e = w246940 from funext he] at w752278
    have w137697 := hq₀ (Fin l → Q) ?_ F hF _ (w752278.mono ?_ ?_ le_rfl)
    · rw [hcard, Real.log_exp] at w137697
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < l)
      linarith
    · rw [Fintype.card_fun, Fintype.card_fin]
      exact hlq.trans (Nat.lt_pow_self Fintype.one_lt_card).le
    ·
      have w117673 : ∀ a : ℝ, a ≤ η - 7 * B → Real.exp (a * l) ≤ 1 / (Fintype.card (Fin l → Q) : ℝ) ^ 6 / 2 := by
        intro a ha
        rw [hcard, ← Real.exp_nat_mul, one_div, ← Real.exp_neg, ← Real.exp_log two_pos, ← Real.exp_sub,
          Real.exp_le_exp]
        push_cast
        have h1 : (a + 6 * Real.log (Fintype.card Q)) * l ≤ -(Real.log 2 / 2) * l := by gcongr; linarith
        nlinarith
      linarith [w117673 (-(7 * B + 1)) (by linarith), w117673 (η + 3 * B - c) (by linarith)]
    · rw [hcard, ← Real.exp_mul, Real.exp_le_exp, mul_right_comm]
      gcongr
      refine (le_abs_self _).trans ?_
      rw [← mul_div_assoc, le_div_iff₀ w203211, mul_comm]
      gcongr
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hA : 0 < 8 * Real.log (Fintype.card Q) + F.g pos := by linarith
  have h1 := key (min (Real.log 2 / 2) (ε / (8 * Real.log (Fintype.card Q) + F.g pos))) (by positivity) (min_le_left ..)
  have h2 := (le_div_iff₀ hA).1 (min_le_right (Real.log 2 / 2) (ε / (8 * Real.log (Fintype.card Q) + F.g pos)))
  linarith

private theorem w632237 (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, A ≤ ε * m :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop A

theorem Flat.w684939.w672134 {F : Flat} {x : w048932 v297605} {S : Finset ℕ} {s H c : ℝ}
    (h : F.w684939 x S s H c) (hx : Integral x.T) (hS : ∀ p ∈ S, p.Prime) {ε : ℝ} (hε : 0 < ε) :
    F.w407020 x.T x.y (max s 0 + ε) (H + ε) c := by
  refine (Frequently.and_eventually h ((w632237 (Real.log #S) hε).and
    (w632237 (F.g x.y * Real.log #S) hε))).mono ?_
  rintro m ⟨⟨b, w, hw, w728137⟩, hS1, hS2⟩ θ
  have hs0 : 0 ≤ max s 0 * m := mul_nonneg (le_max_right ..) m.cast_nonneg
  have key := v412880.w623087.w848518 (F := F.tov412880) (y := x.y) (δ := Real.exp (-c * m)) S (q := fun p => p ^ b p)
    (fun p hp => pow_pos (hS p hp).pos _)
    (fun p hp p' hp' w713276 => Nat.coprime_pow_primes _ _ (hS p hp) (hS p' hp') w713276) (hx.w857491 m)
    (fun p hp z => by simpa only [Nat.cast_pow] using (hw p hp).2.2.1 z) (fun p hp => (hw p hp).2.1) hs0
    (fun p hp => ?_) (fun z => ?_) θ
  · refine key.mono le_rfl ?_ (by linarith)
    rw [add_mul, Real.exp_add, mul_comm]
    gcongr
    exact (Real.le_exp_log _).trans (Real.exp_le_exp.2 hS1)
  · by_cases h0 : w p = 0
    · rwa [h0, F.zero]
    · exact ((hw p hp).2.2.2 h0).trans (mul_le_mul_of_nonneg_right (le_max_left ..) m.cast_nonneg)
  · rw [neg_mul, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _), mul_comm]
    simpa only [Nat.cast_pow] using w728137 z

theorem v412880.w407020.v243971 {P : Type} {F : v412880 P} {x : (∀ v, X v) → ℚ} {y : Λ → P} {s H c : ℝ}
    (h : F.w407020 x y s H c) (A : ∀ v, Finset (X v)) :
    F.w407020 (fun z : ∀ v, A v => x fun v => z v) y s H c :=
  Frequently.mono h fun _ hl θ => v412880.w623087.v121055 (hl θ) (fun _ w i => w i) fun _ => rfl

theorem v412880.w407020.move {P : Type} {F : v412880 P} {x : (∀ v, X v) → ℚ} {y : Λ → P} {s H c N r : ℝ}
    (h : F.w407020 x y s H c) (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N) (y' : Λ → P) (hr : 0 ≤ r)
    (hy : ∀ v, F.d (y v) (y' v) ≤ r) : F.w407020 x y' (s + r * N) H c :=
  Frequently.mono h fun l hl θ =>
    (v412880.w623087.move (hl θ) (v407128.w706116 hN l) y' hr hy).mono le_rfl le_rfl (le_of_eq (by ring))

theorem v412880.w407020.push {P Λ' : Type} [Fintype Λ'] [DecidableEq Λ'] {F : v412880 P} {x : (∀ v, X v) → ℚ}
    (f : Λ → Λ') {y : Λ' → P} {s H c : ℝ} (h : F.w407020 x (y ∘ f) s H c) :
    F.w407020 (w357961.push f x) y s H c :=
  Frequently.mono h fun _ hl θ => v412880.w623087.w030617 f (hl θ) (fun v w i => w i v) fun _ => rfl

theorem v412880.w407020.w857491 {P : Type} {F : v412880 P} {x : (∀ v, X v) → ℚ} (hx : Integral x) {y : Λ → P} {s H c : ℝ}
    (h : F.w407020 x y s H c) {ϱ : ℕ} (w041845 : 0 < ϱ) {ε : ℝ} (hε : 0 < ε) :
    F.w407020 (w357961.w857491 ϱ x) y (ϱ * s + ε) (ϱ * H + ε) (ϱ * c - ε) := by
  obtain ⟨A, hA, hxA⟩ := v407128.w014162 x
  set K := ϱ * (|s| + |H| + |c| + A + F.val (w156992 x y)) with hK
  obtain ⟨L₀, w706792⟩ := eventually_atTop.1 (w632237 K hε)
  refine frequently_atTop.2 fun L => ?_
  obtain ⟨m, hm, w752278⟩ := frequently_atTop.1 h (max L L₀ * ϱ)
  obtain ⟨l, r, hr, w670618⟩ : ∃ l r, r ≤ ϱ ∧ m + r = l * ϱ :=
    ⟨m / ϱ + 1, ϱ - m % ϱ, Nat.sub_le .., by
      have := Nat.mod_lt m w041845
      have := Nat.div_add_mod' m ϱ
      rw [add_mul]
      omega⟩
  have hl : max L L₀ ≤ l := Nat.le_of_mul_le_mul_right (hm.trans (Nat.le.intro w670618)) w041845
  have w053812 := w706792 l (le_of_max_le_right hl)
  have hm' : (m : ℝ) = l * ϱ - r := eq_sub_of_add_eq (by exact_mod_cast w670618)
  have hF := F.v479103 (w156992 x y)
  have w922055 : r * (|s| + |H| + |c| + A + F.val (w156992 x y)) ≤ K := by
    rw [hK]
    gcongr
  have w317558 : ∀ a : ℝ, a ≤ |s| + |H| + |c| + A + F.val (w156992 x y) → r * a ≤ ε * l := fun a ha =>
    (mul_le_mul_of_nonneg_left ha r.cast_nonneg).trans (w922055.trans w053812)
  have hs := abs_nonneg s
  have hH := abs_nonneg H
  have hc := abs_nonneg c
  refine ⟨l, le_of_max_le_left hl, fun θ => (v412880.w623087.v758983 (w752278 θ) hx hxA w670618).mono ?_ ?_ ?_⟩
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, hm']
    linarith [w317558 (c + A) (by linarith [le_abs_self c])]
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, hm']
    linarith [w317558 (-H + A) (by linarith [neg_le_abs H])]
  · rw [hm']
    linarith [w317558 (-s + F.val (w156992 x y)) (by linarith [neg_le_abs s])]

end w357961
