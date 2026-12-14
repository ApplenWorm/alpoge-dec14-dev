module

public import P.M79016

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w621117
open w114273
variable {ρ κ ρ' κ' : Type} {F : Flat} {I : Finset w656522} {E : Finset ℝ}

theorem w772941 [DecidableEq ρ] [DecidableEq ρ'] {Q : w142571 w656522 → Prop} {s : w911996 w656522 ρ κ}
    {s' : w911996 w656522 ρ' κ'} (hs : s.v225906 Q) (hs' : s'.v225906 Q) : (s.v078602 s').v225906 Q := by
  refine ⟨Sum.rec hs.1 hs'.1, ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := hs.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [w911996.v078602, w911996.v108763, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [w911996.v078602, w911996.v108763, hi]⟩

theorem w497772 [DecidableEq ρ] [Nonempty ρ] {s : w911996 w656522 ρ κ} (hs : s.v225906 (v349236 I E)) :
    ∀ e ∈ E, 0 < e :=
  (hs.1 (hs.2 (Classical.arbitrary ρ)).choose).2.2.1

theorem w919663 : Tendsto (fun p : ℕ × ℕ => v489123 p.2) w652370 (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))
  simpa [v489123, Function.comp_def] using
    h.sqrt.comp (tendsto_atTop.2 fun j => (w166800 j).mono fun p hp => hp.2)

theorem w657560 : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) w652370 atTop :=
  tendsto_natCast_atTop_atTop.comp <| tendsto_atTop.2 fun b =>
    eventually_curry_iff.2 <|
      (eventually_ge_atTop b).mono fun _ h => Eventually.of_forall fun _ => h

theorem w756201 {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f w380103 (𝓝 a))
    (hg : Tendsto g w380103 (𝓝 b)) (K K' : ℝ)
    (h : ∀ᶠ p in w652370, f p ≤ g p + K * v489123 p.2 + K' / p.1) : a ≤ b := by
  have hle : (w380103 : Filter (ℕ × ℕ)) ≤ w652370 := Ultrafilter.of_le w652370
  have h1 := (hg.add ((w919663.const_mul K).mono_left hle)).add
    ((tendsto_const_nhds (x := K')).div_atTop w657560 |>.mono_left hle)
  simp only [mul_zero, add_zero] at h1
  exact le_of_tendsto_of_tendsto hf h1 (hle h)

theorem w138062 {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f w380103 (𝓝 a))
    (hg : Tendsto g w380103 (𝓝 b)) (h : ∀ᶠ p in w652370, f p = g p) : a = b :=
  tendsto_nhds_unique_of_eventuallyEq hf hg (Ultrafilter.of_le w652370 h)

variable (Φ : w928997 F I E)

theorem w792943 {p : ℕ × ℕ} (hp : 0 < p.1) : (Φ.Φ p).g univ = (Φ.Φ p).G := by
  have : Nonempty (univ : Finset (w992292 E)) := ⟨⟨.inl false, mem_univ _⟩⟩
  rw [Φ.w254167, Flat.w385255, Φ.w528688 p hp, w661398, w661398]
  congr 1
  ext
  simp

theorem w901393 (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, ∀ p : ℕ × ℕ, 0 < p.1 → p.1 ≤ (Φ.Φ p).G ∧ (Φ.Φ p).G ≤ p.1 + K * v489123 p.2 := by
  obtain ⟨K, hK⟩ := w111061 hE
  exact ⟨K, fun p hp => by rw [Φ.w528688 p hp]; exact hK p.2 p.1 (Nat.cast_nonneg _)⟩

theorem w234208 (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, ∀ p : ℕ × ℕ, (Φ.Φ p).g (v929462 E) ≤ K * v489123 p.2 := by
  obtain ⟨n, e, he⟩ := w481693 hE
  refine ⟨e (Fin.last n), fun p => ?_⟩
  have : Nonempty (v929462 E) := ⟨⟨_, w379041⟩⟩
  rw [Φ.w254167, Flat.w385255]
  exact w046503 hE p.2 (he.v479103 _) he.v029146

private theorem w828890 {G L K b t c : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b)
    (ht : |t| ≤ K) :
    Real.exp ((t / b + L * (Real.log b + c)) / G) ≤
      Real.exp (L * c / G) * (b + t / G + K ^ 2 / (G * L)) := by
  have w736210 : 0 < G := hL.trans_le hG
  have w055743 : 0 < b := one_pos.trans_le hb
  set x := t / b / G with hx
  have h1 : |x| ≤ 1 := by
    rw [hx, abs_div, abs_div, abs_of_pos w055743, abs_of_pos w736210, div_div, div_le_one (by positivity)]
    nlinarith
  have w463900 : Real.exp (L * Real.log b / G) ≤ b := by
    rw [← Real.exp_log w055743, Real.exp_le_exp, Real.exp_log w055743, div_le_iff₀ w736210]
    nlinarith [Real.log_nonneg hb]
  have hx2 : b * x ^ 2 ≤ K ^ 2 / (G * L) := by
    rw [hx, div_div, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul (sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2)
      (mul_le_mul_of_nonneg_left (hG.trans (le_mul_of_one_le_left w736210.le hb)) (mul_pos w055743 w736210).le)
      (by positivity) (sq_nonneg K)]
  rw [show (t / b + L * (Real.log b + c)) / G = L * c / G + (L * Real.log b / G + x) by
    rw [hx]; ring, Real.exp_add, Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc _ ≤ b * (1 + x + x ^ 2) := mul_le_mul w463900
        (by linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le h1)).2])
        (Real.exp_pos _).le w055743.le
    _ = b + t / G + b * x ^ 2 := by rw [hx]; field_simp
    _ ≤ _ := by linarith

theorem w796613 {G L K b b' t t' c a : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b)
    (hb' : 1 ≤ b') (ht : |t| ≤ K) (ht' : |t'| ≤ K)
    (h : Real.exp (a / G) ≤ Real.exp ((t / b + L * (Real.log b + c)) / G) +
      Real.exp ((t' / b' + L * (Real.log b' + c)) / G)) :
    (b + b') * (a - L * (Real.log (b + b') + c)) ≤
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L := by
  have w736210 : 0 < G := hL.trans_le hG
  have hB : 0 < b + b' := by linarith
  set y := a / G - L * c / G - Real.log (b + b') with hy
  have h3 : Real.exp (a / G) = Real.exp (L * c / G) * ((b + b') * Real.exp y) := by
    rw [hy, Real.exp_sub, Real.exp_sub, Real.exp_log hB]
    field_simp
  have h5 : (b + b') * (y + 1) ≤ (b + b') + (t + t') / G + 2 * K ^ 2 / (G * L) := by
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos (L * c / G))
    calc _ ≤ Real.exp (a / G) := h3 ▸ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.add_one_le_exp y) hB.le) (Real.exp_pos _).le
      _ ≤ _ := h.trans (add_le_add (w828890 hL hG hK hb ht) (w828890 hL hG hK hb' ht'))
      _ = _ := by ring
  have w911673 := mul_nonneg w736210.le (sub_nonneg.2 h5)
  have h7 : G * ((b + b') + (t + t') / G + 2 * K ^ 2 / (G * L) - (b + b') * (y + 1)) =
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L -
        (b + b') * (a - L * (Real.log (b + b') + c)) := by
    rw [hy]; field_simp; ring
  linarith

end w357961.v174784.w621117
