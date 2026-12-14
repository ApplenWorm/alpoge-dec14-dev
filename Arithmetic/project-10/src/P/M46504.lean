module

public import P.M79016

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w621117
open w114273
variable {ρ κ ρ' κ' : Type} {F : Flat} {I : Finset w656522} {E : Finset ℝ}

theorem w772941 [DecidableEq ρ] [DecidableEq ρ'] {Q : w142571 w656522 → Prop} {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'}
    (hs : s.v225906 Q) (hs' : s'.v225906 Q) : (s.v078602 s').v225906 Q := by
  refine ⟨Sum.rec hs.1 hs'.1, Sum.rec (fun r => ?_) fun r => ?_⟩
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [w911996.v078602, w911996.v108763, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [w911996.v078602, w911996.v108763, hi]⟩

theorem w497772 [DecidableEq ρ] [Nonempty ρ] {s : w911996 w656522 ρ κ} (hs : s.v225906 (v349236 I E)) : ∀ e ∈ E, 0 < e :=
  let ⟨i, _⟩ := hs.2 (Classical.arbitrary ρ)
  (hs.1 i).2.2.1

theorem w919663 : Tendsto (fun p : ℕ × ℕ => v489123 p.2) w652370 (𝓝 0) := by
  have h1 : Tendsto v489123 atTop (𝓝 0) := Real.sqrt_zero ▸
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).sqrt
  exact h1.comp (tendsto_atTop.2 fun j => (w166800 j).mono fun _ h => h.2)

theorem w657560 : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) w652370 atTop :=
  tendsto_atTop.2 fun a => eventually_curry_iff.2
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop a).mono fun _ h => .of_forall fun _ => h)

theorem w756201 {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f w380103 (𝓝 a)) (hg : Tendsto g w380103 (𝓝 b))
    (K K' : ℝ) (h : ∀ᶠ p in w652370, f p ≤ g p + K * v489123 p.2 + K' / p.1) : a ≤ b := by
  have hU : (w380103 : Filter (ℕ × ℕ)) ≤ w652370 := Ultrafilter.of_le _
  have h1 := (hg.add ((w919663.mono_left hU).const_mul K)).add
    ((tendsto_const_nhds (x := K')).div_atTop (w657560.mono_left hU))
  rw [mul_zero, add_zero, add_zero] at h1
  exact le_of_tendsto_of_tendsto hf h1 (h.filter_mono hU)

theorem w138062 {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f w380103 (𝓝 a)) (hg : Tendsto g w380103 (𝓝 b))
    (h : ∀ᶠ p in w652370, f p = g p) : a = b :=
  tendsto_nhds_unique_of_eventuallyEq hf hg (h.filter_mono (Ultrafilter.of_le _))

variable (Φ : w928997 F I E)

theorem w792943 {p : ℕ × ℕ} (hp : 0 < p.1) : (Φ.Φ p).g univ = (Φ.Φ p).G := by
  have : Nonempty (univ : Finset (w992292 E)) := ⟨⟨.inl false, mem_univ _⟩⟩
  rw [Φ.w254167, Φ.w528688 p hp, F.w385255, w661398, w661398]
  congr 1
  exact Set.ext fun _ => ⟨fun ⟨v, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨⟨v, mem_univ v⟩, h⟩⟩

theorem w901393 (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, ∀ p : ℕ × ℕ, 0 < p.1 → p.1 ≤ (Φ.Φ p).G ∧ (Φ.Φ p).G ≤ p.1 + K * v489123 p.2 :=
  (w111061 hE).imp fun _ h p hp => Φ.w528688 p hp ▸ h p.2 p.1 p.1.cast_nonneg

theorem w234208 (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ p : ℕ × ℕ, (Φ.Φ p).g (v929462 E) ≤ K * v489123 p.2 := by
  obtain ⟨n, e, he⟩ := w481693 hE
  have : Nonempty (v929462 E) := ⟨⟨_, w379041⟩⟩
  exact ⟨e (Fin.last n), fun p =>
    ((Φ.w254167 p _).trans (F.w385255 _)).trans_le (w046503 hE p.2 (he.v479103 _) he.v029146)⟩

private theorem w828890 {G L K b t c : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b) (ht : |t| ≤ K) :
    Real.exp ((t / b + L * (Real.log b + c)) / G) ≤ Real.exp (L * c / G) * (b + t / G + K ^ 2 / (G * L)) := by
  have w736210 : 0 < G := hL.trans_le hG
  have w055743 : 0 < b := one_pos.trans_le hb
  have hx : |t / b / G| ≤ 1 := by
    rw [abs_div, abs_div, abs_of_pos w055743, abs_of_pos w736210, div_le_one w736210]
    exact (div_le_self (abs_nonneg t) hb).trans (ht.trans (hK.trans hG))
  have h1 : Real.exp (L * Real.log b / G) ≤ b := by
    refine (Real.exp_le_exp.2 ?_).trans_eq (Real.exp_log w055743)
    rw [div_le_iff₀' w736210]
    exact mul_le_mul_of_nonneg_right hG (Real.log_nonneg hb)
  have h2 : b * (t / b / G) ^ 2 ≤ K ^ 2 / (G * L) := by
    have w342257 : t ^ 2 ≤ K ^ 2 := sq_abs t ▸ pow_le_pow_left₀ (abs_nonneg t) ht 2
    calc b * (t / b / G) ^ 2 = t ^ 2 / (G * (b * G)) := by field_simp
      _ ≤ K ^ 2 / (G * L) := by
        gcongr
        exact hG.trans (le_mul_of_one_le_left w736210.le hb)
  have h3 : b * Real.exp (t / b / G) ≤ b + t / G + K ^ 2 / (G * L) := by
    have h4 := mul_le_mul_of_nonneg_left (le_of_abs_le (Real.abs_exp_sub_one_sub_id_le hx)) w055743.le
    have h5 : b * (t / b / G) = t / G := by field_simp
    linarith
  calc Real.exp ((t / b + L * (Real.log b + c)) / G)
      = Real.exp (L * c / G) * (Real.exp (L * Real.log b / G) * Real.exp (t / b / G)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h3) (Real.exp_pos _).le

theorem w796613 {G L K b b' t t' c a : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b) (hb' : 1 ≤ b')
    (ht : |t| ≤ K) (ht' : |t'| ≤ K) (h : Real.exp (a / G) ≤ Real.exp ((t / b + L * (Real.log b + c)) / G) +
      Real.exp ((t' / b' + L * (Real.log b' + c)) / G)) :
    (b + b') * (a - L * (Real.log (b + b') + c)) ≤
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L := by
  have w736210 : 0 < G := hL.trans_le hG
  have hB : 0 < b + b' := by linarith
  have h1 := h.trans (add_le_add (w828890 hL hG hK hb ht) (w828890 hL hG hK hb' ht'))
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a / G - L * c / G - Real.log (b + b'))) hB.le
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log hB, mul_div_cancel₀ _ hB.ne'] at h2
  rw [← mul_add, ← div_le_iff₀' (Real.exp_pos _)] at h1
  have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) w736210.le
  have e1 : G * ((b + b') * (a / G - L * c / G - Real.log (b + b') + 1)) =
      (b + b') * (a - L * c - G * Real.log (b + b') + G) := by field_simp
  have e2 : G * (b + t / G + K ^ 2 / (G * L) + (b' + t' / G + K ^ 2 / (G * L))) =
      (b + b') * G + t + t' + 2 * K ^ 2 / L := by field_simp; ring
  linarith

end w357961.v174784.w621117
