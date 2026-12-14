module
public import P.M54223
public import P.M09657
public import P.M81326
public import P.M80485
public import P.M05600
public import P.M56608
public import P.M80301
public import P.M52955
public import P.M93987
public import P.M66772

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134
open w439130.v896959 (w627752)

variable {Γ : ℕ → ℕ} {F : Type} [Field F] [NumberField F] {J : ℝ} {b : ℕ} {s : w119141} {ψ φ : Type} [Finite ψ]
  [Finite φ]

theorem w189896.w038232 (hΓ : w436634 Γ) (hb : 0 < b) (hd : finrank ℚ F ≤ b) (w513829 : 1 ≤ J)
    (hs : s.w841495 b) (hφ : Nat.card φ ≤ b) {c : w972627 s φ} (hc : c.w841495 b) {t : w189896 s φ F}
    (ht : t.w776169 c) (w795580 : t.w841495 (w900740 F) b)
    (w568858 : ∀ f, ∀ z ∈ t.v135461 c f, (w438057 F J).size z ≤ b) (w098827 : ∀ f, (w438057 F J).size (t.v490912 c f) ≤ b)
    (u : InfinitePlace F → φ) (w : FinitePlace F → φ) (hD : w627752 F ≤ J / w126701^[3] Γ b)
    (hw : ∀ l, ∀ z ∈ t.v135461 c (w l), l z ≤ 1) (hu : ∀ v, ∀ z ∈ t.v135461 c (u v), v z ≤ Real.exp (J / w126701^[3] Γ b)) :
    w136331 (t.v490912 c) u w < J / b := by
  have hG : w767388 Γ := hΓ.1
  have w723954 : (w126701 Γ b : ℝ) ≤ (w126701^[3] Γ b : ℕ) :=
    Nat.cast_le.2 (hG.w775925 (k := 1) le_rfl (by norm_num))
  have hpos : (0 : ℝ) < w126701 Γ b := Nat.cast_pos.2 ((Nat.zero_le b).trans_lt (hG.w126701.v269580 b))
  have w531709 : J / (w126701^[3] Γ b : ℕ) ≤ J / w126701 Γ b := div_le_div_of_nonneg_left (by linarith) hpos w723954
  obtain ⟨W, hW, hreach⟩ := w795580.w115046 hG (i := 0) hs hφ
  refine w393478 hΓ (i := 100) hb (hG.v558824 100 hd) w513829 (hG.v558824 100 hφ)
    (hW.trans (by exact_mod_cast hG.w324033 (by norm_num) le_rfl))
    (fun f => (w795580.w798687 hG (i := 0) hs c f).trans (by exact_mod_cast hG.w324033 (by norm_num) le_rfl))
    (fun f z hz => hG.v558824 100 (w568858 f z hz)) (fun f => hG.v558824 100 (w098827 f))
    (fun f => (ht.w952917 f).ne_zero) (fun R _ ν ρ hR => ?_) u w (hD.trans w531709) (by norm_num) hw
    fun v z hz => (hu v z hz).trans (Real.exp_le_exp.2 w531709)
  obtain ⟨t₀, heq, ht₀⟩ := hreach R ν ρ hR
  have w769611 : t₀.w841495 ν (Γ^[5] b) := ht₀.mono (hG.w324033 (by omega) le_rfl)
  have w094670 : s.w841495 (Γ^[5] b) := hs.mono (hG.v558824 5 le_rfl)
  have w462591 : c.w841495 (Γ^[5] b) := hc.mono (hG.v558824 5 le_rfl)
  refine ⟨t₀.v135461 c, t₀.v490912 c, fun f => by rw [← heq, w189896.w048130],
    fun f => by rw [← heq, w189896.w932726], fun f z hz => hG.up (w769611.w408324 hG c f z hz) (by omega),
    fun f => hG.up (w769611.w831814 hG c f) (by omega), fun A _ π hK => ?_⟩
  have w632393 : (t₀.w560990 π).w776169 c :=
    w405588.w594444 hG (i := 5) (hK.v105279 hG (by omega)) w094670 w462591 w769611 (heq ▸ ht)
  have w694793 := (w632393.w830760 hG (i := 5) w094670 w462591 (w769611.w097945 π)).mono
    (hG.w324033 (j := 100) (by omega) le_rfl)
  have e₁ : (t₀.w560990 π).v135461 c = fun f => π '' t₀.v135461 c f := funext fun f => by rw [w189896.w048130]
  have e₂ : (t₀.w560990 π).v490912 c = fun f => π (t₀.v490912 c f) := funext fun f => by rw [w189896.w932726]
  rwa [e₁, e₂] at w694793

theorem w577912.w038232 (hΓ : w436634 Γ) (hT : w177396) (hb : 0 < b) (hd : finrank ℚ F ≤ b)
    (w513829 : 1 ≤ J) (hs : s.w841495 b) (hψ : Nat.card ψ ≤ b) (hφ : Nat.card φ ≤ b) {c : w695717 s ψ φ} (hc : c.w841495 b)
    {t : w577912 s ψ φ F} (ht : t.w776169 c) (w795580 : t.w841495 (w900740 F) b)
    (w568858 : ∀ f, ∀ z ∈ t.v135461 c f, (w438057 F J).size z ≤ b) (w098827 : ∀ f, (w438057 F J).size (t.v490912 c f) ≤ b)
    (u : InfinitePlace F → ψ ⊕ φ) (w : FinitePlace F → ψ ⊕ φ) (hD : w627752 F ≤ J / w126701^[3] Γ b)
    (hw : ∀ l, ∀ z ∈ t.v135461 c (w l), l z ≤ 1) (hu : ∀ v, ∀ z ∈ t.v135461 c (u v), v z ≤ Real.exp (J / w126701^[3] Γ b)) :
    w136331 (t.v490912 c) u w < J / b := by
  have hG : w767388 Γ := hΓ.1
  have w723954 : (w126701 Γ b : ℝ) ≤ (w126701^[3] Γ b : ℕ) :=
    Nat.cast_le.2 (hG.w775925 (k := 1) le_rfl (by norm_num))
  have hpos : (0 : ℝ) < w126701 Γ b := Nat.cast_pos.2 ((Nat.zero_le b).trans_lt (hG.w126701.v269580 b))
  have w531709 : J / (w126701^[3] Γ b : ℕ) ≤ J / w126701 Γ b := div_le_div_of_nonneg_left (by linarith) hpos w723954
  obtain ⟨W, hW, hreach⟩ := w795580.w115046 hG (i := 0) hs hψ hφ
  refine w393478 hΓ (i := 100) hb (hG.v558824 100 hd) w513829 (hG.up (hG.w311220 (i := 0) hψ hφ) (by omega))
    (hW.trans (by exact_mod_cast hG.w324033 (by norm_num) le_rfl))
    (fun f => (w795580.w798687 hG (i := 0) hs hc f).trans (by exact_mod_cast hG.w324033 (by norm_num) le_rfl))
    (fun f z hz => hG.v558824 100 (w568858 f z hz)) (fun f => hG.v558824 100 (w098827 f))
    (fun f => (ht.w952917 f).ne_zero) (fun R _ ν ρ hR => ?_) u w (hD.trans w531709) (by norm_num) hw
    fun v z hz => (hu v z hz).trans (Real.exp_le_exp.2 w531709)
  obtain ⟨t₀, heq, ht₀⟩ := hreach R ν ρ hR
  have w769611 : t₀.w841495 ν (Γ^[5] b) := ht₀.mono (hG.w324033 (by omega) le_rfl)
  have w094670 : s.w841495 (Γ^[5] b) := hs.mono (hG.v558824 5 le_rfl)
  have w462591 : c.w841495 (Γ^[5] b) := hc.mono (hG.v558824 5 le_rfl)
  refine ⟨t₀.v135461 c, t₀.v490912 c, fun f => by rw [← heq, w577912.w048130],
    fun f => by rw [← heq, w577912.w932726], fun f z hz => hG.up (w769611.w408324 hG w094670 w462591 f z hz) (by omega),
    fun f => hG.up (w769611.w831814 hG c f) (by omega), fun A _ π hK => ?_⟩
  have w632393 : (t₀.w560990 π).w776169 c :=
    w405588.w226003 hG (i := 5) (hK.v105279 hG (by omega)) w094670 w462591 w769611 (heq ▸ ht)
  have w694793 := (w632393.w830760 hG (i := 5) hT w094670 w462591 (w769611.w097945 π)).mono
    (hG.w324033 (j := 100) (by omega) le_rfl)
  have e₁ : (t₀.w560990 π).v135461 c = fun f => π '' t₀.v135461 c f := funext fun f => by rw [w577912.w048130]
  have e₂ : (t₀.w560990 π).v490912 c = fun f => π (t₀.v490912 c f) := funext fun f => by rw [w577912.w932726]
  rwa [e₁, e₂] at w694793

end w439130.w250134
