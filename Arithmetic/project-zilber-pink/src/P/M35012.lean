module
public import P.M19182
public import P.M30483
public import P.M04957
public import P.M60849
public import P.M42796
public import P.M76719
public import P.M05796
public import P.M12591
public import P.M98436
public import P.M03017
public import P.M50030

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w564933
open w357961 w357961.w080701 w903466 w883580.Field w883580 w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

open Classical in
theorem w157824 {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)} {V : ν → w131897 → 𝓞 L} (h : w.w356504 P n ε E V)
    (i : ν × (L ≃ₐ[ℚ] L)) : w369767 (E i) :=
  w883580.w684230 h.1 i

theorem w892725 (sc : w816080) (σ : L ≃ₐ[ℚ] L) {q : ℕ} [NeZero q] {a₁ a₂ : ℕ → ℝ → ℝ≥0}
    (a : Unit × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) {G₀ e₀ : ℝ}
    (J₁ : w.w223076 sc.ω 1 q sc.n a₁ G₀ G₀ e₀ sc.τ e₀) (J₂ : w.w223076 sc.ω σ q sc.n a₂ G₀ G₀ e₀ sc.τ e₀)
    (hcone : ∀ (P : Nat.Primes) (E : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n)), (∀ i, w369767 (E i)) →
      (w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (a i) (E i)) =
        w.v886128.v439092 P sc.n a₁ (E ((), 1)) ⊞₂ w.v886128.v439092 P sc.n a₂ (E ((), σ)))
    (hω : w.w231743 sc.ω) (he₀ : 0 < e₀) (he : 60 * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (w249829 : Real.log (G₀ / e₀) ≤ sc.T) (hG : 200 * w.w809109 * sc.T * G₀ ≤ sc.G)
    (Y : w131897 → w778835 w.D q) (hY : w369767 Y) :
    w.w937997 sc a (fun _ => w.w623945 1 Y) (J₁.Y Y ⊞₂ J₂.Y Y) := by
  have hT := sc.w487912
  have w743664 := sc.w935568
  have hep := sc.w126749
  have he1 : sc.e ≤ 1 / 100 := sc.w174030.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hc1 : (1 : ℝ) ≤ w.w809109 := w110546.trans hdc
  have w254653 : e₀ ≤ 1 := by linarith
  have w216236 : (0 : ℝ) < G₀ := by linarith
  have w251034 : (100 : ℝ) ≤ w.w809109 * sc.T := by nlinarith
  obtain ⟨X, w836095⟩ : ∃ X : ℝ, X = w.w809109 * sc.T * G₀ := ⟨_, rfl⟩
  have w162600 : 100 * G₀ ≤ X := by rw [w836095]; nlinarith
  have hGX : 200 * X ≤ sc.G := by rw [w836095]; linarith [hG]
  obtain ⟨S, w677583⟩ : ∃ S : ℝ, S = ((2 : ℕ) : ℝ) * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [w677583]; positivity
  have w214926 : S ≤ 6 * G₀ := by rw [w677583]; push_cast; linarith
  have hpos : 0 < 2 * S / e₀ := by rw [w677583]; positivity
  have w262360 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by
    rw [le_div_iff₀ he₀, w677583]; push_cast; nlinarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have w109726 : 2 * S / e₀ ≤ 12 * (G₀ / e₀) := by
      rw [show 12 * (G₀ / e₀) = 12 * G₀ / e₀ by ring]
      exact div_le_div_of_nonneg_right (by linarith) he₀.le
    have h12 : Real.log 12 ≤ 11 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (12 * (G₀ / e₀)) := Real.log_le_log hpos w109726
      _ = Real.log 12 + Real.log (G₀ / e₀) := Real.log_mul (by norm_num) (div_pos w216236 he₀).ne'
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨w435135, w842274⟩ : ∃ w435135 : ℝ, w435135 = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← w842274] at w262360 hL
  obtain ⟨w384056, w306446⟩ : ∃ w384056 : ℝ, w384056 = ((2 : ℕ) : ℝ) * G₀ + w.w809109 * ((2 : ℕ) : ℝ) * S * w435135 := ⟨_, rfl⟩
  have w862524 : S * w435135 ≤ (6 * G₀) * (3 * sc.T) := mul_le_mul w214926 hL w262360 (by positivity)
  have w720733 : w.w809109 * (S * w435135) ≤ 18 * X := by
    have h := mul_le_mul_of_nonneg_left w862524 (by linarith : (0 : ℝ) ≤ w.w809109)
    have e : w.w809109 * ((6 * G₀) * (3 * sc.T)) = 18 * X := by rw [w836095]; ring
    linarith
  have w698779 : 0 ≤ w.w809109 * (S * w435135) := mul_nonneg (by linarith) (mul_nonneg hS0 w262360)
  have w828588 : w384056 = 2 * G₀ + 2 * (w.w809109 * (S * w435135)) := by rw [w306446]; push_cast; ring
  have w380042 : 0 ≤ w384056 := by rw [w828588]; linarith
  have w757326 : w384056 ≤ sc.G := by rw [w828588]; linarith
  have w903318 : 2 * S ≤ sc.G := by linarith
  have w315607 : S ≤ sc.G := by linarith
  have w382075 : (Fintype.card w.D : ℝ) ≤ sc.G := by nlinarith
  have w005050 : (100 : ℝ) ≤ sc.G := hT.trans w743664
  have hΛ : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * w384056) / (sc.e / 4) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.w659948
    rw [div_le_iff₀ (by positivity), div_pow, div_pow]
    have hR : sc.G ^ 20 / sc.e ^ 20 * (sc.e ^ 3 / 4 ^ 3) = sc.G ^ 20 / (64 * sc.e ^ 17) := by
      field_simp
      ring
    rw [hR, le_div_iff₀ (by positivity)]
    have w368510 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (by linarith)
    have w755086 : (4096 : ℝ) ≤ sc.G ^ 17 :=
      calc (4096 : ℝ) ≤ 100 ^ 17 := by norm_num
        _ ≤ sc.G ^ 17 := pow_le_pow_left₀ (by norm_num) w005050 17
    have w126156 : S * w384056 ≤ sc.G * sc.G := mul_le_mul w315607 w757326 w380042 (by linarith)
    have w800099 : (Fintype.card w.D : ℝ) * (S * w384056) ≤ sc.G * (sc.G * sc.G) :=
      mul_le_mul w382075 w126156 (mul_nonneg hS0 w380042) (by linarith)
    have w376869 : (Fintype.card w.D : ℝ) * (S * w384056) * sc.e ^ 17 ≤ sc.G * (sc.G * sc.G) * 1 :=
      mul_le_mul w800099 w368510 (by positivity) (by positivity)
    have w008945 := mul_le_mul_of_nonneg_right w755086 (by positivity : (0 : ℝ) ≤ sc.G ^ 3)
    have e1 : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * w384056) * (64 * sc.e ^ 17) =
        4096 * ((Fintype.card w.D : ℝ) * (S * w384056) * sc.e ^ 17) := by push_cast; ring
    have e2 : sc.G * (sc.G * sc.G) * 1 = sc.G ^ 3 := by ring
    have w694113 : sc.G ^ 17 * sc.G ^ 3 = sc.G ^ 20 := by ring
    rw [e1]
    rw [e2] at w376869
    rw [w694113] at w008945
    linarith
  have w827815 : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * (((2 : ℕ) : ℝ) * G₀ +
      w.w809109 * ((2 : ℕ) : ℝ) * S * Real.log (2 * S / e₀))) / (sc.e / 4) ^ 3 ≤ sc.ω.Λ := by
    rw [← w842274, ← w306446]; exact hΛ
  set u : Fin 2 → w.W.M.F := ![J₁.Y Y, J₂.Y Y] with hu
  have hu0 : ∀ i, (u i).v463997 = 0 ∧ w.v090508 (u i) G₀ G₀ e₀ := by
    intro i
    fin_cases i
    exacts [⟨w178017.w223076.v463997 w J₁ hY, J₁.approx Y hY⟩, ⟨w178017.w223076.v463997 w J₂ hY, J₂.approx Y hY⟩]
  obtain ⟨w626069, w008207⟩ := w.w250156 (Finset.univ : Finset (Fin 2)) (N := 2) (by simp) (by norm_num) u
    (fun _ => 1) sc.ω hω (fun i _ => (hu0 i).1) (fun i _ => (hu0 i).2) (fun _ _ => le_rfl) hG₀
    (by linarith) he₀ w254653 (by positivity) w677583 w827815
  simp only [one_smul] at w626069 w008207
  rw [← w842274, ← w306446] at w626069
  have hx : (w381257 Finset.univ u) = J₁.Y Y ⊞₂ J₂.Y Y := w352282.w540025 u
  rw [hx] at w626069 w008207
  refine ⟨hx ▸ w.w648343 Finset.univ u (fun i _ => (hu0 i).1),
    w178017.v090508.mono w w626069 w903318 w757326 (by push_cast; linarith), ?_⟩
  have hn₁ := J₁.names Y hY
  have hn₂ := J₂.names Y hY
  refine v052466.w953472.mono (ω := sc.ω) (v052466.w953472.v873474 (ω := sc.ω) (v052466.w953472.v873474 (ω := sc.ω) hn₁ hn₂) w008207)
    (by linarith) ?_
  rintro P _ ⟨⟨h₁, h₂⟩, hm⟩ E hE
  have w413653 : ∀ i, w369767 (E i) := w157824 w hE
  convert_to dist (w.v040221 P (J₁.Y Y ⊞₂ J₂.Y Y))
      (w.v886128.v439092 P sc.n a₁ (E ((), 1)) ⊞₂ w.v886128.v439092 P sc.n a₂ (E ((), σ))) ≤ sc.e using 2
  · exact hcone P E w413653
  have hh₁ : w.w625872 P sc.n sc.τ (E ((), 1)) (fun o => w136914 (w.v072991 1) (Y o)) :=
    ⟨w413653 _, by simpa only [one_smul] using hE.2 () 1⟩
  have hh₂ : w.w625872 P sc.n sc.τ (E ((), σ)) (fun o => w136914 (w.v072991 σ) (Y o)) := by
    refine ⟨w413653 _, ?_⟩
    have h := hE.2 () σ
    convert h using 4 with o
    exact congrArg (w.w293067 P sc.n) (w.w453859 σ Y o)
  have w573381 : (w381257 Finset.univ fun i => w.v040221 P (u i)) = w.v040221 P (J₁.Y Y) ⊞₂ w.v040221 P (J₂.Y Y) :=
    w352282.w540025 _
  have hlip := w121177 (Finset.univ : Finset (Fin 2)) (fun i => w.v040221 P (u i))
    ![w.v886128.v439092 P sc.n a₁ (E ((), 1)), w.v886128.v439092 P sc.n a₂ (E ((), σ))]
  rw [w573381, w352282.w540025, Fin.sum_univ_two] at hlip
  have hd₁ : dist (w.v040221 P (J₁.Y Y)) (w.v886128.v439092 P sc.n a₁ (E ((), 1))) ≤ e₀ := h₁ _ hh₁
  have hd₂ : dist (w.v040221 P (J₂.Y Y)) (w.v886128.v439092 P sc.n a₂ (E ((), σ))) ≤ e₀ := h₂ _ hh₂
  rw [w573381] at hm
  calc dist (w.v040221 P (J₁.Y Y ⊞₂ J₂.Y Y))
        (w.v886128.v439092 P sc.n a₁ (E ((), 1)) ⊞₂ w.v886128.v439092 P sc.n a₂ (E ((), σ)))
      ≤ dist (w.v040221 P (J₁.Y Y ⊞₂ J₂.Y Y)) (w.v040221 P (J₁.Y Y) ⊞₂ w.v040221 P (J₂.Y Y)) +
          dist (w.v040221 P (J₁.Y Y) ⊞₂ w.v040221 P (J₂.Y Y))
            (w.v886128.v439092 P sc.n a₁ (E ((), 1)) ⊞₂ w.v886128.v439092 P sc.n a₂ (E ((), σ))) := dist_triangle _ _ _
    _ ≤ (20 * ((2 : ℕ) : ℝ) * e₀ + sc.e / 4) + (e₀ + e₀) := by
        refine add_le_add hm (hlip.trans ?_)
        exact add_le_add (by simpa [hu] using hd₁) (by simpa [hu] using hd₂)
    _ ≤ sc.e := by push_cast; linarith

theorem w028925 (sc sc₁ sc' : w816080) (g : w566519) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T)
    (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G) (hlo : sc₁.lo = sc.lo) (hY : sc₁.Y = sc.Y)
    (hc : w.w809109 ≤ sc.T) (w414016 : sc.T ≤ sc'.T) (w399353 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (w888618 : sc'.lo = sc.lo) (hY' : sc'.Y = sc.Y)
    (hτ' : sc'.τ ≤ sc.τ) (w681963 : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (w083123 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.w809109 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (w463900 : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (w785716 : v298554 g Lp) (iA w563421 : ℕ) (w050955 : iA ≤ w563421) (htA : w563421 ≤ g.K) {w255117 : ℕ} [NeZero w255117]
    (w046396 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * w255117)
    (w412579 : w.w514595 sc₁ 1 w255117 (g.w771401 iA w563421)) (w170529 : w.w514595 sc σ w255117 (w785716.w114037 iA))
    (Y : w131897 → w778835 w.D w255117) (w388665 : w369767 Y) :
    w.w937997 sc' (fun i : Unit × (L ≃ₐ[ℚ] L) => (w148808 σ (g.w368565 iA w563421) (w785716.w924992 iA) i.2).w321324)
      (fun _ => w.w623945 1 Y) (w412579.Y Y ⊞₂ w170529.Y Y) := by
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hc1 : (1 : ℝ) ≤ w.w809109 := w110546.trans w.w284840
  have w914767 : (0 : ℝ) < sc.G := by linarith [sc.w487912, sc.w935568]
  have hA1 : w849085 1 (g.w771401 iA w563421) := h1 ▸ w412579.w321324
  have hAn : w849085 sc'.n (g.w771401 iA w563421) :=
    ⟨hA1.1, hA1.2.1, hA1.2.2.1, fun m hm => hA1.2.2.2 m (le_trans sc'.w098468 hm)⟩
  have w109975 : w849085 sc'.n (w785716.w114037 iA) := hn' ▸ w170529.w321324
  have key : ∀ {ω₁ : v052466} {n₁ : ℕ} {G₁ e₁ τ₁ : ℝ}
      (J : w.w223076 ω₁ 1 w255117 n₁ (g.w771401 iA w563421) G₁ G₁ e₁ τ₁ e₁), ω₁ = sc.ω → n₁ = 1 → G₁ = sc.G →
      e₁ = sc.e → τ₁ = sc.τ →
      ∃ J' : w.w223076 sc.ω 1 w255117 1 (g.w771401 iA w563421) sc.G sc.G sc.e sc.τ sc.e, J'.Y = J.Y := by
    intro ω₁ n₁ G₁ e₁ τ₁ J h₁ h₂ h₃ h₄ h₅
    subst h₁ h₂ h₃ h₄ h₅
    exact ⟨J, rfl⟩
  obtain ⟨J₀, hJ₀⟩ := key w412579.tow223076 hω h1 hG he hτ
  obtain ⟨J₁', w856525⟩ := w178017.w223076.v310850 w hA1 J₀ sc.w098468
  obtain ⟨w171273, w195667⟩ := w178017.w223076.mono w J₁' le_rfl le_rfl le_rfl hτ' le_rfl
  obtain ⟨w247635, w646392⟩ := w178017.w223076.mono w w170529.tow223076 le_rfl le_rfl le_rfl hτ' le_rfl
  have hJ₁ : ∃ J : w.w223076 sc'.ω 1 w255117 sc'.n (g.w771401 iA w563421) sc.G sc.G sc.e sc'.τ sc.e, J.Y = w412579.Y := by
    rw [w399353, hn']
    exact ⟨w171273, by rw [w195667, w856525, hJ₀]⟩
  have w328581 : ∃ J : w.w223076 sc'.ω σ w255117 sc'.n (w785716.w114037 iA) sc.G sc.G sc.e sc'.τ sc.e, J.Y = w170529.Y := by
    rw [w399353, hn']
    exact ⟨w247635, w646392⟩
  obtain ⟨K₁, hK₁⟩ := hJ₁
  obtain ⟨K₂, hK₂⟩ := w328581
  have w829183 : w.w231743 sc'.ω := w399353 ▸ hω ▸ w412579.w131364
  have w219450 : 60 * sc.e ≤ sc'.e := by nlinarith [sc.w126749]
  have w469865 : (4 : ℝ) ≤ ((Fintype.card w.D : ℝ) + 2) ^ 2 := by nlinarith
  have w392759 : 200 * w.w809109 * sc'.T * sc.G ≤ sc'.G := by
    have h0 : 0 ≤ 50 * w.w809109 * sc'.T * sc.G := by
      have := sc'.w487912
      positivity
    nlinarith
  have hres := w892725 w sc' σ
    (fun i : Unit × (L ≃ₐ[ℚ] L) => (w148808 σ (g.w368565 iA w563421) (w785716.w924992 iA) i.2).w321324) K₁ K₂
    (fun P E hE => w960760.w180171 w P sc'.n g σ w785716 iA w563421 w050955 htA hAn w109975 E hE) w829183 sc.w126749 w219450
    (by linarith [sc.w487912, sc.w935568]) w463900 w392759 Y w388665
  rw [hK₁, hK₂] at hres
  exact hres

end w883580.Field.v690086.w564933
