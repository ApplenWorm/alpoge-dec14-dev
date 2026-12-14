module
public import P.M48164
public import P.M93660
public import P.M61051
public import P.M61922
public import P.M52545
public import P.M48652
public import P.M23301
public import P.M26091
public import P.M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w142571
open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 v767560 w920300.w047857 w920300.Filter w920300.v359527

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

private theorem w571296 (sc : w816080) (hT : w648824.w841544 sc) : sc.G ^ 20 * sc.T ^ 400 ≤ sc.ω.Λ := by
  have w404670 : 0 < sc.T := by linarith [sc.w487912]
  have w736210 : 0 < sc.G := lt_of_lt_of_le w404670 sc.w935568
  have he : sc.e ≤ (sc.T ^ 20)⁻¹ := by
    have := hT.2.2
    rwa [Real.rpow_neg w404670.le, show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have h1 : sc.G * sc.T ^ 20 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ sc.w126749]
    have : sc.e * sc.T ^ 20 ≤ 1 := by
      rw [← le_div_iff₀ (by positivity), one_div]; exact he
    nlinarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 20
  calc sc.G ^ 20 * sc.T ^ 400 = (sc.G * sc.T ^ 20) ^ 20 := by ring
    _ ≤ (sc.G / sc.e) ^ 20 := h2
    _ ≤ sc.ω.Λ := sc.w659948


private theorem w745615 {S B B' T Λ : ℝ} (hS : 1 ≤ S) (hT : 100 ≤ T) (w808111 : B + B' ≤ 10 ^ 6 * S ^ 2) (hΛ : 10 ^ 8 * S ^ 3 * T ^ 8 ≤ Λ) :
    (B + B' + 2000 * S * (2 * S / (1 / T ^ 2))) / (1 / (8 * S * T ^ 4) * Λ) ≤ 1 / T ^ 2 := by
  have w404670 : 0 < T := by linarith
  have hS0 : 0 < S := by linarith
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have e1 : 2000 * S * (2 * S / (1 / T ^ 2)) = 4000 * S ^ 2 * T ^ 2 := by field_simp; ring
  have e2 : 1 / (8 * S * T ^ 4) * Λ = Λ / (8 * S * T ^ 4) := by ring
  rw [e1, e2, div_div_eq_mul_div, div_le_div_iff₀ w437587 (by positivity)]
  have w944431 : (10 : ℝ) ^ 4 ≤ T ^ 2 := by nlinarith
  have w240912 : 0 < T ^ 6 := by positivity
  have w456038 : (B + B' + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 4) * T ^ 2 ≤
      (10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) := by
    have : (B + B' + 4000 * S ^ 2 * T ^ 2) ≤ 10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2 := by linarith
    have w376869 : 0 ≤ 8 * S * T ^ 6 := by positivity
    calc (B + B' + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 4) * T ^ 2
        = (B + B' + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this w376869
  have w475049 : (10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) ≤ 10 ^ 8 * S ^ 3 * T ^ 8 := by
    have w578794 : 0 ≤ S ^ 3 * T ^ 6 := by positivity
    have : (10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) =
        S ^ 3 * T ^ 6 * (8 * 10 ^ 6 + 32000 * T ^ 2) := by ring
    rw [this, show (10 : ℝ) ^ 8 * S ^ 3 * T ^ 8 = S ^ 3 * T ^ 6 * (10 ^ 8 * T ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith) w578794
  nlinarith

private theorem w690540 {T : ℝ} (hT : 1 ≤ T) : T ^ (1 / 1000 : ℝ) ≤ T := by
  calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    _ = T := Real.rpow_one T


private theorem w425141 {G T S : ℝ} (hT : 100 ≤ T) (w743664 : T ≤ G) (h0 : 0 ≤ S) (hS : S ≤ 10 * G * T ^ 8) :
    S ^ 10 ≤ G ^ 20 * T ^ 400 ∧ 10 ^ 8 * S ^ 3 * T ^ 8 ≤ G ^ 20 * T ^ 400 := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w417284 : (1 : ℝ) ≤ G := by linarith
  have hc : (0 : ℝ) ≤ 10 * G * T ^ 8 := by positivity
  have hG : ∀ k : ℕ, k ≤ 20 → G ^ k ≤ G ^ 20 := fun k hk => pow_le_pow_right₀ w417284 hk
  have w337249 : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b h => pow_le_pow_right₀ w857782 h
  have w715732 : ∀ k : ℕ, (100 : ℝ) ^ k ≤ T ^ k := fun k => pow_le_pow_left₀ (by norm_num) hT k
  constructor
  · calc S ^ 10 ≤ (10 * G * T ^ 8) ^ 10 := pow_le_pow_left₀ h0 hS 10
      _ = G ^ 10 * (10 ^ 10 * T ^ 80) := by ring
      _ ≤ G ^ 20 * (T ^ 320 * T ^ 80) := by
          refine mul_le_mul (hG 10 (by norm_num)) ?_ (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (10 : ℝ) ^ 10 ≤ 100 ^ 320 :=
                (show (10 : ℝ) ^ 10 = 100 ^ 5 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) (by norm_num)
            _ ≤ T ^ 320 := w715732 320
      _ = G ^ 20 * T ^ 400 := by ring
  · calc 10 ^ 8 * S ^ 3 * T ^ 8 ≤ 10 ^ 8 * (10 * G * T ^ 8) ^ 3 * T ^ 8 := by
          gcongr
      _ = G ^ 3 * (10 ^ 11 * T ^ 32) := by ring
      _ ≤ G ^ 20 * (T ^ 368 * T ^ 32) := by
          refine mul_le_mul (hG 3 (by norm_num)) ?_ (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (10 : ℝ) ^ 11 ≤ 100 ^ 368 :=
                le_trans (by norm_num : (10 : ℝ) ^ 11 ≤ 100 ^ 6) (pow_le_pow_right₀ (by norm_num) (by norm_num))
            _ ≤ T ^ 368 := w715732 368
      _ = G ^ 20 * T ^ 400 := by ring

private theorem w806062 {S T : ℝ} (hS : 0 < S) (hT : 0 < T) : √(8 * S * (1 / (8 * S * T ^ 4))) = 1 / T ^ 2 := by
  have : 8 * S * (1 / (8 * S * T ^ 4)) = (1 / T ^ 2) ^ 2 := by field_simp
  rw [this, Real.sqrt_sq (by positivity)]

private theorem w679344 {K : Type} [Field K] (W : w058570 K) (g : w328301) (a b : W.M.F) :
    g • a ⊞₂ g • b = g • (a ⊞₂ b) := by
  simp only [w058570.v050755, w058570.w648701]

private theorem w396156 {T G Λ : ℝ} (w857782 : 100 ≤ T) (w743664 : T ≤ G) (hΛ : G ^ 20 * T ^ 400 ≤ Λ) :
    (T ^ 8 + G + 2000 * (T ^ 8 + G + 1) * (2 * (T ^ 8 + G + 1) / (1 / T ^ 2))) /
        (1 / (8 * (T ^ 8 + G + 1) * T ^ 4) * Λ) +
      (G + 10 ^ 5 * (T ^ 8 + G) ^ 2 + 2000 * (G + 2 * (T ^ 8 + G) + 1) *
          (2 * (G + 2 * (T ^ 8 + G) + 1) / (1 / T ^ 2))) /
        (1 / (8 * (G + 2 * (T ^ 8 + G) + 1) * T ^ 4) * Λ) +
      (G + 10 ^ 5 * (T ^ 8 + G) ^ 2 + 2000 * (G + 2 * (T ^ 8 + G) + 1) *
          (2 * (G + 2 * (T ^ 8 + G) + 1) / (1 / T ^ 2))) /
        (1 / (8 * (G + 2 * (T ^ 8 + G) + 1) * T ^ 4) * Λ) ≤ 2 / T := by
  have w404670 : 0 < T := by linarith
  have w736210 : 0 < G := by linarith
  have w417284 : (1 : ℝ) ≤ G := by linarith
  have w090791 : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ (by linarith)
  have w572518 : T ^ 8 ≤ G * T ^ 8 := le_mul_of_one_le_left (by positivity) w417284
  have w556347 : G ≤ G * T ^ 8 := le_mul_of_one_le_right w736210.le w090791
  set S₁ := T ^ 8 + G + 1 with hS₁
  set S₂ := T ^ 8 + G with hS₂
  set S₃ := G + 2 * S₂ + 1 with w716014
  have w213711 : 1 ≤ S₁ := by rw [hS₁]; linarith
  have w756189 : 1 ≤ S₂ := by rw [hS₂]; linarith
  have w684525 : S₂ ≤ S₃ := by rw [w716014]; linarith
  have w840241 := w425141 w857782 w743664 (by linarith) (show S₁ ≤ 10 * G * T ^ 8 by rw [hS₁]; linarith)
  have w267084 := w425141 w857782 w743664 (by linarith) (show S₃ ≤ 10 * G * T ^ 8 by rw [w716014, hS₂]; linarith)
  have hB₁ : T ^ 8 + G ≤ 10 ^ 6 * S₁ ^ 2 := by
    have w450000 : T ^ 8 + G ≤ S₁ := by rw [hS₁]; linarith
    have w456038 : S₁ ≤ S₁ ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) w213711
    have w475049 : 0 ≤ S₁ ^ 2 := sq_nonneg _
    linarith
  have w028606 : G + 10 ^ 5 * S₂ ^ 2 ≤ 10 ^ 6 * S₃ ^ 2 := by
    have w456038 : S₂ ^ 2 ≤ S₃ ^ 2 := pow_le_pow_left₀ (by linarith) w684525 2
    have w475049 : G ≤ S₂ := by rw [hS₂]; linarith
    have w303567 : S₂ ≤ S₂ ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) w756189
    linarith
  have s1 := w745615 (S := S₁) (B := T ^ 8) (B' := G) (Λ := Λ) w213711 w857782 hB₁ (w840241.2.trans hΛ)
  have s2 := w745615 (S := S₃) (B := G) (B' := 10 ^ 5 * S₂ ^ 2) (Λ := Λ) (by linarith) w857782 w028606 (w267084.2.trans hΛ)
  have w694113 : 3 / T ^ 2 ≤ 2 / T := by
    rw [div_le_div_iff₀ (by positivity) w404670]
    have := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ 2 * T by linarith) w404670.le
    nlinarith
  have w033666 : 1 / T ^ 2 + 1 / T ^ 2 + 1 / T ^ 2 = 3 / T ^ 2 := by ring
  linarith

private theorem w261014 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {L a u v z : X} {c₁ c₂ : ℝ}
    (h₁ : dist L (a ⊞₂ u) ≤ c₁) (h₂ : dist u (v ⊞₂ z) ≤ c₂) : dist L (a ⊞₂ (v ⊞₂ z)) ≤ c₁ + c₂ := by
  have k := w903466.w933315 a u a (v ⊞₂ z)
  rw [dist_self, zero_add] at k
  linarith [dist_triangle L (a ⊞₂ u) (a ⊞₂ (v ⊞₂ z))]

private theorem w201228 {o T : ℝ} (ho : 0 ≤ o) (w857782 : 100 ≤ T) :
    2 * (o + (o + 2 / T ^ 2) + 4 * (1 / T ^ 2)) + 1 / T ^ 2 + (2 * (1 / T ^ 2 + o + 4 * (1 / T ^ 2)) + 1 / T ^ 2) ≤
      60 * o + 61 / T := by
  have w404670 : 0 < T := by linarith
  have e : 2 * (o + (o + 2 / T ^ 2) + 4 * (1 / T ^ 2)) + 1 / T ^ 2 +
      (2 * (1 / T ^ 2 + o + 4 * (1 / T ^ 2)) + 1 / T ^ 2) = 6 * o + 24 / T ^ 2 := by ring
  have w574061 : 24 / T ^ 2 ≤ 61 / T := by
    rw [div_le_div_iff₀ (by positivity) w404670]
    have := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ 61 * T by linarith) w404670.le
    nlinarith
  linarith

theorem w198258 {w : w883580.w178017} {sc : w816080} (hT : w648824.w841544 sc)
    (w617200 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {ξ : w889322 w (∀ α, ZMod (Q α))} {y : w889322 w (∀ α, ZMod (q α))}
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (w448493 : v477383.v542217 ξ sc.G sc.G o) (hyR : v477383.v542217 y sc.G sc.G o) :
    sc.ω.w953472 (2 / sc.T) fun P => ∀ (A : w131897 → ∀ α, ZMod (Q α)) (X : w131897 → ∀ α, ZMod (q α)),
      w369767 (fun o => (A o, X o)) →
      dist (w.A.w420401 P (ξ.Y A ⊞₂ (w889322.w883630 (w889322.v361912 fun _ : σ => w889322.w780036 θ) y).Y X))
        (w.A.w420401 P (ξ.Y A) ⊞₂ (w392675 (w.A.res P) (fun α o => X o α) (fun _ => θ) ⊞₂ w.A.w420401 P (y.Y X))) ≤
          60 * o + 61 / sc.T ∧
      dist (w.A.w420401 P (ξ.Y (fun o => w961946 (A o) (X o)) ⊞₂ (w889322.w883630 (w889322.v361912 fun _ : σ => w889322.w780036 θ) y).Y X))
        (w.A.w420401 P (ξ.Y (fun o => w961946 (A o) (X o))) ⊞₂
          (w392675 (w.A.res P) (fun α o => X o α) (fun _ => θ) ⊞₂ w.A.w420401 P (y.Y X))) ≤ 60 * o + 61 / sc.T := by
  classical
  have w857782 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have w736210 : 0 < sc.G := by linarith
  have hΛ := w571296 sc hT
  have w614237 : o ≤ sc.T ^ (-(1 / 2 : ℝ)) := ho
  have w438916 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := w690540 (by linarith)
  obtain ⟨Z, w512847, -⟩ := w264918 ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) (Z := fun _ : w131897 => (0 : ℕ))
    ⟨∅, by intro x y _; rfl⟩
  set A₀ : w131897 → ∀ α, ZMod (Q α) := fun o => (Z o).1 with w228001
  set X₀ : w131897 → ∀ α, ZMod (q α) := fun o => (Z o).2 with w251877
  have w611673 : w369767 fun o => (A₀ o, X₀ o) := w512847
  have hA : w369767 A₀ := w812984 w611673
  have hX : w369767 X₀ := w949131 w611673
  have hA' : w369767 fun o => w961946 (A₀ o) (X₀ o) := (w176952.w509506 1 w611673).1
  have w116903 : 0 ≤ o := by
    obtain ⟨z, -, hz⟩ := w448493 A₀ hA
    exact dist_nonneg.trans hz
  set m₀ := w392675 w.A.tow058570 (fun α o => X₀ o α) (fun _ => θ) with hm₀
  have w552198 : ∃ a : ℚ, a ≠ 0 ∧ a ≠ 1 := ⟨2, by norm_num, by norm_num⟩
  have hI : w380137 fun α (o : w131897) => X₀ o α := ((w834876 (E := fun α o => X₀ o α)).1 hX).2
  have w072843 : ∀ α, w369767 fun o => X₀ o α := ((w834876 (E := fun α o => X₀ o α)).1 hX).1
  have hL : ∀ α, Loc fun o => X₀ o α := fun α => (w072843 α).1
  have w254702 : w225675 m₀ ≤ sc.T ^ 2 := by
    have h1 : w225675 m₀ ^ 2 = ∑ α, (θ : ℝ) * θ * H (fun o => X₀ o α) := by
      rw [← w206583]; exact w366109 w.A.tow058570 w552198 hI hL _ _
    have h2 : ∀ α, (θ : ℝ) * θ * H (fun o => X₀ o α) ≤ sc.T * sc.T * sc.T := by
      intro α
      rw [w369767.H (w072843 α), ZMod.card]
      have w308160 : 0 ≤ Real.log (q α) := Real.log_natCast_nonneg _
      have w437934 : (θ : ℝ) ≤ sc.T := hθ.trans w438916
      have := mul_le_mul (mul_le_mul w437934 w437934 θ.coe_nonneg w404670.le) ((hlq α).trans w438916) w308160 (by positivity)
      exact this
    have h3 : w225675 m₀ ^ 2 ≤ (sc.T ^ 2) ^ 2 := by
      rw [h1]
      calc ∑ α, (θ : ℝ) * θ * H (fun o => X₀ o α) ≤ ∑ _α : σ, sc.T * sc.T * sc.T := Finset.sum_le_sum fun α _ => h2 α
        _ = (Fintype.card σ : ℝ) * (sc.T * sc.T * sc.T) := by simp
        _ ≤ sc.T * (sc.T * sc.T * sc.T) := mul_le_mul_of_nonneg_right (w617200.trans w438916) (by positivity)
        _ = (sc.T ^ 2) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (w603083 _) (by positivity) two_ne_zero).1 h3
  obtain ⟨w555256, hxP, hxF⟩ := w981644 (A := w.A) (fun _ : σ => θ) hX
  have w944431 : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hm : w.v090508 m₀ (sc.T ^ 8) (sc.T ^ 8) (1 / sc.T ^ 2) := by
    have h := w532595 w hxP (N := sc.T ^ 2) (e := 1 / sc.T ^ 3) w944431 (by positivity)
      (by rw [div_le_one (by positivity)]; nlinarith) (by rw [hxF]; exact w254702)
    rw [hxF] at h
    refine w178017.v090508.mono w h ?_ ?_ ?_
    · rw [div_div_eq_mul_div, div_one]
      have : (10 : ℝ) ≤ sc.T := by linarith
      calc 10 * (sc.T ^ 2) ^ 2 * sc.T ^ 3 = 10 * sc.T ^ 7 := by ring
        _ ≤ sc.T * sc.T ^ 7 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = sc.T ^ 8 := by ring
    · have w911673 : (4000 : ℝ) ≤ sc.T ^ 6 := by nlinarith [pow_le_pow_left₀ (by norm_num) w857782 6]
      nlinarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  set S₁ : ℝ := sc.T ^ 8 + sc.G + 1 with hS₁
  set S₂ : ℝ := sc.T ^ 8 + sc.G with hS₂
  set S₃ : ℝ := sc.G + 2 * S₂ + 1 with w716014
  have w795835 : sc.T ^ 2 ≤ sc.T ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hδ1 : 1 / sc.T ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact w944431
  have w064955 := w178017.w950564 w hm (hyR X₀ hX) (δ := 1 / sc.T ^ 2) (S := S₁)
    (K := 1 / (8 * S₁ * sc.T ^ 4)) (by positivity) (by rw [hS₁]; linarith) (by rw [hS₁]; nlinarith)
    (by positivity) sc.ω
  have w508645 : w.v090508 (m₀ ⊞₂ y.Y X₀) (2 * S₂) (10 ^ 5 * S₂ ^ 2) (o + 2 / sc.T ^ 2) := by
    have w715732 : (100 : ℝ) ≤ S₂ := by rw [hS₂]; nlinarith
    have w639091 : S₂ ^ 10 ≤ sc.ω.Λ := by
      refine le_trans ?_ hΛ
      exact (w425141 w857782 w743664 (by rw [hS₂]; positivity) (by rw [hS₂]; nlinarith)).1
    have h := w920300.w502244.w658928.w275606 (w := w) sc.ω w715732 (by rw [hS₂]; linarith)
      (by rw [hS₂]; nlinarith) (by rw [hS₂]; linarith) (by rw [hS₂]; nlinarith) w639091 hm (hyR X₀ hX)
    refine w178017.v090508.mono w h ?_ ?_ ?_
    · have : 1 / S₂ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      rw [hS₂] at this ⊢; linarith
    · have hl : Real.log S₂ ≤ S₂ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have w308160 : 0 ≤ Real.log S₂ := Real.log_nonneg (by linarith)
      have k : 10 ^ 4 * (sc.T ^ 8 + sc.G + 1) * Real.log S₂ ≤ 10 ^ 4 * (2 * S₂) * S₂ := by
        have : sc.T ^ 8 + sc.G + 1 ≤ 2 * S₂ := by rw [hS₂]; linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left this (by norm_num)) hl w308160 (by positivity)
      rw [hS₂] at k ⊢; nlinarith
    · have : 1 / S₂ ≤ 1 / sc.T ^ 2 := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; rw [hS₂]; linarith
      have e2 : 2 / sc.T ^ 2 = 1 / sc.T ^ 2 + 1 / sc.T ^ 2 := by ring
      linarith
  have M2 := w178017.w950564 w (w448493 A₀ hA) w508645 (δ := 1 / sc.T ^ 2) (S := S₃)
    (K := 1 / (8 * S₃ * sc.T ^ 4)) (by positivity) (by rw [w716014]; nlinarith) (by rw [w716014]; linarith)
    (by positivity) sc.ω
  have w654583 := w178017.w950564 w (w448493 _ hA') w508645 (δ := 1 / sc.T ^ 2) (S := S₃)
    (K := 1 / (8 * S₃ * sc.T ^ 4)) (by positivity) (by rw [w716014]; nlinarith) (by rw [w716014]; linarith)
    (by positivity) sc.ω
  have w807230 : 0 < S₁ := by rw [hS₁]; positivity
  have w229646 : 0 < S₃ := by rw [w716014, hS₂]; positivity
  refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω w064955 M2) w654583)
    (w396156 w857782 w743664 hΛ) ?_
  rintro P - ⟨⟨h1, h2⟩, h3⟩ A X hU
  rw [w806062 w807230 w404670] at h1
  rw [w806062 w229646 w404670] at h2 h3
  have hb : ∀ a : w.A.M.F,
      dist (w.A.w420401 P (a ⊞₂ (m₀ ⊞₂ y.Y X₀))) (w.A.w420401 P a ⊞₂ w.A.w420401 P (m₀ ⊞₂ y.Y X₀)) ≤
        2 * (o + (o + 2 / sc.T ^ 2) + 4 * (1 / sc.T ^ 2)) + 1 / sc.T ^ 2 →
      dist (w.A.w420401 P (a ⊞₂ (m₀ ⊞₂ y.Y X₀))) (w.A.w420401 P a ⊞₂ (w.A.w420401 P m₀ ⊞₂ w.A.w420401 P (y.Y X₀))) ≤
        60 * o + 61 / sc.T :=
    fun a ha => (w261014 ha h1).trans (w201228 w116903 w857782)
  obtain ⟨g, hgA, w711106⟩ := w369767.w058781 (E₀ := A₀) (w384364 := X₀) w611673 hU
  subst hgA w711106
  have w393345 : w369767 (w205776 g X₀) := w949131 hU
  have w859584 : w380137 fun α (o : w131897) => w205776 g X₀ o α := ((w834876 (E := fun α o => w205776 g X₀ o α)).1 w393345).2
  have w859586 : ∀ α, Loc fun o => w205776 g X₀ o α :=
    fun α => (((w834876 (E := fun α o => w205776 g X₀ o α)).1 w393345).1 α).1
  have w679729 : (w889322.w883630 (w889322.v361912 fun _ : σ => w889322.w780036 θ) y).Y (w205776 g X₀) = g • (m₀ ⊞₂ y.Y X₀) :=
    ((w889322.w883630 (w889322.v361912 fun _ : σ => w889322.w780036 θ) y).eqv g X₀ hX).symm
  have em : w392675 (w.A.res P) (fun α o => w205776 g X₀ o α) (fun _ => θ) = g • w.A.w420401 P m₀ := by
    rw [← w484024, ← w679288 w P w859584 w859586]
    congr 1
    exact ((w889322.v361912 (w := w) (Γ := fun α => ZMod (q α)) fun _ => w889322.w780036 θ).eqv g X₀ hX).symm
  have w445233 : y.Y (w205776 g X₀) = g • y.Y X₀ := (y.eqv g X₀ hX).symm
  have eA : ξ.Y (w205776 g A₀) = g • ξ.Y A₀ := (ξ.eqv g A₀ hA).symm
  have w062442 : ξ.Y (fun o => w961946 (w205776 g A₀ o) (w205776 g X₀ o)) = g • ξ.Y (fun o => w961946 (A₀ o) (X₀ o)) :=
    (ξ.eqv g _ hA').symm
  rw [w679729, em, w445233, eA, w062442]
  simp only [w484024, w679344, _root_.dist_smul]
  exact ⟨hb _ h2, hb _ h3⟩

end w920300.w142571
