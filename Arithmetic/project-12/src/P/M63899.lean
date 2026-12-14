import P.M60413

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554 Polynomial Equiv
open Classical

namespace w624800

theorem w246497 {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  le_of_pow_le_pow_left₀ two_ne_zero zero_le h

theorem w084810 {x y M : Γ} (hx : x ^ 2 ≤ M) (hy : y ^ 2 ≤ M) : x * y ≤ M := by
  refine w246497 ?_
  calc (x * y) ^ 2 = x ^ 2 * y ^ 2 := mul_pow x y 2
    _ ≤ M * M := mul_le_mul' hx hy
    _ = M ^ 2 := (sq M).symm

theorem w345195 {c x y M : Γ} (hx : c * x ^ 2 ≤ M) (hy : c * y ^ 2 ≤ M) :
    c * x * y ≤ M := by
  refine w246497 ?_
  calc (c * x * y) ^ 2 = (c * x ^ 2) * (c * y ^ 2) := by simp only [sq]; ac_rfl
    _ ≤ M * M := mul_le_mul' hx hy
    _ = M ^ 2 := (sq M).symm

theorem w548029 {c x M : Γ} (hc : c ≤ 1) (hx : x ≤ M) : c * x ≤ M :=
  (mul_le_of_le_one_left' hc).trans hx

variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}

theorem w514313 (hδ : v090508 2 w δ) (g h : F) :
    w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := by
  simpa only [Nat.cast_ofNat] using hδ.add g h

theorem w887742 (hδ : v090508 2 w δ) (g h : F) :
    w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  simpa only [Nat.cast_ofNat] using hδ.mul g h

theorem w480173 (hδ : v090508 2 w δ) (g : F) :
    w (δ (g ^ 2) - g * δ g - g * δ g) ≤ w 2 * w g ^ 2 := by
  simpa only [sq] using w887742 hδ g g

theorem w485924 (hδ : v090508 2 w δ) : w (δ 2 - 2) ≤ w 2 * w 2 := by
  simpa only [Nat.cast_ofNat] using hδ.prime

def v231836 (δ : F → F) (t g a b r : F) : F :=
  δ g - 2 * a * δ a - 2 * t * b * δ b - b ^ 2 * δ t - 2 * δ r - 2 * r

def val (δ : F → F) (t g a b r : F) : F := a ^ 2 * t * b ^ 2 + (v231836 δ t g a b r / 2) ^ 2

theorem w651501 (hδ : v090508 2 w δ) (h2 : w 2 < 1) {t g a b r : F} {M : Γ}
    (ha : w a ^ 2 ≤ M) (hb : w t * w b ^ 2 ≤ M) (hr : w r ≤ M)
    (hg : g = a ^ 2 + t * b ^ 2 + 2 * r) : w (v231836 δ t g a b r) ≤ w 2 * M := by
  subst hg
  have h21 : w 2 ≤ 1 := h2.le
  have ha' : w (a ^ 2) ≤ M := by rwa [map_pow]
  have hb' : w (t * b ^ 2) ≤ M := by rwa [map_mul, map_pow]
  have hs : w (a ^ 2 + t * b ^ 2) ≤ M := Valuation.map_add_le w ha' hb'
  have w492960 : w (2 * r) ≤ M := by rw [map_mul]; exact w548029 h21 hr
  have e : v231836 δ t (a ^ 2 + t * b ^ 2 + 2 * r) a b r =
      (δ (a ^ 2 + t * b ^ 2 + 2 * r) - δ (a ^ 2 + t * b ^ 2) - δ (2 * r)) +
      (δ (a ^ 2 + t * b ^ 2) - δ (a ^ 2) - δ (t * b ^ 2)) +
      (δ (a ^ 2) - a * δ a - a * δ a) + (δ (t * b ^ 2) - t * δ (b ^ 2) - b ^ 2 * δ t) +
      t * (δ (b ^ 2) - b * δ b - b * δ b) + (δ (2 * r) - 2 * δ r - r * δ 2) +
      r * (δ 2 - 2) := by
    unfold v231836; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_)
    ?_) ?_
  · exact (w514313 hδ _ _).trans (by gcongr; exact max_le hs w492960)
  · exact (w514313 hδ _ _).trans (by gcongr; exact max_le ha' hb')
  · exact (w480173 hδ a).trans (by gcongr)
  · exact (w887742 hδ t (b ^ 2)).trans (by rw [map_pow]; gcongr)
  · rw [map_mul]
    calc w t * w (δ (b ^ 2) - b * δ b - b * δ b) ≤ w t * (w 2 * w b ^ 2) := by
          gcongr; exact w480173 hδ b
      _ = w 2 * (w t * w b ^ 2) := mul_left_comm _ _ _
      _ ≤ w 2 * M := by gcongr
  · exact (w887742 hδ 2 r).trans (by gcongr; exact w548029 h21 hr)
  · rw [map_mul]
    calc w r * w (δ 2 - 2) ≤ M * (w 2 * w 2) := mul_le_mul' hr (w485924 hδ)
      _ = w 2 * (w 2 * M) := by rw [mul_comm M, mul_assoc]
      _ ≤ w 2 * M := by gcongr; exact w548029 h21 le_rfl

theorem w248529 (h2 : w 2 < 1) (w739633 : (2 : F) ≠ 0) {t : F} (ht : w476491 w t) (g : F) :
    ∃ a b r : F, g = a ^ 2 + t * b ^ 2 + 2 * r ∧ w a ^ 2 ≤ w g ∧ w t * w b ^ 2 ≤ w g ∧
      w r ≤ w g := by
  obtain ⟨a, b, h⟩ := ht.2.2 g
  have hp : 0 < w 2 := (Valuation.pos_iff w).2 w739633
  have hab : w (a ^ 2 + t * b ^ 2) ≤ w g := by
    have : a ^ 2 + t * b ^ 2 = g - (g - a ^ 2 - t * b ^ 2) := by ring
    rw [this]
    exact Valuation.map_sub_le w le_rfl (h.trans (w548029 h2.le le_rfl))
  rw [ht.2.1] at hab
  refine ⟨a, b, (g - a ^ 2 - t * b ^ 2) / 2, by field_simp; ring, le_of_max_le_left hab,
    le_of_max_le_right hab, ?_⟩
  rw [map_div₀, div_le_iff₀ hp, mul_comm (w g)]
  exact h

theorem w246147 {x y M : Γ} (hx : x ^ 2 ≤ M) (hy : y ^ 2 ≤ M) : max x y ^ 2 ≤ M := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem w972178 {c x y M : Γ} (hx : c * x ^ 2 ≤ M) (hy : c * y ^ 2 ≤ M) :
    c * max x y ^ 2 ≤ M := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem v325187 {c E : F} {X M : Γ} (h : w E ≤ w 2 * X) (hc : w c * X ≤ M) :
    w (c * E) ≤ w 2 * M := by
  rw [map_mul]
  calc w c * w E ≤ w c * (w 2 * X) := by gcongr
    _ = w 2 * (w c * X) := mul_left_comm _ _ _
    _ ≤ w 2 * M := by gcongr

theorem w757464 (h2 : w 2 < 1) (w739633 : (2 : F) ≠ 0) {t : F} (ht : w476491 w t) {a' b' r x y s : F}
    {M : Γ} (ha' : w a' ^ 2 ≤ M) (hb' : w t * w b' ^ 2 ≤ M) (hr : w r ≤ M)
    (hr' : w (r + s + a' * x + t * b' * y) ≤ M) (hxy : x ^ 2 + t * y ^ 2 = 2 * s) :
    w x ^ 2 ≤ w 2 * M ∧ w t * w y ^ 2 ≤ w 2 * M ∧ w s ≤ M := by
  have hp : 0 < w 2 := (Valuation.pos_iff w).2 w739633
  have hN2 : max (w x ^ 2) (w t * w y ^ 2) = w 2 * w s := by
    rw [← ht.2.1, hxy, map_mul]
  have w890153 : w s ≤ max M (max (w a' * w x) (w t * w b' * w y)) := by
    have : s = (r + s + a' * x + t * b' * y) - r - a' * x - t * b' * y := by ring
    rw [this]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w ?_ ?_) ?_) ?_
    · exact hr'.trans (le_max_left _ _)
    · exact hr.trans (le_max_left _ _)
    · rw [map_mul]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [map_mul, map_mul]; exact (le_max_right _ _).trans (le_max_right _ _)
  have w009678 : max (w a' * w x) (w t * w b' * w y) ^ 2 ≤ M * (w 2 * w s) := by
    rw [← hN2]
    rcases le_total (w a' * w x) (w t * w b' * w y) with h | h
    · rw [max_eq_right h]
      calc (w t * w b' * w y) ^ 2 = (w t * w b' ^ 2) * (w t * w y ^ 2) := by
            simp only [sq]; ac_rfl
        _ ≤ M * _ := mul_le_mul' hb' (le_max_right _ _)
    · rw [max_eq_left h]
      calc (w a' * w x) ^ 2 = w a' ^ 2 * w x ^ 2 := mul_pow _ _ _
        _ ≤ M * _ := mul_le_mul' ha' (le_max_left _ _)
  have hNM : w 2 * w s ≤ w 2 * M := by
    set c := max (w a' * w x) (w t * w b' * w y)
    rcases le_total c M with h | h
    · gcongr; exact w890153.trans (max_le le_rfl h)
    · have hs' : w s ≤ c := w890153.trans (max_le h le_rfl)
      have key : c * c ≤ c * (w 2 * M) := by
        calc c * c = c ^ 2 := (sq c).symm
          _ ≤ M * (w 2 * w s) := w009678
          _ ≤ M * (w 2 * c) := by gcongr
          _ = c * (w 2 * M) := by ac_rfl
      rcases (zero_le (a := c)).eq_or_lt with h0 | h0
      · calc w 2 * w s ≤ w 2 * c := by gcongr
          _ = 0 := by rw [← h0, mul_zero]
          _ ≤ _ := zero_le
      · have hc : c ≤ w 2 * M := le_of_mul_le_mul_left key h0
        calc w 2 * w s ≤ w 2 * c := by gcongr
          _ ≤ w 2 * (w 2 * M) := by gcongr
          _ ≤ w 2 * M := by gcongr; exact w548029 h2.le le_rfl
  refine ⟨(le_max_left _ _).trans (hN2 ▸ hNM), (le_max_right _ _).trans (hN2 ▸ hNM),
    le_of_mul_le_mul_left hNM hp⟩

theorem w141970 (hδ : v090508 2 w δ) (h2 : w 2 < 1) {t g a' b' r x y s : F} {M : Γ}
    (ha' : w a' ^ 2 ≤ M) (hb' : w t * w b' ^ 2 ≤ M) (hr : w r ≤ M)
    (hx : w x ^ 2 ≤ w 2 * M) (hy : w t * w y ^ 2 ≤ w 2 * M) (hs : w s ≤ M)
    (hxy : x ^ 2 + t * y ^ 2 = 2 * s) :
    w (v231836 δ t g (a' + x) (b' + y) r - v231836 δ t g a' b' (r + s + a' * x + t * b' * y)
      - 2 * (a' * x + t * b' * y)) ≤ w 2 * (w 2 * M) := by
  have h21 : w 2 ≤ 1 := h2.le
  have hM : w 2 * M ≤ M := w548029 h21 le_rfl
  have w755455 : w x ^ 2 ≤ M := hx.trans hM
  have w167360 : w t * w y ^ 2 ≤ M := hy.trans hM
  have hax : w a' * w x ≤ M := w084810 ha' w755455
  have hby : w t * w b' * w y ≤ M := w345195 hb' w167360
  have hm : max (w a') (w x) ^ 2 ≤ M := w246147 ha' w755455
  have hm' : w t * max (w b') (w y) ^ 2 ≤ M := w972178 hb' w167360
  have w166398 : δ (x ^ 2 + t * y ^ 2) = δ (2 * s) := congrArg δ hxy
  have e : v231836 δ t g (a' + x) (b' + y) r - v231836 δ t g a' b' (r + s + a' * x + t * b' * y)
      - 2 * (a' * x + t * b' * y) =
      (δ (x ^ 2) - x * δ x - x * δ x) + t * (δ (y ^ 2) - y * δ y - y * δ y) +
      (δ (t * y ^ 2) - t * δ (y ^ 2) - y ^ 2 * δ t) +
      (δ (x ^ 2 + t * y ^ 2) - δ (x ^ 2) - δ (t * y ^ 2)) + (-s) * (δ 2 - 2) +
      (-1) * (δ (2 * s) - 2 * δ s - s * δ 2) +
      (-(2 * (a' + x))) * (δ (a' + x) - δ a' - δ x) +
      (-(2 * t * (b' + y))) * (δ (b' + y) - δ b' - δ y) +
      2 * (δ (r + s + a' * x + t * b' * y) - δ (r + s + a' * x) - δ (t * b' * y)) +
      2 * (δ (r + s + a' * x) - δ (r + s) - δ (a' * x)) + 2 * (δ (r + s) - δ r - δ s) +
      2 * (δ (a' * x) - a' * δ x - x * δ a') +
      2 * (δ (t * b' * y) - t * b' * δ y - y * δ (t * b')) +
      (2 * y) * (δ (t * b') - t * δ b' - b' * δ t) := by
    unfold v231836; linear_combination (-1 : F) * w166398
  rw [e]
  have hrs : w (r + s) ≤ M := Valuation.map_add_le w hr hs
  have w086290 : w (a' * x) ≤ M := by rwa [map_mul]
  have w332025 : w (r + s + a' * x) ≤ M := Valuation.map_add_le w hrs w086290
  have w683830 : w (t * b' * y) ≤ M := by rwa [map_mul, map_mul]
  have w503105 : ∀ {X : Γ}, X ≤ M → w 2 * X ≤ w 2 * M := fun h => by gcongr
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact (w480173 hδ x).trans (by gcongr)
  · exact v325187 (w480173 hδ y) hy
  · exact (w887742 hδ t (y ^ 2)).trans (by rw [map_pow]; gcongr)
  · exact (w514313 hδ _ _).trans (by
      gcongr; exact max_le (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
  · refine v325187 (w485924 hδ) ?_
    rw [Valuation.map_neg, mul_comm]; gcongr
  · refine v325187 (w887742 hδ 2 s) ?_
    rw [Valuation.map_neg, Valuation.map_one, one_mul]; gcongr
  · refine v325187 (w514313 hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, mul_assoc]; gcongr
    exact w084810 ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans hm) hm
  · refine v325187 (w514313 hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, map_mul, mul_assoc, mul_assoc]; gcongr
    rw [← mul_assoc]
    refine w345195 ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (Valuation.map_add w _ _) 2)).trans hm') hm'
  · exact v325187 (w514313 hδ _ _) (w503105 (max_le w332025 w683830))
  · exact v325187 (w514313 hδ _ _) (w503105 (max_le hrs w086290))
  · exact v325187 (w514313 hδ _ _) (w503105 (max_le hr hs))
  · exact v325187 (w887742 hδ _ _) (w503105 hax)
  · refine v325187 (w887742 hδ _ _) (w503105 ?_)
    rwa [map_mul]
  · refine v325187 (w887742 hδ _ _) ?_
    rw [map_mul, mul_assoc]; gcongr
    calc w y * (w t * w b') = w t * w b' * w y := mul_comm _ _
      _ ≤ M := hby

section sizes
variable {X Y M c : Γ}

theorem w456038 (hX : X ≤ M) (hY : Y ≤ M) : c * X * Y ≤ c * M ^ 2 := by
  rw [sq, ← mul_assoc]; gcongr

theorem w475049 (hX : X ≤ M) (hY : Y ≤ c * M) : X * Y ≤ c * M ^ 2 :=
  (mul_le_mul' hX hY).trans_eq (by rw [sq]; ac_rfl)

theorem w303567 (hX : X ≤ c * M) (hY : Y ≤ M) : X * Y ≤ c * M ^ 2 := by
  rw [mul_comm]; exact w475049 hY hX

theorem w824431 (hc : c ≤ 1) (hX : X ≤ M) (hY : Y ≤ c * M) : c * X * Y ≤ c * M ^ 2 :=
  w456038 hX (hY.trans (w548029 hc le_rfl))

theorem w353047 (hc : c ≤ 1) (hX : X ≤ c * M) (hY : Y ≤ c * M) : X * Y ≤ c * M ^ 2 :=
  w475049 (hX.trans (w548029 hc le_rfl)) hY

end sizes

theorem w524889 (w739633 : (2 : F) ≠ 0) {z : F} {M : Γ} (h : w z ≤ w 2 * M) : w (z / 2) ≤ M := by
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 w739633), mul_comm]; exact h

theorem v584265 (hδ : v090508 2 w δ) (h2 : w 2 < 1) (w739633 : (2 : F) ≠ 0) {t : F} (ht : w476491 w t)
    {g a b r a' b' r' : F} {M : Γ}
    (ha' : w a' ^ 2 ≤ M) (hb' : w t * w b' ^ 2 ≤ M) (hr : w r ≤ M) (hr' : w r' ≤ M)
    (hg : g = a ^ 2 + t * b ^ 2 + 2 * r) (hg' : g = a' ^ 2 + t * b' ^ 2 + 2 * r') :
    w (val δ t g a b r - val δ t g a' b' r') ≤ w 2 * M ^ 2 := by
  have h21 : w 2 ≤ 1 := h2.le
  obtain ⟨x, rfl⟩ : ∃ x, a = a' + x := ⟨a - a', by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = b' + y := ⟨b - b', by ring⟩
  obtain ⟨s, rfl⟩ : ∃ s, r' = r + s + a' * x + t * b' * y := ⟨r' - r - a' * x - t * b' * y, by ring⟩
  have hxy : x ^ 2 + t * y ^ 2 = 2 * s := by linear_combination hg' - hg
  obtain ⟨hx, hy, hs⟩ := w757464 h2 w739633 ht ha' hb' hr hr' hxy
  have hε0 := w141970 hδ h2 (g := g) ha' hb' hr hx hy hs hxy
  have hD0 := w651501 hδ h2 ha' hb' hr' hg'
  have hM : w 2 * M ≤ M := w548029 h21 le_rfl
  have w755455 : w x ^ 2 ≤ M := hx.trans hM
  have w167360 : w t * w y ^ 2 ≤ M := hy.trans hM
  have hax : w a' * w x ≤ M := w084810 ha' w755455
  have hby : w t * w b' * w y ≤ M := w345195 hb' w167360
  have hu : w (a' * x + t * b' * y) ≤ M :=
    Valuation.map_add_le w (by rwa [map_mul]) (by rwa [map_mul, map_mul])
  unfold val
  obtain ⟨ε, w359727⟩ : ∃ ε, v231836 δ t g (a' + x) (b' + y) r =
      v231836 δ t g a' b' (r + s + a' * x + t * b' * y) + 2 * (a' * x + t * b' * y) + ε :=
    ⟨_, (add_sub_cancel _ _).symm⟩
  have hε : w (ε / 2) ≤ w 2 * M := by
    refine w524889 w739633 ?_
    have : v231836 δ t g (a' + x) (b' + y) r - v231836 δ t g a' b' (r + s + a' * x + t * b' * y)
      - 2 * (a' * x + t * b' * y) = ε := by rw [w359727]; ring
    rwa [this] at hε0
  rw [w359727]
  generalize v231836 δ t g a' b' (r + s + a' * x + t * b' * y) = D at hD0 ⊢
  have hD : w (D / 2) ≤ M := w524889 w739633 hD0
  have key : w (2 * (D / 2) * (a' * x + t * b' * y) + 2 * (D / 2) * (ε / 2) + a' ^ 2 * x ^ 2 +
      2 * (a' * x) * (t * b' * y) + (t * b' ^ 2) * (t * y ^ 2) +
      2 * (a' * x + t * b' * y) * (ε / 2) + (ε / 2) ^ 2 +
      2 * a' ^ 2 * (t * b' * y) + 2 * (a' * x) * (t * b' ^ 2) + 2 * (a' * x) * (t * b' * y) +
      a' ^ 2 * (t * y ^ 2) + x ^ 2 * (t * b' ^ 2) + x ^ 2 * (t * y ^ 2) +
      2 * (a' * x) * (t * b' * y) + 2 * (a' * x) * (t * y ^ 2) + 2 * (t * b' * y) * x ^ 2)
      ≤ w 2 * M ^ 2 := by
    have hb2 : w t * w b' ^ 2 ≤ M := hb'
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact w456038 hD hu
    · rw [map_mul, map_mul]; exact w824431 h21 hD hε
    · simp only [map_mul, map_pow]; exact w475049 ha' hx
    · simp only [map_mul]; exact w456038 hax hby
    · simp only [map_mul, map_pow]; exact w475049 hb2 hy
    · rw [map_mul, map_mul]; exact w824431 h21 hu hε
    · rw [map_pow, sq]; exact w353047 h21 hε hε
    · simp only [map_mul, map_pow]; exact w456038 ha' hby
    · simp only [map_mul, map_pow]; exact w456038 hax hb2
    · simp only [map_mul]; exact w456038 hax hby
    · simp only [map_mul, map_pow]; exact w475049 ha' hy
    · simp only [map_mul, map_pow]; exact w303567 hx hb2
    · simp only [map_mul, map_pow]; exact w353047 h21 (hx.trans le_rfl) hy
    · simp only [map_mul]; exact w456038 hax hby
    · simp only [map_mul, map_pow]; exact w824431 h21 hax hy
    · simp only [map_mul, map_pow]; exact w824431 h21 hby hx
  convert key using 2
  field_simp
  ring

theorem w140935 (hδ : v090508 2 w δ) (x : F) : w (δ (-x) + δ x) ≤ w 2 * w x := by
  have h0 : δ 0 = 0 := by
    have := w887742 hδ 0 0
    simp only [map_zero, mul_zero, zero_mul, sub_zero] at this
    simpa using this
  have := w514313 hδ x (-x)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
  rw [← Valuation.map_neg]; convert this using 2; ring

theorem ad (hδ : v090508 2 w δ) (h2 : w 2 < 1) {t g h a1 w747348 r1 a2 w583709 r2 : F} {M : Γ}
    (w350689 : w a1 ^ 2 ≤ M) (hb1 : w t * w w747348 ^ 2 ≤ M) (hr1 : w r1 ≤ M)
    (w158765 : w a2 ^ 2 ≤ M) (hb2 : w t * w w583709 ^ 2 ≤ M) (w367731 : w r2 ≤ M) :
    w (v231836 δ t (g + h) (a1 + a2) (w747348 + w583709) (r1 + r2 + -(a1 * a2 + t * w747348 * w583709)) -
      (δ (g + h) - δ g - δ h) - v231836 δ t g a1 w747348 r1 - v231836 δ t h a2 w583709 r2 -
      2 * (a1 * a2 + t * w747348 * w583709)) ≤ w 2 * (w 2 * M) := by
  have h21 : w 2 ≤ 1 := h2.le
  have hm : max (w a1) (w a2) ^ 2 ≤ M := w246147 w350689 w158765
  have hm' : w t * max (w w747348) (w w583709) ^ 2 ≤ M := w972178 hb1 hb2
  have w824370 : w a1 * w a2 ≤ M := w084810 w350689 w158765
  have w917417 : w t * w w747348 * w w583709 ≤ M := w345195 hb1 hb2
  have w988971 : w (a1 * a2) ≤ M := by rwa [map_mul]
  have hbb' : w (t * w747348 * w583709) ≤ M := by rwa [map_mul, map_mul]
  have hp : w (a1 * a2 + t * w747348 * w583709) ≤ M := Valuation.map_add_le w w988971 hbb'
  have w227885 : w (r1 + r2) ≤ M := Valuation.map_add_le w hr1 w367731
  have w503105 : ∀ {X : Γ}, X ≤ M → w 2 * X ≤ w 2 * M := fun h => by gcongr
  have e : v231836 δ t (g + h) (a1 + a2) (w747348 + w583709) (r1 + r2 + -(a1 * a2 + t * w747348 * w583709)) -
      (δ (g + h) - δ g - δ h) - v231836 δ t g a1 w747348 r1 - v231836 δ t h a2 w583709 r2 -
      2 * (a1 * a2 + t * w747348 * w583709) =
      (-(2 * (a1 + a2))) * (δ (a1 + a2) - δ a1 - δ a2) +
      (-(2 * t * (w747348 + w583709))) * (δ (w747348 + w583709) - δ w747348 - δ w583709) +
      (-2) * (δ (r1 + r2) - δ r1 - δ r2) + 2 * (δ (a1 * a2) - a1 * δ a2 - a2 * δ a1) +
      (2 * w583709) * (δ (t * w747348) - t * δ w747348 - w747348 * δ t) +
      2 * (δ (t * w747348 * w583709) - t * w747348 * δ w583709 - w583709 * δ (t * w747348)) +
      2 * (δ (a1 * a2 + t * w747348 * w583709) - δ (a1 * a2) - δ (t * w747348 * w583709)) +
      (-2) * (δ (-(a1 * a2 + t * w747348 * w583709)) + δ (a1 * a2 + t * w747348 * w583709)) +
      (-2) * (δ (r1 + r2 + -(a1 * a2 + t * w747348 * w583709)) - δ (r1 + r2) -
        δ (-(a1 * a2 + t * w747348 * w583709))) := by
    unfold v231836; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · refine v325187 (w514313 hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, mul_assoc]; gcongr
    exact w084810 ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans hm) hm
  · refine v325187 (w514313 hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, map_mul, mul_assoc, mul_assoc]; gcongr
    rw [← mul_assoc]
    refine w345195 ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (Valuation.map_add w _ _) 2)).trans hm') hm'
  · refine v325187 (w514313 hδ _ _) ?_
    rw [Valuation.map_neg]; exact w503105 (max_le hr1 w367731)
  · exact v325187 (w887742 hδ _ _) (w503105 w824370)
  · refine v325187 (w887742 hδ _ _) ?_
    rw [map_mul, mul_assoc]; gcongr
    calc w w583709 * (w t * w w747348) = w t * w w747348 * w w583709 := mul_comm _ _
      _ ≤ M := w917417
  · refine v325187 (w887742 hδ _ _) (w503105 ?_)
    rwa [map_mul]
  · exact v325187 (w514313 hδ _ _) (w503105 (max_le w988971 hbb'))
  · refine v325187 (w140935 hδ _) ?_
    rw [Valuation.map_neg]; exact w503105 hp
  · refine v325187 (w514313 hδ _ _) ?_
    rw [Valuation.map_neg]; exact w503105 (max_le w227885 (by rwa [Valuation.map_neg]))

theorem w420974 (hδ : v090508 2 w δ) (h2 : w 2 < 1) (w739633 : (2 : F) ≠ 0) {t g h a1 w747348 r1 a2 w583709 r2 : F}
    {M : Γ} (w350689 : w a1 ^ 2 ≤ M) (hb1 : w t * w w747348 ^ 2 ≤ M) (hr1 : w r1 ≤ M)
    (w158765 : w a2 ^ 2 ≤ M) (hb2 : w t * w w583709 ^ 2 ≤ M) (w367731 : w r2 ≤ M)
    (hg : g = a1 ^ 2 + t * w747348 ^ 2 + 2 * r1) (hh : h = a2 ^ 2 + t * w583709 ^ 2 + 2 * r2) :
    w (val δ t (g + h) (a1 + a2) (w747348 + w583709) (r1 + r2 + -(a1 * a2 + t * w747348 * w583709)) -
      val δ t g a1 w747348 r1 - val δ t h a2 w583709 r2 - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤
      w 2 * M ^ 2 := by
  have h21 : w 2 ≤ 1 := h2.le
  have hE := ad (g := g) (h := h) hδ h2 w350689 hb1 hr1 w158765 hb2 w367731
  have hD1 := w651501 hδ h2 w350689 hb1 hr1 hg
  have w750152 := w651501 hδ h2 w158765 hb2 w367731 hh
  have w554030 : ∀ {a b r : F}, w a ^ 2 ≤ M → w t * w b ^ 2 ≤ M → w r ≤ M →
      w (a ^ 2 + t * b ^ 2 + 2 * r) ≤ M := fun ha hb hr =>
    Valuation.map_add_le w (Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
      (by rw [map_mul]; exact w548029 h21 hr)
  have w512847 : w (δ (g + h) - δ g - δ h) ≤ w 2 * M := (w514313 hδ g h).trans (by
    gcongr; exact max_le (hg ▸ w554030 w350689 hb1 hr1) (hh ▸ w554030 w158765 hb2 w367731))
  have w824370 : w a1 * w a2 ≤ M := w084810 w350689 w158765
  have w917417 : w t * w w747348 * w w583709 ≤ M := w345195 hb1 hb2
  have hp : w (a1 * a2 + t * w747348 * w583709) ≤ M :=
    Valuation.map_add_le w (by rwa [map_mul]) (by rwa [map_mul, map_mul])
  unfold val
  obtain ⟨ε, w359727⟩ : ∃ ε, v231836 δ t (g + h) (a1 + a2) (w747348 + w583709) (r1 + r2 + -(a1 * a2 + t * w747348 * w583709)) =
      (δ (g + h) - δ g - δ h) + v231836 δ t g a1 w747348 r1 + v231836 δ t h a2 w583709 r2 +
      2 * (a1 * a2 + t * w747348 * w583709) + ε := ⟨_, (add_sub_cancel _ _).symm⟩
  have hε : w (ε / 2) ≤ w 2 * M := by
    refine w524889 w739633 ?_
    have : v231836 δ t (g + h) (a1 + a2) (w747348 + w583709) (r1 + r2 + -(a1 * a2 + t * w747348 * w583709)) -
      (δ (g + h) - δ g - δ h) - v231836 δ t g a1 w747348 r1 - v231836 δ t h a2 w583709 r2 -
      2 * (a1 * a2 + t * w747348 * w583709) = ε := by rw [w359727]; ring
    rwa [this] at hE
  rw [w359727]
  generalize v231836 δ t g a1 w747348 r1 = D1 at hD1 ⊢
  generalize v231836 δ t h a2 w583709 r2 = D2 at w750152 ⊢
  generalize δ (g + h) - δ g - δ h = Z at w512847 ⊢
  subst hg hh
  have hα := w524889 w739633 w512847
  have he1 := w524889 w739633 hD1
  have w441559 := w524889 w739633 w750152
  have key : w (2 * (Z / 2) * (D1 / 2) + 2 * (Z / 2) * (D2 / 2) +
      2 * (Z / 2) * (a1 * a2 + t * w747348 * w583709) + 2 * (Z / 2) * (ε / 2) + 2 * (D1 / 2) * (D2 / 2) +
      2 * (D1 / 2) * (a1 * a2 + t * w747348 * w583709) + 2 * (D1 / 2) * (ε / 2) +
      2 * (D2 / 2) * (a1 * a2 + t * w747348 * w583709) + 2 * (D2 / 2) * (ε / 2) +
      2 * (a1 * a2 + t * w747348 * w583709) * (ε / 2) + (ε / 2) ^ 2 +
      2 * a1 ^ 2 * (t * w747348 * w583709) + 2 * a2 ^ 2 * (t * w747348 * w583709) + 2 * (a1 * a2) * (t * w747348 ^ 2) +
      2 * (a1 * a2) * (t * w583709 ^ 2) + 2 * (a1 * a2) * (t * w747348 * w583709) +
      2 * (a1 * a2) * (t * w747348 * w583709) + 2 * (a1 * a2) * (t * w747348 * w583709) +
      2 * (-r2) * a1 ^ 2 + 2 * (-r2) * (t * w747348 ^ 2) + 2 * (-r1) * a2 ^ 2 +
      2 * (-r1) * (t * w583709 ^ 2) + 2 * (-(2 * r1)) * r2) ≤ w 2 * M ^ 2 := by
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact w456038 hα he1
    · rw [map_mul, map_mul]; exact w456038 hα w441559
    · rw [map_mul, map_mul]; exact w456038 hα hp
    · rw [map_mul, map_mul]; exact w824431 h21 hα hε
    · rw [map_mul, map_mul]; exact w456038 he1 w441559
    · rw [map_mul, map_mul]; exact w456038 he1 hp
    · rw [map_mul, map_mul]; exact w824431 h21 he1 hε
    · rw [map_mul, map_mul]; exact w456038 w441559 hp
    · rw [map_mul, map_mul]; exact w824431 h21 w441559 hε
    · rw [map_mul, map_mul]; exact w824431 h21 hp hε
    · rw [map_pow, sq]; exact w353047 h21 hε hε
    · simp only [map_mul, map_pow]; exact w456038 w350689 w917417
    · simp only [map_mul, map_pow]; exact w456038 w158765 w917417
    · simp only [map_mul, map_pow]; exact w456038 w824370 hb1
    · simp only [map_mul, map_pow]; exact w456038 w824370 hb2
    · simp only [map_mul]; exact w456038 w824370 w917417
    · simp only [map_mul]; exact w456038 w824370 w917417
    · simp only [map_mul]; exact w456038 w824370 w917417
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact w456038 w367731 w350689
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact w456038 w367731 hb1
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact w456038 hr1 w158765
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact w456038 hr1 hb2
    · simp only [map_mul, Valuation.map_neg]; exact w456038 (w548029 h21 hr1) w367731
  convert key using 2
  field_simp
  ring

theorem w563822 {t a1 w747348 r1 a2 w583709 r2 : F} {w064955 M2 : Γ}
    (w350689 : w a1 ^ 2 ≤ w064955) (hb1 : w t * w w747348 ^ 2 ≤ w064955) (hr1 : w r1 ≤ w064955)
    (w158765 : w a2 ^ 2 ≤ M2) (hb2 : w t * w w583709 ^ 2 ≤ M2) (w367731 : w r2 ≤ M2) :
    w (a1 * a2) ^ 2 ≤ w064955 * M2 ∧ w (t * w747348 * w583709) ^ 2 ≤ w064955 * M2 ∧
    w (a1 * a2 + t * w747348 * w583709) ^ 2 ≤ w064955 * M2 ∧ w t * w (a1 * w583709) ^ 2 ≤ w064955 * M2 ∧
    w t * w (a2 * w747348) ^ 2 ≤ w064955 * M2 ∧ w t * w (a1 * w583709 + a2 * w747348) ^ 2 ≤ w064955 * M2 ∧
    w (a1 ^ 2 + t * w747348 ^ 2) ≤ w064955 ∧ w (a2 ^ 2 + t * w583709 ^ 2) ≤ M2 ∧
    w (a1 * a2 * (t * w747348 * w583709)) ≤ w064955 * M2 ∧
    w (r1 * (a2 ^ 2 + t * w583709 ^ 2) + r2 * (a1 ^ 2 + t * w747348 ^ 2) + (r1 * r2 + r1 * r2) +
      -(a1 * a2 * (t * w747348 * w583709) + a1 * a2 * (t * w747348 * w583709))) ≤ w064955 * M2 := by
  have hu2 : w (a1 * a2) ^ 2 ≤ w064955 * M2 := by rw [map_mul, mul_pow]; exact mul_le_mul' w350689 w158765
  have w291978 : w (t * w747348 * w583709) ^ 2 ≤ w064955 * M2 := by
    rw [map_mul, map_mul]
    calc (w t * w w747348 * w w583709) ^ 2 = (w t * w w747348 ^ 2) * (w t * w w583709 ^ 2) := by
          simp only [sq]; ac_rfl
      _ ≤ w064955 * M2 := mul_le_mul' hb1 hb2
  have w304552 : w t * w (a1 * w583709) ^ 2 ≤ w064955 * M2 := by
    rw [map_mul, mul_pow]
    calc w t * (w a1 ^ 2 * w w583709 ^ 2) = w a1 ^ 2 * (w t * w w583709 ^ 2) := mul_left_comm _ _ _
      _ ≤ w064955 * M2 := mul_le_mul' w350689 hb2
  have hn2 : w t * w (a2 * w747348) ^ 2 ≤ w064955 * M2 := by
    rw [map_mul, mul_pow, mul_comm w064955]
    calc w t * (w a2 ^ 2 * w w747348 ^ 2) = w a2 ^ 2 * (w t * w w747348 ^ 2) := mul_left_comm _ _ _
      _ ≤ M2 * w064955 := mul_le_mul' w158765 hb1
  have hS : ∀ {a b : F} {N : Γ}, w a ^ 2 ≤ N → w t * w b ^ 2 ≤ N → w (a ^ 2 + t * b ^ 2) ≤ N :=
    fun ha hb => Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow])
  have hY : w (a1 * a2 * (t * w747348 * w583709)) ≤ w064955 * M2 := by rw [map_mul]; exact w084810 hu2 w291978
  have w227885 : w (r1 * r2) ≤ w064955 * M2 := by rw [map_mul]; exact mul_le_mul' hr1 w367731
  refine ⟨hu2, w291978, (pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans
    (w246147 hu2 w291978), w304552, hn2, (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
    (Valuation.map_add w _ _) 2)).trans (w972178 w304552 hn2), hS w350689 hb1, hS w158765 hb2, hY, ?_⟩
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_)
    (Valuation.map_add_le w w227885 w227885)) ?_
  · rw [map_mul]; exact mul_le_mul' hr1 (hS w158765 hb2)
  · rw [map_mul, mul_comm w064955]; exact mul_le_mul' w367731 (hS w350689 hb1)
  · rw [Valuation.map_neg]; exact Valuation.map_add_le w hY hY

theorem w330328 {A B M : Γ} (e : A = w 2 * B) (h : B ≤ M) : A ≤ w 2 * M := by
  rw [e]; gcongr

theorem w457948 (hδ : v090508 2 w δ) (h2 : w 2 < 1) {t g h a1 w747348 r1 a2 w583709 r2 : F} {w064955 M2 : Γ}
    (w350689 : w a1 ^ 2 ≤ w064955) (hb1 : w t * w w747348 ^ 2 ≤ w064955) (hr1 : w r1 ≤ w064955)
    (w158765 : w a2 ^ 2 ≤ M2) (hb2 : w t * w w583709 ^ 2 ≤ M2) (w367731 : w r2 ≤ M2)
    (hg : g = a1 ^ 2 + t * w747348 ^ 2 + 2 * r1) (hh : h = a2 ^ 2 + t * w583709 ^ 2 + 2 * r2) :
    w (v231836 δ t (g * h) (a1 * a2 + t * w747348 * w583709) (a1 * w583709 + a2 * w747348)
      (r1 * (a2 ^ 2 + t * w583709 ^ 2) + r2 * (a1 ^ 2 + t * w747348 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * w747348 * w583709) + a1 * a2 * (t * w747348 * w583709))) -
      (δ (g * h) - g * δ h - h * δ g) - g * v231836 δ t h a2 w583709 r2 - h * v231836 δ t g a1 w747348 r1) ≤
      w 2 * (w 2 * (w064955 * M2)) := by
  have h21 : w 2 ≤ 1 := h2.le
  obtain ⟨hu2, w291978, w773225, w304552, hn2, w924906, hS1, hS2, hY, -⟩ := w563822 w350689 hb1 hr1 w158765 hb2 w367731
  have huv : w (a1 * a2) * w (t * w747348 * w583709) ≤ w064955 * M2 := w084810 hu2 w291978
  have w227885 : w (r1 * r2) ≤ w064955 * M2 := by rw [map_mul]; exact mul_le_mul' hr1 w367731
  have hX1 : w (r1 * (a2 ^ 2 + t * w583709 ^ 2)) ≤ w064955 * M2 := by
    rw [map_mul]; exact mul_le_mul' hr1 hS2
  have hX2 : w (r2 * (a1 ^ 2 + t * w747348 ^ 2)) ≤ w064955 * M2 := by
    rw [map_mul, mul_comm w064955]; exact mul_le_mul' w367731 hS1
  have w555566 : w (r1 * r2 + r1 * r2) ≤ w064955 * M2 := Valuation.map_add_le w w227885 w227885
  have w294601 : w (a1 * a2 * (t * w747348 * w583709) + a1 * a2 * (t * w747348 * w583709)) ≤ w064955 * M2 :=
    Valuation.map_add_le w hY hY
  have w666438 := Valuation.map_add_le w hX1 hX2
  have w941156 := Valuation.map_add_le w w666438 w555566
  have w284504 : w (-(a1 * a2 * (t * w747348 * w583709) + a1 * a2 * (t * w747348 * w583709))) ≤ w064955 * M2 := by
    rwa [Valuation.map_neg]
  have w503105 : ∀ {X : Γ}, X ≤ w064955 * M2 → w 2 * X ≤ w 2 * (w064955 * M2) := fun h => by gcongr
  have w764238 : w (t * w747348) * w w583709 = w (t * w747348 * w583709) := (map_mul w _ _).symm
  have e : v231836 δ t (g * h) (a1 * a2 + t * w747348 * w583709) (a1 * w583709 + a2 * w747348)
      (r1 * (a2 ^ 2 + t * w583709 ^ 2) + r2 * (a1 ^ 2 + t * w747348 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * w747348 * w583709) + a1 * a2 * (t * w747348 * w583709))) -
      (δ (g * h) - g * δ h - h * δ g) - g * v231836 δ t h a2 w583709 r2 - h * v231836 δ t g a1 w747348 r1 =
      2 * (2 * (r1 * r2)) + 2 * (2 * (a1 * a2 * (t * w747348 * w583709))) +
      (-(2 * (a1 * a2 + t * w747348 * w583709))) *
        (δ (a1 * a2 + t * w747348 * w583709) - δ (a1 * a2) - δ (t * w747348 * w583709)) +
      (-(2 * (a1 * a2 + t * w747348 * w583709))) * (δ (a1 * a2) - a1 * δ a2 - a2 * δ a1) +
      (-(2 * (a1 * a2 + t * w747348 * w583709))) * (δ (t * w747348 * w583709) - t * w747348 * δ w583709 - w583709 * δ (t * w747348)) +
      (-(2 * (a1 * a2 + t * w747348 * w583709) * w583709)) * (δ (t * w747348) - t * δ w747348 - w747348 * δ t) +
      (-(2 * t * (a1 * w583709 + a2 * w747348))) * (δ (a1 * w583709 + a2 * w747348) - δ (a1 * w583709) - δ (a2 * w747348)) +
      (-(2 * t * (a1 * w583709 + a2 * w747348))) * (δ (a1 * w583709) - a1 * δ w583709 - w583709 * δ a1) +
      (-(2 * t * (a1 * w583709 + a2 * w747348))) * (δ (a2 * w747348) - a2 * δ w747348 - w747348 * δ a2) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * w583709 ^ 2) + r2 * (a1 ^ 2 + t * w747348 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * w747348 * w583709) + a1 * a2 * (t * w747348 * w583709))) -
        δ (r1 * (a2 ^ 2 + t * w583709 ^ 2) + r2 * (a1 ^ 2 + t * w747348 ^ 2) + (r1 * r2 + r1 * r2)) -
        δ (-(a1 * a2 * (t * w747348 * w583709) + a1 * a2 * (t * w747348 * w583709)))) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * w583709 ^ 2) + r2 * (a1 ^ 2 + t * w747348 ^ 2) + (r1 * r2 + r1 * r2)) -
        δ (r1 * (a2 ^ 2 + t * w583709 ^ 2) + r2 * (a1 ^ 2 + t * w747348 ^ 2)) - δ (r1 * r2 + r1 * r2)) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * w583709 ^ 2) + r2 * (a1 ^ 2 + t * w747348 ^ 2)) -
        δ (r1 * (a2 ^ 2 + t * w583709 ^ 2)) - δ (r2 * (a1 ^ 2 + t * w747348 ^ 2))) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * w583709 ^ 2)) - r1 * δ (a2 ^ 2 + t * w583709 ^ 2) -
        (a2 ^ 2 + t * w583709 ^ 2) * δ r1) +
      (-(2 * r1)) * (δ (a2 ^ 2 + t * w583709 ^ 2) - δ (a2 ^ 2) - δ (t * w583709 ^ 2)) +
      (-(2 * r1)) * (δ (a2 ^ 2) - a2 * δ a2 - a2 * δ a2) +
      (-(2 * r1)) * (δ (t * w583709 ^ 2) - t * δ (w583709 ^ 2) - w583709 ^ 2 * δ t) +
      (-(2 * r1 * t)) * (δ (w583709 ^ 2) - w583709 * δ w583709 - w583709 * δ w583709) +
      (-2) * (δ (r2 * (a1 ^ 2 + t * w747348 ^ 2)) - r2 * δ (a1 ^ 2 + t * w747348 ^ 2) -
        (a1 ^ 2 + t * w747348 ^ 2) * δ r2) +
      (-(2 * r2)) * (δ (a1 ^ 2 + t * w747348 ^ 2) - δ (a1 ^ 2) - δ (t * w747348 ^ 2)) +
      (-(2 * r2)) * (δ (a1 ^ 2) - a1 * δ a1 - a1 * δ a1) +
      (-(2 * r2)) * (δ (t * w747348 ^ 2) - t * δ (w747348 ^ 2) - w747348 ^ 2 * δ t) +
      (-(2 * r2 * t)) * (δ (w747348 ^ 2) - w747348 * δ w747348 - w747348 * δ w747348) +
      (-2) * (δ (r1 * r2 + r1 * r2) - δ (r1 * r2) - δ (r1 * r2)) +
      (-(2 * 2)) * (δ (r1 * r2) - r1 * δ r2 - r2 * δ r1) +
      (-2) * (δ (-(a1 * a2 * (t * w747348 * w583709) + a1 * a2 * (t * w747348 * w583709))) +
        δ (a1 * a2 * (t * w747348 * w583709) + a1 * a2 * (t * w747348 * w583709))) +
      2 * (δ (a1 * a2 * (t * w747348 * w583709) + a1 * a2 * (t * w747348 * w583709)) - δ (a1 * a2 * (t * w747348 * w583709)) -
        δ (a1 * a2 * (t * w747348 * w583709))) +
      (2 * 2) * (δ (a1 * a2 * (t * w747348 * w583709)) - a1 * a2 * δ (t * w747348 * w583709) -
        t * w747348 * w583709 * δ (a1 * a2)) +
      (2 * 2 * (a1 * a2)) * (δ (t * w747348 * w583709) - t * w747348 * δ w583709 - w583709 * δ (t * w747348)) +
      (2 * 2 * (a1 * a2) * w583709) * (δ (t * w747348) - t * δ w747348 - w747348 * δ t) +
      (2 * 2 * (t * w747348 * w583709)) * (δ (a1 * a2) - a1 * δ a2 - a2 * δ a1) := by
    subst hg hh; unfold v231836; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
    ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [map_mul, map_mul]; gcongr
  · rw [map_mul, map_mul]; gcongr
  · exact v325187 (w514313 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w084810 w773225 (w246147 hu2 w291978)))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w084810 w773225 hu2))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w084810 w773225 w291978))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w084810 w773225 w291978))
  · exact v325187 (w514313 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w345195 w924906 (w972178 w304552 hn2)))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w345195 w924906 w304552))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w345195 w924906 hn2))
  · exact v325187 (w514313 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le w941156 w284504))
  · exact v325187 (w514313 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le w666438 w555566))
  · exact v325187 (w514313 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le hX1 hX2))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 hS2))
  · exact v325187 (w514313 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 (max_le (by rwa [map_pow] : w (a2 ^ 2) ≤ M2) (by rwa [map_mul,
    map_pow] : w (t * w583709 ^ 2) ≤ M2))))
  · exact v325187 (w480173 hδ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    (mul_le_mul' hr1 w158765))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 hb2))
  · exact v325187 (w480173 hδ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    (mul_le_mul' hr1 hb2))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' w367731 hS1).trans_eq (mul_comm _ _)))
  · exact v325187 (w514313 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' w367731 (max_le (by rwa [map_pow] : w (a1 ^ 2) ≤ w064955) (by rwa [map_mul,
    map_pow] : w (t * w747348 ^ 2) ≤ w064955))).trans_eq (mul_comm _ _)))
  · exact v325187 (w480173 hδ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    ((mul_le_mul' w367731 w350689).trans_eq (mul_comm _ _)))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' w367731 hb1).trans_eq (mul_comm _ _)))
  · exact v325187 (w480173 hδ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    ((mul_le_mul' w367731 hb1).trans_eq (mul_comm _ _)))
  · exact v325187 (w514313 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le w227885 w227885))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w548029 h21 (mul_le_mul' hr1 w367731)))
  · exact v325187 (w140935 hδ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) w294601)
  · exact v325187 (w514313 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le hY hY))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w548029 h21 huv))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w548029 h21 huv))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w548029 h21 huv))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w548029 h21 huv))

theorem w708584 (hδ : v090508 2 w δ) (h2 : w 2 < 1) (w739633 : (2 : F) ≠ 0) {t g h a1 w747348 r1 a2 w583709 r2 : F}
    {w064955 M2 : Γ} (w350689 : w a1 ^ 2 ≤ w064955) (hb1 : w t * w w747348 ^ 2 ≤ w064955) (hr1 : w r1 ≤ w064955)
    (w158765 : w a2 ^ 2 ≤ M2) (hb2 : w t * w w583709 ^ 2 ≤ M2) (w367731 : w r2 ≤ M2)
    (hg : g = a1 ^ 2 + t * w747348 ^ 2 + 2 * r1) (hh : h = a2 ^ 2 + t * w583709 ^ 2 + 2 * r2) :
    w (val δ t (g * h) (a1 * a2 + t * w747348 * w583709) (a1 * w583709 + a2 * w747348)
      (r1 * (a2 ^ 2 + t * w583709 ^ 2) + r2 * (a1 ^ 2 + t * w747348 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * w747348 * w583709) + a1 * a2 * (t * w747348 * w583709))) -
      g ^ 2 * val δ t h a2 w583709 r2 - h ^ 2 * val δ t g a1 w747348 r1 -
      ((δ (g * h) - g * δ h - h * δ g) / 2) ^ 2) ≤ w 2 * (w064955 * M2) ^ 2 := by
  have h21 : w 2 ≤ 1 := h2.le
  obtain ⟨hu2, w291978, -, w304552, hn2, -, hS1, hS2, hY, -⟩ := w563822 w350689 hb1 hr1 w158765 hb2 w367731
  have hE := w457948 (g := g) (h := h) hδ h2 w350689 hb1 hr1 w158765 hb2 w367731 hg hh
  have hD1 := w651501 hδ h2 w350689 hb1 hr1 hg
  have w750152 := w651501 hδ h2 w158765 hb2 w367731 hh
  have w554030 : ∀ {a b r : F} {N : Γ}, w a ^ 2 ≤ N → w t * w b ^ 2 ≤ N → w r ≤ N →
      w (a ^ 2 + t * b ^ 2 + 2 * r) ≤ N := fun ha hb hr =>
    Valuation.map_add_le w (Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
      (by rw [map_mul]; exact w548029 h21 hr)
  have w316762 : w g ≤ w064955 := hg ▸ w554030 w350689 hb1 hr1
  have w291673 : w h ≤ M2 := hh ▸ w554030 w158765 hb2 w367731
  have w512847 : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w064955 * M2) :=
    (w887742 hδ g h).trans (by gcongr)
  unfold val
  obtain ⟨ε, w359727⟩ : ∃ ε, v231836 δ t (g * h) (a1 * a2 + t * w747348 * w583709) (a1 * w583709 + a2 * w747348)
      (r1 * (a2 ^ 2 + t * w583709 ^ 2) + r2 * (a1 ^ 2 + t * w747348 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * w747348 * w583709) + a1 * a2 * (t * w747348 * w583709))) =
      (δ (g * h) - g * δ h - h * δ g) + g * v231836 δ t h a2 w583709 r2 + h * v231836 δ t g a1 w747348 r1 + ε :=
    ⟨_, (add_sub_cancel _ _).symm⟩
  have hε : w (ε / 2) ≤ w 2 * (w064955 * M2) := by
    refine w524889 w739633 ?_
    have : v231836 δ t (g * h) (a1 * a2 + t * w747348 * w583709) (a1 * w583709 + a2 * w747348)
      (r1 * (a2 ^ 2 + t * w583709 ^ 2) + r2 * (a1 ^ 2 + t * w747348 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * w747348 * w583709) + a1 * a2 * (t * w747348 * w583709))) -
      (δ (g * h) - g * δ h - h * δ g) - g * v231836 δ t h a2 w583709 r2 - h * v231836 δ t g a1 w747348 r1 = ε := by
      rw [w359727]; ring
    rwa [this] at hE
  rw [w359727]
  generalize v231836 δ t g a1 w747348 r1 = D1 at hD1 ⊢
  generalize v231836 δ t h a2 w583709 r2 = D2 at w750152 ⊢
  generalize δ (g * h) - g * δ h - h * δ g = Z at w512847 ⊢
  have hα := w524889 w739633 w512847
  have he1 := w524889 w739633 hD1
  have w441559 := w524889 w739633 w750152
  have hg2 : w (g * (D2 / 2)) ≤ w064955 * M2 := by rw [map_mul]; exact mul_le_mul' w316762 w441559
  have w420040 : w (h * (D1 / 2)) ≤ w064955 * M2 := by
    rw [map_mul, mul_comm w064955]; exact mul_le_mul' w291673 he1
  have w544475 : w (t * (a1 * w583709) ^ 2) ≤ w064955 * M2 := by rwa [map_mul, map_pow]
  have w398051 : w (t * (a2 * w747348) ^ 2) ≤ w064955 * M2 := by rwa [map_mul, map_pow]
  have hmn : w (t * (a1 * w583709) * (a2 * w747348)) ≤ w064955 * M2 := by
    rw [map_mul, map_mul]; exact w345195 w304552 hn2
  have w469982 : w ((a1 * a2) ^ 2) ≤ w064955 * M2 := by rwa [map_pow]
  have w195533 : w ((t * w747348 * w583709) ^ 2) ≤ w064955 * M2 := by rwa [map_pow]
  have key : w (2 * (a1 * a2 * (t * w747348 * w583709)) * (t * (a1 * w583709) ^ 2) +
      2 * (a1 * a2 * (t * w747348 * w583709)) * (t * (a2 * w747348) ^ 2) +
      2 * (a1 * a2) ^ 2 * (t * (a1 * w583709) * (a2 * w747348)) +
      2 * (t * w747348 * w583709) ^ 2 * (t * (a1 * w583709) * (a2 * w747348)) +
      2 * (-(r1 * a2 ^ 2)) * (2 * (a1 ^ 2 + t * w747348 ^ 2) * (t * w583709 ^ 2)) +
      2 * (-(r1 * a2 ^ 2)) * (2 * r1 * (t * w583709 ^ 2)) +
      2 * (-(r2 * a1 ^ 2)) * (2 * (a2 ^ 2 + t * w583709 ^ 2) * (t * w747348 ^ 2)) +
      2 * (-(r2 * a1 ^ 2)) * (2 * r2 * (t * w747348 ^ 2)) +
      2 * (Z / 2) * (g * (D2 / 2)) + 2 * (Z / 2) * (h * (D1 / 2)) + 2 * (Z / 2) * (ε / 2) +
      2 * (g * (D2 / 2)) * (h * (D1 / 2)) + 2 * (g * (D2 / 2)) * (ε / 2) +
      2 * (h * (D1 / 2)) * (ε / 2) + (ε / 2) ^ 2) ≤ w 2 * (w064955 * M2) ^ 2 := by
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact w456038 hY w544475
    · rw [map_mul, map_mul]; exact w456038 hY w398051
    · rw [map_mul, map_mul]; exact w456038 w469982 hmn
    · rw [map_mul, map_mul]; exact w456038 w195533 hmn
    · rw [map_mul, map_mul]
      refine w824431 h21 (by rw [Valuation.map_neg, map_mul, map_pow]; exact mul_le_mul' hr1 w158765) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc]; gcongr
    · rw [map_mul, map_mul]
      refine w824431 h21 (by rw [Valuation.map_neg, map_mul, map_pow]; exact mul_le_mul' hr1 w158765) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc]; gcongr
    · rw [map_mul, map_mul]
      refine w824431 h21 (by
        rw [Valuation.map_neg, map_mul, map_pow, mul_comm w064955]; exact mul_le_mul' w367731 w350689) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc, mul_comm w064955]; gcongr
    · rw [map_mul, map_mul]
      refine w824431 h21 (by
        rw [Valuation.map_neg, map_mul, map_pow, mul_comm w064955]; exact mul_le_mul' w367731 w350689) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc, mul_comm w064955]; gcongr
    · rw [map_mul, map_mul]; exact w456038 hα hg2
    · rw [map_mul, map_mul]; exact w456038 hα w420040
    · rw [map_mul, map_mul]; exact w824431 h21 hα hε
    · rw [map_mul, map_mul]; exact w456038 hg2 w420040
    · rw [map_mul, map_mul]; exact w824431 h21 hg2 hε
    · rw [map_mul, map_mul]; exact w824431 h21 w420040 hε
    · rw [map_pow, sq]; exact w353047 h21 hε hε
  convert key using 2
  subst hg hh
  field_simp
  ring

theorem v044035 : w546351 := by
  intro K F _ _ _ _ _ D u _ w δ t h2 hδ ht
  have w739633 : (2 : F) ≠ 0 := by
    have := charZero_of_injective_algebraMap (algebraMap K F).injective
    exact two_ne_zero
  have h21 : w 2 ≤ 1 := h2.le
  choose A B R w554030 hA hB hR using w248529 h2 w739633 ht
  refine ⟨fun g => val δ t g (A g) (B g) (R g), { bound := ?_, add := ?_, mul := ?_ }⟩
  · intro g
    refine Valuation.map_add_le w ?_ ?_
    · rw [map_mul, map_mul, map_pow, map_pow, mul_assoc, sq (w g)]
      exact mul_le_mul' (hA g) (hB g)
    · rw [map_pow]
      exact pow_le_pow_left₀ zero_le (w524889 w739633 (w651501 hδ h2 (hA g) (hB g) (hR g) (w554030 g))) 2
  · intro g h
    set M := max (w g) (w h)
    have w412269 := (hA g).trans (le_max_left (w g) (w h))
    have w774495 := (hB g).trans (le_max_left (w g) (w h))
    have w510753 := (hR g).trans (le_max_left (w g) (w h))
    have w877789 := (hA h).trans (le_max_right (w g) (w h))
    have w956954 := (hB h).trans (le_max_right (w g) (w h))
    have w156232 := (hR h).trans (le_max_right (w g) (w h))
    have hs : g + h = (A g + A h) ^ 2 + t * (B g + B h) ^ 2 +
        2 * (R g + R h + -(A g * A h + t * B g * B h)) := by
      linear_combination w554030 g + w554030 h
    have w347094 : w (R g + R h + -(A g * A h + t * B g * B h)) ≤ M := by
      refine Valuation.map_add_le w (Valuation.map_add_le w w510753 w156232) ?_
      rw [Valuation.map_neg]
      exact Valuation.map_add_le w (by rw [map_mul]; exact w084810 w412269 w877789)
        (by rw [map_mul, map_mul]; exact w345195 w774495 w956954)
    have hu := v584265 hδ h2 w739633 ht
      ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans (w246147 w412269 w877789))
      ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2)).trans
        (w972178 w774495 w956954))
      ((hR (g + h)).trans (Valuation.map_add w g h)) w347094 (w554030 (g + h)) hs
    have w573381 := w420974 hδ h2 w739633 w412269 w774495 w510753 w877789 w956954 w156232 (w554030 g) (w554030 h)
    have := Valuation.map_add_le w hu w573381
    convert this using 2
    ring
  · intro g h
    obtain ⟨-, -, w773225, -, -, w924906, -, -, -, w347094⟩ := w563822 (hA g) (hB g) (hR g) (hA h) (hB h) (hR h)
    have hs : g * h = (A g * A h + t * B g * B h) ^ 2 + t * (A g * B h + A h * B g) ^ 2 +
        2 * (R g * (A h ^ 2 + t * B h ^ 2) + R h * (A g ^ 2 + t * B g ^ 2) +
          (R g * R h + R g * R h) +
          -(A g * A h * (t * B g * B h) + A g * A h * (t * B g * B h))) := by
      linear_combination h * w554030 g + (A g ^ 2 + t * B g ^ 2 + 2 * R g) * w554030 h
    have hu := v584265 hδ h2 w739633 ht w773225 w924906 ((hR (g * h)).trans_eq (map_mul w g h)) w347094
      (w554030 (g * h)) hs
    have w573381 := w708584 hδ h2 w739633 (hA g) (hB g) (hR g) (hA h) (hB h) (hR h) (w554030 g) (w554030 h)
    have := Valuation.map_add_le w hu w573381
    convert this using 2
    ring

end w624800

theorem w624800 : w546351 := by
  exact w439130.w559789.w624800.v044035

end w439130.w559789
