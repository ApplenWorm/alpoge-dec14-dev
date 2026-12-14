module
public import P.M04412

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V.v756704

variable {G : ℕ → ℕ}

private theorem w424165 (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem w496146 (hG : w767388 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (fun b => w424165 hG b) hij b).trans (hG.1.iterate j hb)

private theorem v119957 (hG : w767388 G) {i j b b' x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  hx.trans (w496146 hG hij hb)

private theorem w552700 (hG : w767388 G) (i b : ℕ) : (G^[i] b + 2) ^ 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

private theorem w877084 (hG : w767388 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b := by
  have hx' := v119957 hG hx (le_max_left i j) le_rfl
  have hy' := v119957 hG hy (le_max_right i j) le_rfl
  have := w552700 hG (max i j) b
  nlinarith

private theorem w475500 (hG : w767388 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b := by
  have hx' := v119957 hG hx (le_max_left i j) le_rfl
  have hy' := v119957 hG hy (le_max_right i j) le_rfl
  have := w552700 hG (max i j) b
  nlinarith [Nat.mul_le_mul hx' hy']

private theorem w466590 (hG : w767388 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b := by
  have hx' := v119957 hG hx (le_max_left i j) le_rfl
  have hy' := v119957 hG hy (le_max_right i j) le_rfl
  rw [Function.iterate_succ_apply']
  calc x ^ y ≤ (G^[max i j] b + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (G^[max i j] b + 2) ^ (G^[max i j] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := hG.2 _

private theorem w929410 (hG : w767388 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    max x y ≤ G^[max i j] b :=
  max_le (v119957 hG hx (le_max_left i j) le_rfl)
    (v119957 hG hy (le_max_right i j) le_rfl)

private theorem w353570 (hG : w767388 G) {k : ℕ} (hk : k ≤ 6 ^ 6) (b : ℕ) : k ≤ G^[2] b := by
  have h4 : 4 ≤ G b :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b
  exact hk.trans ((hG.2 4).trans (hG.1 h4))

private theorem w282860 {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {x y : ℝ}
    {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω x) (h : x ≤ y) : Q ∈ w271546 p dep K ω y := by
  rw [w271546, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => le_trans (hQ ha) h

private theorem w930468 {p : ℕ} {z : ℤ} (hz : z ≠ 0) (h : z.natAbs < p) :
    ¬ (p : ℤ) ∣ z := by
  intro hd
  have hd' := Int.natAbs_dvd_natAbs.2 hd
  rw [Int.natAbs_natCast] at hd'
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hz) hd') (not_le.2 h)

theorem w206210 : w807164 := by
  intro hom loc G G' hGG' univ γ Φ B _ _ _ s 𝓜 g hs w989108
  classical
  have hG := hGG'.1
  obtain ⟨g₁, ρ, w206356, hU⟩ := univ γ Φ B s 𝓜 g w989108
  have hsg : s ≤ G^[0] g := by have := w989108.1; simp only [Function.iterate_zero_apply]; omega
  have hBg : Fintype.card B ≤ G^[0] g := by
    have := w989108.1; simp only [Function.iterate_zero_apply]; omega
  have hg₁ : g₁ ≤ G^[1] g := (Nat.le_add_right _ _).trans w206356
  have hρ : ρ ≤ G^[1] g := (Nat.le_add_left _ _).trans w206356
  have hE := w475500 hG (w475500 hG (w475500 hG
    (w353570 hG (k := 100) (by norm_num) g) hBg) (w475500 hG (w877084 hG hρ
      (w353570 hG (k := 1) (by norm_num) g)) (w466590 hG hg₁ hsg)))
    (w466590 hG (w475500 hG (w475500 hG
      (w353570 hG (k := 2000) (by norm_num) g) hg₁)
      (w466590 hG hsg (w353570 hG (k := 3) (by norm_num) g))) hsg)
  have hc' : 100 * Fintype.card B * ((ρ + 1) * g₁ ^ s) * (2000 * g₁ * s ^ 3) ^ s < 2 ^ G^[6] g :=
    (v119957 hG hE (by norm_num) le_rfl).trans_lt Nat.lt_two_pow_self
  generalize w517777 : G^[6] g = C at hc'
  have hD {b : ℕ} (hb : g ≤ b) := w475500 hG (w475500 hG (w475500 hG
    (w353570 hG (k := 27) (by norm_num) b) (v119957 hG hg₁ le_rfl hb))
    (w466590 hG (v119957 hG hsg le_rfl hb) (w353570 hG (k := 2)
      (by norm_num) b)))
    (w475500 hG (w353570 hG (k := 4) (by norm_num) b)
      (v119957 hG w517777.ge le_rfl hb))
  refine ⟨27 * g₁ * s ^ 2 * (4 * C), 4 * C, ?_, fun l => ?_⟩
  · have w058356 := w877084 hG (hD le_rfl) (w475500 hG
      (w353570 hG (k := 4) (by norm_num) g) w517777.ge)
    exact (v119957 hG w058356 (by norm_num) le_rfl).trans (hGG'.2 g)
  have hl : g ≤ g + l := Nat.le_add_right g l
  have hll : l ≤ G^[0] (g + l) := by simp only [Function.iterate_zero_apply]; omega
  have w721173 := v119957 hG hsg le_rfl hl
  have w144644 := v119957 hG w517777.ge le_rfl hl
  have h1 := w353570 hG (k := 1) (by norm_num) (g + l)
  have h2 := w353570 hG (k := 2) (by norm_num) (g + l)
  have w885339 := w475500 hG (w353570 hG (k := 4) (by norm_num) (g + l)) w144644
  have w126279 := w466590 hG h2 hll
  have hW := w877084 hG (w475500 hG (w475500 hG w126279 w721173)
    (w877084 hG hll w885339)) w885339
  have hK := w929410 hG (w475500 hG w721173 (w877084 hG (w877084 hG hll w885339)
    h1)) (w929410 hG (w877084 hG (hD hl) (w475500 hG
      (w353570 hG (k := 4) (by norm_num) (g + l)) hW)) (w475500 hG h2 w126279))
  have w743212 := w877084 hG (w877084 hG (w877084 hG w126279 h1) hW) hK
  refine ⟨2 ^ l + 1, 2 ^ l * s * (l + 4 * C) + 4 * C,
    max (s * (l + 4 * C + 1))
      (max (27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) (2 * 2 ^ l)),
    (v119957 hG w743212 (by norm_num) le_rfl).trans (hGG'.2 _), Nat.succ_pos _,
    fun A I hI p _ hp c hc => ?_⟩
  have hk := lt_of_le_of_lt (le_max_left _ _) hp
  have w626069 := lt_of_le_of_lt (le_max_right _ _) hp
  have hp2 : 2 * 2 ^ l ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hk.le
  obtain ⟨𝒜, w869676, w426128, M, hM⟩ := hU I hI (WittVector p (w080701.w702044 p)) c hc
  obtain ⟨Q, w307765, w308868, hQ⟩ :=
    loc p (WittVector p (w080701.w702044 p)) 𝒜 Φ B s g₁ ρ l C M (RingHom.id _) hs hp2 hc'
  have hR : ((27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C) : ℕ) : ℝ) ≤
      ((max (s * (l + 4 * C + 1))
        (max (27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) (2 * 2 ^ l)) : ℕ) :
        ℝ) :=
    Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨Q, w307765, w282860 w308868 (Nat.cast_le.2 (le_max_left _ _)), fun κ hκ => ?_⟩
  have form := hom γ Φ B s 𝓜 I hI p c hc 𝒜 g₁ ρ M hM l (2 ^ l) (27 * g₁ * s ^ 2 * (4 * C))
    (4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) Q κ
  obtain ⟨hA, ⟨he, hε, hN⟩ | ⟨he, hε, hN⟩ | ⟨hε, hN⟩⟩ := hκ
  · obtain ⟨R, w528665, hF⟩ := form (by rw [he, hε, hN, zero_mul]; exact (hQ κ.frame).1)
    exact ⟨R, w282860 w528665 hR, hF⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 he
    have hpi : ¬ (p : ℤ) ∣ κ.e i := w930468 hi (lt_of_le_of_lt (hA i) w626069)
    obtain ⟨R, w528665, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.1 κ.e ⟨i, hpi⟩)
    exact ⟨R, w282860 w528665 hR, hF⟩
  · obtain ⟨R, w528665, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.2 κ.e)
    exact ⟨R, w282860 w528665 hR, hF⟩

end w439130.V.w618655.v477383
