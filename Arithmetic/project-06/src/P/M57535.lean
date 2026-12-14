module
public import P.M04412
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V.v756704
open Fintype (card)

private theorem w282860 {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {x y : ℝ}
    {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω x) (h : x ≤ y) : Q ∈ w271546 p dep K ω y := by
  rw [w271546, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => le_trans (hQ ha) h

private theorem w930468 {p : ℕ} {z : ℤ} (hz : z ≠ 0) (h : z.natAbs < p) : ¬ (p : ℤ) ∣ z := by
  intro hd
  have hd' := Int.natAbs_dvd_natAbs.2 hd
  rw [Int.natAbs_natCast] at hd'
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hz) hd') (not_le.2 h)

private theorem w608361 {G : ℕ → ℕ} (hG : w767388 G) {b x : ℕ} (hx : x ≤ 10 ^ 9) : x ≤ G^[3] b :=
  hx.trans (hG.w001703 b)

private theorem w988879 {G : ℕ → ℕ} (hG : w767388 G) {b g ρ s m : ℕ} (hg : g ≤ G^[3] b) (hρ : ρ ≤ G^[3] b)
    (hs : s ≤ G^[3] b) (hm : m ≤ G^[3] b) :
    100 * m * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s ≤ G^[7] b := by
  have x₁ : 100 * m ≤ G^[4] b := hG.v904578 (w608361 hG (by norm_num)) hm
  have x₂ : (ρ + 1) * g ^ s ≤ G^[5] b :=
    hG.v904578 (hG.v707039 hρ (w608361 hG (by norm_num))) (hG.v049081 hg hs)
  have x₃ : 2000 * g * s ^ 3 ≤ G^[5] b :=
    hG.v904578 (hG.v904578 (w608361 hG (by norm_num)) hg) (hG.v049081 hs (w608361 hG (by norm_num)))
  exact hG.v904578 (hG.v904578 (hG.up x₁ (by norm_num)) x₂) (hG.v049081 x₃ (hG.up hs (by norm_num)))

private theorem v498324 {G : ℕ → ℕ} (hG : w767388 G) {b g s c : ℕ} (hg : g ≤ G^[3] b) (hs : s ≤ G^[3] b)
    (hc : c ≤ G^[7] b) : 27 * g * s ^ 2 * (4 * c) ≤ G^[10] b :=
  hG.v904578 (hG.v904578 (hG.v904578 (hG.up (w608361 hG (by norm_num)) (by norm_num)) (hG.up hg (by norm_num)))
    (hG.v049081 (hG.up hs (by norm_num)) (hG.up (w608361 hG (by norm_num)) (by norm_num))))
    (hG.up (hG.v904578 (hG.up (w608361 hG (by norm_num)) (by norm_num)) hc) (by norm_num))

private theorem w991492 {G : ℕ → ℕ} (hG : w767388 G) {b g s c l : ℕ} (hg : g ≤ G^[3] b) (hs : s ≤ G^[3] b)
    (hc : c ≤ G^[7] b) (hl : l ≤ G^[3] b) :
    2 ^ l + 1 + (2 ^ l * s * (l + 4 * c) + 4 * c) + max (s * (l + 4 * c + 1))
      (max (27 * g * s ^ 2 * (4 * c) + 4 * (2 ^ l * s * (l + 4 * c) + 4 * c)) (2 * 2 ^ l)) ≤ G^[14] b := by
  have e : 2 ^ l ≤ G^[4] b := hG.w089393 hl
  have w509120 : 4 * c ≤ G^[8] b := hG.v904578 (hG.up (w608361 hG (by norm_num)) (by norm_num)) hc
  have n : 2 ^ l + 1 ≤ G^[5] b := hG.v707039 e (hG.up (w608361 hG (by norm_num)) (by norm_num))
  have lc : l + 4 * c ≤ G^[9] b := hG.v707039 (hG.up hl (by norm_num)) w509120
  have w : 2 ^ l * s * (l + 4 * c) + 4 * c ≤ G^[11] b :=
    hG.v707039 (hG.v904578 (hG.up (hG.v904578 e (hG.up hs (by norm_num))) (by norm_num)) lc) (hG.up w509120 (by norm_num))
  have k₁ : s * (l + 4 * c + 1) ≤ G^[11] b :=
    hG.v904578 (hG.up hs (by norm_num)) (hG.v707039 lc (hG.up (w608361 hG (by norm_num)) (by norm_num)))
  have k₂ : 27 * g * s ^ 2 * (4 * c) + 4 * (2 ^ l * s * (l + 4 * c) + 4 * c) ≤ G^[13] b :=
    hG.v707039 (hG.up (v498324 hG hg hs hc) (by norm_num))
      (hG.v904578 (hG.up (w608361 hG (by norm_num)) (by norm_num)) w)
  have k₃ : 2 * 2 ^ l ≤ G^[5] b := hG.v904578 (hG.up (w608361 hG (by norm_num)) (by norm_num)) e
  exact hG.v707039 (hG.up (hG.v707039 (hG.up n (by norm_num)) w) (by norm_num))
    (max_le (hG.up k₁ (by norm_num)) (max_le k₂ (hG.up k₃ (by norm_num))))

theorem w206210 : w807164 := by
  intro hom loc G G' hL univ γ Φ B _ _ _ s 𝓜 g₀ hs hB
  classical
  have hG := hL.1
  obtain ⟨g, ρ, w206356, hU⟩ := univ γ Φ B s 𝓜 g₀ hB
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, c' = 100 * card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s := ⟨_, rfl⟩
  have w009678 : 100 * card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c' := by
    rw [hc']; exact Nat.lt_two_pow_self
  have hsB : s + card B ≤ g₀ := by have := hB.1; omega
  have atoms : ∀ b, g₀ ≤ b → g ≤ G^[3] b ∧ s ≤ G^[3] b ∧ c' ≤ G^[7] b := by
    intro b hb
    have w075897 : G^[1] g₀ ≤ G^[3] b := hG.w324033 (by norm_num) hb
    have hg : g ≤ G^[3] b := (le_trans (Nat.le_add_right _ _) w206356).trans w075897
    have hs' : s ≤ G^[3] b := (by omega : s ≤ b).trans (hG.w016201 3 b)
    refine ⟨hg, hs', ?_⟩
    rw [hc']
    exact w988879 hG hg ((le_trans (Nat.le_add_left _ _) w206356).trans w075897) hs'
      ((by omega : card B ≤ b).trans (hG.w016201 3 b))
  refine ⟨27 * g * s ^ 2 * (4 * c'), 4 * c', ?_, fun l => ?_⟩
  · obtain ⟨hg, hs', hc⟩ := atoms g₀ le_rfl
    exact hL.le (hG.v707039 (v498324 hG hg hs' hc)
      (hG.up (hG.v904578 (hG.up (w608361 hG (by norm_num)) (by norm_num)) hc) (by norm_num))) (by norm_num)
  obtain ⟨hg, hs', hc⟩ := atoms (g₀ + l) (Nat.le_add_right _ _)
  refine ⟨2 ^ l + 1, 2 ^ l * s * (l + 4 * c') + 4 * c',
    max (s * (l + 4 * c' + 1))
      (max (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) (2 * 2 ^ l)),
    hL.le (w991492 hG hg hs' hc ((Nat.le_add_left _ _).trans (hG.w016201 3 _))) (by norm_num),
    Nat.succ_pos _, fun A I hI p _ hp c hc => ?_⟩
  have hk := lt_of_le_of_lt (le_max_left _ _) hp
  have w626069 := lt_of_le_of_lt (le_max_right _ _) hp
  have hp2 : 2 * 2 ^ l ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hk.le
  obtain ⟨𝒜, w869676, w426128, M, hM⟩ := hU I hI (WittVector p (w080701.w702044 p)) c hc
  obtain ⟨Q, w307765, w308868, hQ⟩ :=
    loc p (WittVector p (w080701.w702044 p)) 𝒜 Φ B s g ρ l c' M (RingHom.id _) hs hp2 w009678
  have hR : ((27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) : ℝ) ≤
      ((max (s * (l + 4 * c' + 1))
        (max (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) (2 * 2 ^ l)) : ℕ) : ℝ) :=
    Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨Q, w307765, w282860 w308868 (Nat.cast_le.2 (le_max_left _ _)), fun κ hκ => ?_⟩
  have form := hom γ Φ B s 𝓜 I hI p c hc 𝒜 g ρ M hM l (2 ^ l) (27 * g * s ^ 2 * (4 * c'))
    (4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) Q κ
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
