module

public import P.M17822

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w585881
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset w656522} {E : Finset ℝ}
  {s : w911996 w656522 ρ κ}

theorem v256876.w237751 [Nonempty ρ] {φ : w315049 (w992292 E)} {j n : ℕ} {L K : ℝ}
    {τ : w992292 E → κ ⊕ ρ → ℕ}
    (h : v256876 φ s I j L n τ) (hL : 1 ≤ L) (hK : -K ≤ w926334 φ s I j L) :
    -(|K| + ∑ i, |s.β i| + 1) ≤ w584612 φ s I j L n τ := by
  obtain ⟨π, hπ⟩ := w070062 h.ne
  have hβ := (hπ.w900024 h.pos h.ne).w654563 s.β
  simp only [hπ.w882752] at hβ
  have hc : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have h1 : 1 / L ≤ 1 := (div_le_one (by linarith)).2 hL
  have hA : -|K| ≤ w584612 φ s I j L n τ + ∑ i, w297801 τ i / n * s.β i + 1 / L := by
    nlinarith [h.top, mul_nonneg (sub_nonneg.2 hc) (abs_nonneg K), le_abs_self K]
  linarith

theorem w016770 (hs : s.v225906 (v349236 I E)) :
    ∃ K : ℝ, ∀ (F : Flat) (j n : ℕ) (L : ℝ) τ (π : ρ → κ → ℕ),
    #I ≤ j → 1 ≤ L → 0 < n → w136502 s I E j n τ ≠ 0 → w239070 s.v τ π →
    w584612 (w819932 F.tov412880 (w420562 E j L)) s I j L n τ ≤
      K - L * (Real.log (Fintype.card ρ) - w046113 (w236555 π n)) := by
  classical
  obtain ⟨K, hK⟩ := w106465 hs
  refine ⟨K, fun F j n L τ π hj hL hn h hπ => ?_⟩
  rw [w584612, w250731, hπ.w813163, sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.2 hn)]
  linarith [hK F j n L τ hj hL hn h]

theorem w495577 [Nonempty ρ] (F : Flat) (hs : s.v225906 (v349236 I E))
    (Φ : ℕ × ℕ → w315049 (w992292 E))
    (hΦ : ∀ p {X : w992292 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
      (Φ p).val T ≤ F.val (w156992 T (w420562 E p.2 p.1)))
    (J : w473935 w656522)
    (w513829 : ∀ β, Tendsto (fun p => w926334 (Φ p) (s.w232864 β) I p.2 p.1) w380103 (𝓝 (J (s.w232864 β))))
    {n : ℕ × ℕ → ℕ} {τ : ℕ × ℕ → w992292 E → κ ⊕ ρ → ℕ} {π : ℕ × ℕ → ρ → κ → ℕ}
    (h : ∀ᶠ p in w380103, v256876 (Φ p) s I p.2 p.1 (n p) (τ p) ∧ w239070 s.v (τ p) (π p)) :
    ∃ w : Matrix ρ κ ℝ, w492976 s.v (fun i => ∑ r, w r i) w ∧ w049128 J s (fun i => ∑ r, w r i) ∧
      Tendsto (fun p => Fintype.card ρ * (w082968 s.v (w236555 (π p) (n p)) -
        w046113 (w236555 (π p) (n p)))) w380103
        (𝓝 (w082968 s.v w)) := by
  classical
  obtain ⟨K, hK⟩ := w016770 hs
  have hs0 : Tendsto (fun p => w926334 (Φ p) s I p.2 p.1) w380103 (𝓝 (J s)) := w513829 s.β
  have w000881 : ∀ᶠ p in w380103, w183432 s.v (w236555 (π p) (n p)) ∧ (p.1 : ℝ) *
      (Real.log (Fintype.card ρ) - w046113 (w236555 (π p) (n p))) ≤
        K + |1 - J s| + ∑ i, |s.β i| + 1 := by
    filter_upwards [h, w869590 (w034941 (I := I)),
      hs0.eventually (lt_mem_nhds (sub_one_lt _))]
      with p ⟨ht, hπ⟩ ⟨hL, hj⟩ w271607
    have h1 := ht.w237751 (K := |1 - J s|) (by linarith) (by linarith [le_abs_self (1 - J s)])
    rw [abs_abs] at h1
    exact ⟨hπ.w900024 ht.pos ht.ne, by linarith [h1.trans (le_trans (by
      unfold w584612; gcongr; exact hΦ p _ (w627073 _ (w192760 s p.2) _ _) ht.ne)
      (hK F p.2 (n p) p.1 (τ p) (π p) hj (by linarith) ht.pos ht.ne hπ))]⟩
  obtain ⟨w, hw, hcol, w128125⟩ := w063460 w380103 (w657560.mono_left w869590) w000881
  refine ⟨w, hw, fun β => ?_, w128125⟩
  have hlim := (hs0.add (tendsto_finsetSum univ fun i _ => (hcol i).mul_const (β i - s.β i))).sub
    (w399703 (Fintype.card ρ))
  rw [sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (w513829 β) ?_
  filter_upwards [h] with p ⟨ht, hπ⟩
  simp only [hπ.w882752, mul_sub, sum_sub_distrib, mul_assoc, ← mul_sum]
  linarith [w565240 (Φ p) s p.1 ht.pos ht.ne β, ht.top, mul_one_div (Fintype.card ρ : ℝ) p.1]

theorem w417961 [Nonempty ρ] (C : w039973) (hs : s.v225906 (v349236 I E)) (K₀ : ℝ) :
    ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), #I ≤ j → 2 ≤ L →
      -K₀ ≤ w926334 (w819932 C.F.tov412880 (w420562 E j L)) s I j L →
      ∃ n τ π, v256876 (w819932 C.F.tov412880 (w420562 E j L)) s I j L n τ ∧ w239070 s.v τ π ∧
        ∀ (P : Finset ℕ) (ψ : ℕ → w315049 (w992292 E)), (∀ ℓ ∈ P, ℓ.Prime) →
          (∀ ℓ ∈ P, ∀ T : (w992292 E → Fin n → w152394 ρ κ I j) → ℚ,
            (ψ ℓ).val T = w816101 C.F.tov412880 ℓ (Flat.w844658 (w420562 E j L)) T (w420562 E j L)) →
          ∑ ℓ ∈ P, Real.log ℓ * (w926334 (w819932 C.F.tov412880 (w420562 E j L)) s I j L -
            w926334 (ψ ℓ) s I j L) ≤
            Fintype.card ρ * (w082968 s.v (w236555 π n) - w046113 (w236555 π n)) +
              Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ) / L := by
  classical
  obtain ⟨K, hK⟩ := w620324 C hs
  refine ⟨1 + K * (|K₀| + ∑ i, |s.β i| + 2), fun j L hj hL h0 => ?_⟩
  obtain ⟨n, τ, ht, w463900⟩ := w750490 (L := L) (w819932 C.F.tov412880 (w420562 E j L)) hs hj
    (by linarith) K
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 ht.pos
  have hD := ht.w237751 (by linarith) h0
  rw [w584612, w250731, le_sub_iff_add_le, le_div_iff₀ hn] at hD
  obtain ⟨π, hsupp, w908846, hcol, hd⟩ := hK j n L (n * (|K₀| + ∑ i, |s.β i| + 1)) τ hj hL ht.pos
    (by positivity) ht.ne (by linarith)
  have hπ : w239070 s.v τ π := ⟨hsupp, w908846, hcol⟩
  refine ⟨n, τ, π, ht, hπ, fun P ψ hP hψ => ?_⟩
  specialize hd P hP
  rw [← hπ.w813163] at hd
  change _ ≤ n * (w082968 s.v (w236555 π n) - w046113 (w236555 π n)) + _ + _ at hd
  have hper : ∀ ℓ ∈ P, Real.log ℓ * (w926334 (w819932 C.F.tov412880 (w420562 E j L)) s I j L -
      w926334 (ψ ℓ) s I j L) ≤
      Fintype.card ρ / n * (Real.log ℓ * (C.F.val (w156992 (w136502 s I E j n τ) (w420562 E j L)) -
        w816101 C.F.tov412880 ℓ (Flat.w844658 (w420562 E j L)) (w136502 s I E j n τ) (w420562 E j L))) +
        Fintype.card ρ / L * Real.log ℓ := by
    intro ℓ hℓ
    have h1 : _ ≤ w926334 (ψ ℓ) s I j L := w565240 (ψ ℓ) s L ht.pos ht.ne s.β
    calc _ ≤ Real.log ℓ * (Fintype.card ρ *
          (w584612 (w819932 C.F.tov412880 (w420562 E j L)) s I j L n τ -
          w584612 (ψ ℓ) s I j L n τ + 1 / L)) :=
          mul_le_mul_of_nonneg_left (by linarith [ht.top]) (Real.log_natCast_nonneg ℓ)
      _ = _ := by simp only [w584612, w250731, hψ ℓ hℓ]; ring
  have hsum := sum_le_sum hper
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  calc _ ≤ _ := hsum
    _ ≤ Fintype.card ρ / n * (n * (w082968 s.v (w236555 π n) - w046113 (w236555 π n)) + n / L +
          K * (n * (|K₀| + ∑ i, |s.β i| + 1) + n) / L) +
          Fintype.card ρ / L * ∑ ℓ ∈ P, Real.log ℓ := by
      gcongr; linarith
    _ = _ := by field_simp; ring

end w357961.v174784.w585881
