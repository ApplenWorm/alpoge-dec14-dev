module

public import P.M17822

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w585881
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset w656522} {E : Finset ℝ} {s : w911996 w656522 ρ κ}

theorem v256876.w237751 [Nonempty ρ] {φ : w315049 (w992292 E)} {j n : ℕ} {L K : ℝ} {τ : w992292 E → κ ⊕ ρ → ℕ}
    (h : v256876 φ s I j L n τ) (hL : 1 ≤ L) (hK : -K ≤ w926334 φ s I j L) :
    -(|K| + ∑ i, |s.β i| + 1) ≤ w584612 φ s I j L n τ := by
  obtain ⟨π, hπ⟩ := w070062 h.ne
  have h1 := (hπ.w900024 h.pos h.ne).w654563 s.β
  simp only [hπ.w882752] at h1
  have hb : (1 : ℝ) ≤ Fintype.card ρ := by exact_mod_cast Fintype.card_pos
  have h2 : 1 / L ≤ 1 := (div_le_one (by linarith)).2 hL
  have h3 : Fintype.card ρ * -|K| ≤
      Fintype.card ρ * (w584612 φ s I j L n τ + ∑ i, w297801 τ i / n * s.β i + 1 / L) := by
    nlinarith [h.top, le_abs_self K, abs_nonneg K]
  linarith [le_of_mul_le_mul_left h3 (by linarith)]

theorem w016770 (hs : s.v225906 (v349236 I E)) : ∃ K : ℝ, ∀ (F : Flat) (j n : ℕ) (L : ℝ) τ (π : ρ → κ → ℕ),
    #I ≤ j → 1 ≤ L → 0 < n → w136502 s I E j n τ ≠ 0 → w239070 s.v τ π →
    w584612 (w819932 F.tov412880 (w420562 E j L)) s I j L n τ ≤
      K - L * (Real.log (Fintype.card ρ) - w046113 (w236555 π n)) := by
  classical
  obtain ⟨K, hK⟩ := w106465 hs
  refine ⟨K, fun F j n L τ π hj hL hn h0 hπ => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [w584612, hπ.w813163, sub_le_iff_le_add, div_le_iff₀' hn', w250731]
  linarith [hK F j n L τ hj hL hn h0]

theorem w495577 [Nonempty ρ] (F : Flat) (hs : s.v225906 (v349236 I E)) (Φ : ℕ × ℕ → w315049 (w992292 E))
    (hΦ : ∀ p {X : w992292 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
      (Φ p).val T ≤ F.val (w156992 T (w420562 E p.2 p.1)))
    (J : w473935 w656522)
    (w513829 : ∀ β, Tendsto (fun p => w926334 (Φ p) (s.w232864 β) I p.2 p.1) w380103 (𝓝 (J (s.w232864 β))))
    {n : ℕ × ℕ → ℕ} {τ : ℕ × ℕ → w992292 E → κ ⊕ ρ → ℕ} {π : ℕ × ℕ → ρ → κ → ℕ}
    (h : ∀ᶠ p in w380103, v256876 (Φ p) s I p.2 p.1 (n p) (τ p) ∧ w239070 s.v (τ p) (π p)) :
    ∃ w : Matrix ρ κ ℝ, w492976 s.v (fun i => ∑ r, w r i) w ∧ w049128 J s (fun i => ∑ r, w r i) ∧
      Tendsto (fun p => Fintype.card ρ * (w082968 s.v (w236555 (π p) (n p)) - w046113 (w236555 (π p) (n p)))) w380103
        (𝓝 (w082968 s.v w)) := by
  obtain ⟨K, hK⟩ := w016770 hs
  have hJs : Tendsto (fun p => w926334 (Φ p) s I p.2 p.1) w380103 (𝓝 (J s)) := w513829 s.β
  obtain ⟨w, hw, hcol, w128125⟩ := w063460 (v := s.v) w380103 (π := fun p => w236555 (π p) (n p))
    (w657560.mono_left w869590) (K := K + (|1 - J s| + ∑ i, |s.β i| + 1)) (by
      filter_upwards [h, w869590 (w034941 (I := I)),
        hJs.eventually (lt_mem_nhds (sub_one_lt (J s)))] with p ⟨ht, hπ⟩ ⟨hL, hj⟩ w800715
      refine ⟨hπ.w900024 ht.pos ht.ne, ?_⟩
      have h1 := ht.w237751 (K := 1 - J s) (by linarith) (by linarith)
      have h2 := hK F p.2 (n p) p.1 (τ p) (π p) hj (by linarith) ht.pos ht.ne hπ
      have h3 : w584612 (Φ p) s I p.2 p.1 (n p) (τ p) ≤
          w584612 (w819932 F.tov412880 (w420562 E p.2 p.1)) s I p.2 p.1 (n p) (τ p) := by
        classical
        have := hΦ p _ (w627073 _ (w192760 s p.2) (n p) (τ p)) ht.ne
        simp only [w584612, w250731]
        gcongr
      linarith)
  refine ⟨w, hw, fun β => ?_, w128125⟩
  have hlim := (hJs.add (tendsto_finsetSum univ fun i _ => (hcol i).mul_const (β i - s.β i))).sub
    ((w399703 1).const_mul (Fintype.card ρ : ℝ))
  rw [mul_zero, sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (w513829 β) ?_
  filter_upwards [h] with p ⟨ht, hπ⟩
  have h1 := w565240 (Φ p) s p.1 ht.pos ht.ne β
  have h2 := ht.top
  simp only [hπ.w882752, mul_assoc, ← mul_sum, mul_sub, sum_sub_distrib]
  linarith

theorem w417961 [Nonempty ρ] (C : w039973) (hs : s.v225906 (v349236 I E)) (K₀ : ℝ) :
    ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), #I ≤ j → 2 ≤ L → -K₀ ≤ w926334 (w819932 C.F.tov412880 (w420562 E j L)) s I j L →
      ∃ n τ π, v256876 (w819932 C.F.tov412880 (w420562 E j L)) s I j L n τ ∧ w239070 s.v τ π ∧
        ∀ (P : Finset ℕ) (ψ : ℕ → w315049 (w992292 E)), (∀ ℓ ∈ P, ℓ.Prime) →
          (∀ ℓ ∈ P, ∀ T : (w992292 E → Fin n → w152394 ρ κ I j) → ℚ,
            (ψ ℓ).val T = w816101 C.F.tov412880 ℓ (Flat.w844658 (w420562 E j L)) T (w420562 E j L)) →
          ∑ ℓ ∈ P, Real.log ℓ * (w926334 (w819932 C.F.tov412880 (w420562 E j L)) s I j L - w926334 (ψ ℓ) s I j L) ≤
            Fintype.card ρ * (w082968 s.v (w236555 π n) - w046113 (w236555 π n)) +
              Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ) / L := by
  classical
  obtain ⟨K, hK⟩ := w620324 C hs
  set D := |K₀| + ∑ i, |s.β i| + 1 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨1 + K * (D + 1), fun j L hj hL w800715 => ?_⟩
  have w262360 : 0 < L := by linarith
  obtain ⟨n, τ, ht, w463900⟩ := w750490 (w819932 C.F.tov412880 (w420562 E j L)) hs hj w262360 K
  have hn : (0 : ℝ) < n := by exact_mod_cast ht.pos
  have w998640 := ht.w237751 (by linarith) w800715
  rw [w584612, le_sub_iff_add_le, le_div_iff₀' hn, w250731] at w998640
  obtain ⟨π, h1, h2, h3, w799057⟩ := hK j n L (n * D) τ hj hL ht.pos (by positivity) ht.ne (by linarith)
  have hπ : w239070 s.v τ π := ⟨h1, h2, h3⟩
  refine ⟨n, τ, π, ht, hπ, fun P ψ hP hψ => ?_⟩
  set x := w136502 s I E j n τ
  have w313712 (ℓ : ℕ) (hℓ : ℓ ∈ P) :
      w926334 (w819932 C.F.tov412880 (w420562 E j L)) s I j L - w926334 (ψ ℓ) s I j L ≤ Fintype.card ρ *
        ((C.F.val (w156992 x (w420562 E j L)) -
          w816101 C.F.tov412880 ℓ (Flat.w844658 (w420562 E j L)) x (w420562 E j L)) / n + 1 / L) := by
    have a1 := ht.top
    have a2 : _ ≤ w926334 (ψ ℓ) s I j L := w565240 (ψ ℓ) s L ht.pos ht.ne s.β
    simp only [w584612, w250731, hψ ℓ hℓ, sub_div] at a1 a2 ⊢
    linarith
  have hsum := (div_le_iff₀' hn).2 ((w799057 P hP).trans (le_of_le_of_eq (add_le_add_left (add_le_add_right w463900 _) _)
    (c := n * (w082968 s.v (w236555 π n) - w046113 (w236555 π n) + (1 + K * (D + 1)) / L)) (by
      rw [hπ.w813163]
      simp only [w082968, w236555]
      ring)))
  refine (sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left (w313712 ℓ hℓ) (Real.log_natCast_nonneg ℓ)).trans ?_
  simp only [mul_left_comm _ (Fintype.card ρ : ℝ), ← mul_sum, mul_add (Real.log _), sum_add_distrib, ← mul_div_assoc,
    ← sum_div, mul_one]
  rw [mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [add_div _ (∑ ℓ ∈ P, _)]
  linarith

end w357961.v174784.w585881
