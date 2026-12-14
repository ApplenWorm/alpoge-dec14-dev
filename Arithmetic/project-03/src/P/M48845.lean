import P.M35734
import P.M34347

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial

theorem w426026 : w815232 := by
  rintro w395855 ⟨w788649, w679712, w838739⟩ ⟨w685173, W, w238911, hW, w450852⟩ ⟨N', hN', w218772⟩
  have hN : Computable₂ fun k H => max (w788649 k H) (w685173 k H) := Primrec.nat_max.to_comp.comp₂ w679712 w238911
  refine ⟨fun k H => max (w788649 k H) (w685173 k H),
    fun k H => max (max (w788649 k H) (w685173 k H) + W k H) (N' (max (w788649 k H) (w685173 k H), k, H)), hN, ?_, ?_⟩
  · have w569884 : Computable₂ fun k H => N' (max (w788649 k H) (w685173 k H), k, H) :=
      hN'.comp (Computable.pair hN (Computable.pair Computable.fst Computable.snd))
    exact Primrec.nat_max.to_comp.comp₂ (Primrec.nat_add.to_comp.comp₂ hN hW) w569884
  intro k H a u hu r hr s β Q hf hs hT
  by_cases hSt : w389237 β Q
  · exact Or.inl fun m hm => w838739 k H a u hu r hr s β Q hf hSt m (le_trans (le_max_left _ _) hm)
  by_cases w546845 : w643925 β Q
  · refine Or.inr ⟨?_, fun M => ?_⟩
    · obtain ⟨m, hm1, w304552, w078760⟩ :=
        w450852 k H a u hu r hr s β Q hf w546845 (max (w788649 k H) (w685173 k H)) (le_max_right _ _)
      exact ⟨m, hm1, le_trans w304552.le (le_max_left _ _), w078760⟩
    · obtain ⟨m, hm1, -, w078760⟩ := w450852 k H a u hu r hr s β Q hf w546845 (max M (w685173 k H))
        (le_max_right _ _)
      exact ⟨m, le_trans (le_max_left _ _) hm1, w078760⟩
  obtain ⟨w911673, h7⟩ := w395855 k H a u hu r hr s β Q hf hs hSt w546845
  have hD : w612299 β Q = 6 ∧ ¬w940569 7 β Q := by
    rcases hT with h | h | h | h | h
    · exact absurd h hSt
    · exact absurd h w546845
    · omega
    · exact absurd h h7
    · exact h
  refine Or.inr ⟨?_, fun M => ?_⟩
  · obtain ⟨m, hm1, w304552, w078760⟩ :=
      w218772 (max (w788649 k H) (w685173 k H)) k H a u hu r hr s β Q hf hD.1 hD.2 hSt
    exact ⟨m, hm1, le_trans w304552 (le_max_right _ _), w078760⟩
  · obtain ⟨m, hm1, -, w078760⟩ := w218772 M k H a u hu r hr s β Q hf hD.1 hD.2 hSt
    exact ⟨m, hm1, w078760⟩

theorem w100046 {P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    {N N' : ℕ → ℕ → ℕ} (hD : w604360 P N N') {a init : List ℤ} (hl : w820725 a init)
    (hP : w368302 P a.length (w875853 a init)) {r : ℕ}
    (hr : r < w558593 a.length) :
    (∀ q, N a.length (w029831 a init) ≤ q →
        0 ≤ w875853 a init (w558593 a.length * q + r)) ∨
      ((∃ q, N a.length (w029831 a init) ≤ q ∧ q ≤ N' a.length (w029831 a init) ∧
          w875853 a init (w558593 a.length * q + r) < 0) ∧
        ∀ M, ∃ q, M ≤ q ∧ w875853 a init (w558593 a.length * q + r) < 0) := by
  have hu := w419998 a init hl
  obtain ⟨s, β, Q, hf, -⟩ := w305472 _ _ _ _ hu r hr
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine Or.inl fun q _ => ?_
    have h0 : (w875853 a init (w558593 a.length * q + r) : ℂ) = 0 := by
      rw [hf.2.2.2 q]
      simp [w321188]
    have w918091 : w875853 a init (w558593 a.length * q + r) = 0 := by exact_mod_cast h0
    omega
  · exact hD _ _ _ _ hu r hr s β Q hf hs (hP r hr s β Q hf hs)

theorem w369983 : w516875 := by
  intro P ⟨N, N', hN, hN', hD⟩
  have hk : Computable fun p : List ℤ × List ℤ => p.1.length :=
    Computable.list_length.comp Computable.fst
  have hH : Computable fun p : List ℤ × List ℤ => w029831 p.1 p.2 :=
    w669483.to_comp
  have hL : Computable fun p : List ℤ × List ℤ => w558593 p.1.length :=
    (w969478 (fun _ _ _ => 0) (fun _ _ => 0) (Computable.const 0)
      (Computable.const 0)).1.comp hk
  have w291209 : Computable fun p : List ℤ × List ℤ => N p.1.length (w029831 p.1 p.2) :=
    hN.comp hk hH
  have w761541 : Computable fun p : List ℤ × List ℤ => N' p.1.length (w029831 p.1 p.2) + 1 :=
    Primrec.nat_add.to_comp.comp (hN'.comp hk hH) (Computable.const 1)
  have w330024 : Computable₂ fun (p : List ℤ × List ℤ) (b : ℕ × ℕ) => w533708 p b.1 b.2 :=
    w999393.to_comp
  have hlo : Computable fun p : List ℤ × List ℤ =>
      w558593 p.1.length * N p.1.length (w029831 p.1 p.2) :=
    Primrec.nat_mul.to_comp.comp hL w291209
  have hhi : Computable fun p : List ℤ × List ℤ =>
      w558593 p.1.length * (N' p.1.length (w029831 p.1 p.2) + 1) :=
    Primrec.nat_mul.to_comp.comp hL w761541
  have hmax : Computable fun p : List ℤ × List ℤ => w558593 p.1.length *
      max (N p.1.length (w029831 p.1 p.2)) (N' p.1.length (w029831 p.1 p.2) + 1) :=
    Primrec.nat_mul.to_comp.comp hL (Primrec.nat_max.to_comp.comp w291209 w761541)
  constructor
  · refine ⟨_, w330024.comp Computable.id ((Computable.const 0).pair hmax), ?_⟩
    intro a init hl hP
    dsimp only [id]
    rw [w422625]
    refine ⟨fun h m => ?_, fun h m _ _ => h m⟩
    have w005232 := fun r (hr : r < w558593 a.length) =>
      w100046 hD hl hP hr
    set L := w558593 a.length
    set K := N a.length (w029831 a init)
    set K' := N' a.length (w029831 a init)
    have w262360 : 0 < L := Nat.factorial_pos _
    have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
    have hr : m % L < L := Nat.mod_lt m w262360
    have w857782 : L * K ≤ L * max K (K' + 1) := Nat.mul_le_mul_left L (le_max_left _ _)
    have w944431 : L * (K' + 1) ≤ L * max K (K' + 1) := Nat.mul_le_mul_left L (le_max_right _ _)
    refine le_of_not_gt fun hneg => ?_
    rcases w005232 _ hr with h1 | ⟨⟨q, -, hq, hq'⟩, -⟩
    · by_cases hq : K ≤ m / L
      · have := h1 (m / L) hq
        rw [hm] at this
        exact absurd hneg (not_lt.2 this)
      · have hlt : m / L + 1 ≤ K := by omega
        have h3 : L * (m / L + 1) ≤ L * K := Nat.mul_le_mul_left L hlt
        rw [mul_add_one] at h3
        exact absurd hneg (not_lt.2 (h m (Nat.zero_le _) (by omega)))
    · have h3 : L * (q + 1) ≤ L * (K' + 1) := Nat.mul_le_mul_left L (by omega)
      rw [mul_add_one] at h3
      exact absurd hq' (not_lt.2 (h _ (Nat.zero_le _) (by omega)))
  · refine ⟨_, w330024.comp Computable.id (hlo.pair hhi), ?_⟩
    intro a init hl hP
    dsimp only [id]
    rw [w422625, Filter.eventually_atTop]
    have w005232 := fun r (hr : r < w558593 a.length) =>
      w100046 hD hl hP hr
    set L := w558593 a.length
    set K := N a.length (w029831 a init)
    set K' := N' a.length (w029831 a init)
    have w262360 : 0 < L := Nat.factorial_pos _
    constructor
    · intro h
      refine ⟨L * K, fun m w895501 => ?_⟩
      have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
      have hr : m % L < L := Nat.mod_lt m w262360
      have hq : K ≤ m / L := (Nat.le_div_iff_mul_le w262360).2 (by rw [Nat.mul_comm]; exact w895501)
      rcases w005232 _ hr with h1 | ⟨⟨q, w469301, hq, hq'⟩, -⟩
      · have := h1 (m / L) hq
        rwa [hm] at this
      · have h3 : L * (q + 1) ≤ L * (K' + 1) := Nat.mul_le_mul_left L (by omega)
        have h4 : L * K ≤ L * q := Nat.mul_le_mul_left L w469301
        rw [mul_add_one] at h3
        exact absurd hq' (not_lt.2 (h _ (by omega) (by omega)))
    · rintro ⟨M0, w646646⟩ m hm1 _
      have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
      have hr : m % L < L := Nat.mod_lt m w262360
      have hq : K ≤ m / L := (Nat.le_div_iff_mul_le w262360).2 (by rw [Nat.mul_comm]; exact hm1)
      rcases w005232 _ hr with h1 | ⟨-, h2⟩
      · have := h1 (m / L) hq
        rwa [hm] at this
      · obtain ⟨q, w094685, w423175⟩ := h2 M0
        have h4 : q ≤ L * q := Nat.le_mul_of_pos_left q w262360
        exact absurd w423175 (not_lt.2 (w646646 _ (by omega)))

end w439130.v447140.v204334
