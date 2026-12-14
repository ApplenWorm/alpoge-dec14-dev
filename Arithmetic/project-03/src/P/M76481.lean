module
public import P.M00016

public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

theorem w480126 (C : ℕ → ℕ → ℕ) (hCF : w872613) (w756927 : w227852)
    (hRS : w995612) (hC : w937905 C) {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : w019829 k H a u) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K) (L : ℕ),
      (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧ Module.finrank ℚ K ≤ k.factorial ∧ 0 < L ∧
      L ≤ w026530 (Module.finrank ℚ K) ∧
      Real.log |(discr K : ℝ)| ≤ ((C k (Module.finrank ℚ K) * (1 + k * H) : ℕ) : ℝ) ∧
      ∀ r < L, ∃ (n : ℕ) (α e : Fin n → K), n ≤ k ∧ w792472 α ∧
        (∀ s, e s ≠ 0) ∧ (∀ s, w321066 (α s) ≤ w684830 k H (Module.finrank ℚ K)) ∧
        (∀ s, w321066 (e s) ≤ w684830 k H (Module.finrank ℚ K)) ∧
        ∀ m, ((u (L * m + r) : ℤ) : ℂ) = w389621 (fun s => σ (e s)) (fun s => σ (α s)) m := by
  obtain ⟨K, w768789, iN, σ, τ, β, γ, w795580, hτ, hinj, w713276, hadj, w909999, w365541, w853705, hcf⟩ :=
    hCF k H a u hu
  obtain ⟨L, w262360, w836084, w788170⟩ := w756927 K
  refine ⟨K, w768789, iN, σ, τ, L, hτ, w795580, w262360, w836084, ?_, ?_⟩
  · refine (hC k (Module.finrank ℚ K) K rfl β hadj).trans ?_
    push_cast
    have h0 : (0 : ℝ) ≤ C k (Module.finrank ℚ K) := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (by linarith) h0
  · intro r hr
    obtain ⟨n, α, e, hnk, hnd, he, w066438, w845982, w759487⟩ :=
      hRS K k L H (w352530 k H) β γ hinj w713276 w262360 w788170 w909999 w853705 r hr
    refine ⟨n, α, e, hnk, hnd, he, fun s => ?_, fun s => ?_, fun m => ?_⟩
    · have hk : 1 ≤ k := by have := s.isLt; omega
      have hN : L * H ≤ w684830 k H (Module.finrank ℚ K) := by
        unfold w684830
        calc L * H ≤ w026530 (Module.finrank ℚ K) * H := Nat.mul_le_mul_right _ w836084
          _ ≤ w352530        k H + w026530 (Module.finrank ℚ K) * H + 1 := by omega
          _ ≤ k * (w352530   k H + w026530 (Module.finrank ℚ K) * H + 1) :=
            Nat.le_mul_of_pos_left _ hk
      refine (w066438 s).trans ?_
      exact_mod_cast hN
    · have hN : k * (w352530 k H + L * H + 1) ≤ w684830 k H (Module.finrank ℚ K) := by
        unfold w684830
        exact Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_right H w836084; omega)
      refine (w845982 s).trans ?_
      exact_mod_cast hN
    · calc ((u (L * m + r) : ℤ) : ℂ) = σ ((u (L * m + r) : ℤ) : K) := (map_intCast σ _).symm
        _ = σ (∑ j, γ j * β j ^ (L * m + r)) := by rw [hcf]
        _ = σ (∑ s, e s * α s ^ m) := by rw [w759487 m]
        _ = w389621 (fun s => σ (e s)) (fun s => σ (α s)) m := by
          simp [w389621, map_sum, map_mul, map_pow]

theorem w341490 {K : Type} [Field K] {n : ℕ} (σ : K →+* ℂ)
    {α : Fin n → K} (hα : w792472 α) : Function.Injective fun s => σ (α s) := by
  intro i j hij
  have h : α i = α j := σ.injective hij
  by_contra w713276
  exact hα.2 i j w713276 1 one_pos (by rw [h, div_self (hα.1 j), one_pow])

theorem w440001 {K : Type} [Field K] {n : ℕ} (σ : K →+* ℂ) (α : Fin n → K) (hn : 0 < n) :
    ∃ R : ℝ, (∃ s, ‖σ (α s)‖ = R) ∧ ∀ s, ‖σ (α s)‖ ≤ R := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s => ‖σ (α s)‖)
  exact ⟨_, ⟨s, hs.symm⟩, fun t => Finset.le_sup' (fun s => ‖σ (α s)‖) (Finset.mem_univ t)⟩

theorem w912395 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hCF : w872613) (w756927 : w227852) (hRS : w995612) (w054985 : w944254)
    (hCS : w818995 A) (w751008 : w895441) (hC : w937905 C) :
    w438141 (w707927 A C) := by
  intro k H a u hu w000881 m₀ hm₀
  obtain ⟨K, w768789, iN, σ, τ, L, hτ, w795580, w262360, w836084, hD, w394419⟩ :=
    w480126 C hCF w756927 hRS hC hu
  obtain ⟨w364035, w015891⟩ := Filter.eventually_atTop.1 w000881
  have hr : m₀ % L < L := Nat.mod_lt _ w262360
  obtain ⟨n, α, e, hnk, hnd, he, w066438, w845982, w759487⟩ := w394419 (m₀ % L) hr
  have w814855 : L * (m₀ / L) + m₀ % L = m₀ := Nat.div_add_mod m₀ L
  have hW : ∀ m, (w389621 (fun s => σ (e s)) (fun s => σ (α s)) m).im = 0 := by
    intro m; rw [← w759487 m]; simp
  have w744310 : ∀ m, (w389621 (fun s => σ (e s)) (fun s => σ (α s)) m).re = u (L * m + m₀ % L) := by
    intro m; rw [← w759487 m]; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h := w744310 (m₀ / L)
    simp only [w389621, Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re] at h
    rw [← w814855]
    exact_mod_cast h.le
  obtain ⟨R, hR1, w043364⟩ := w440001 σ α hn
  have w157310 : 0 < R := by
    obtain ⟨s, hs⟩ := hR1
    rw [← hs, norm_pos_iff]
    exact (map_ne_zero σ).2 (hnd.1 s)
  have hV : ∀ m, (w429092 (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0 :=
    fun m => w054985 n _ _ (w341490 σ hnd) hW R m
  have w997474 := fun m hm =>
    hCS K σ τ hτ n (w684830 k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H))
      α e hnd he w066438 w845982 hD hW R hR1 w043364 m hm
  have hq : w493020 A n (Module.finrank ℚ K) (w684830 k H (Module.finrank ℚ K))
      (C k (Module.finrank ℚ K) * (1 + k * H)) ≤ m₀ / L := by
    have h1 := Finset.le_sup (f := fun n => w493020 A n (Module.finrank ℚ K)
      (w684830 k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H)))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hnk))
    have h2 := Finset.le_sup (f := fun d => w026530 d * ((Finset.range (k + 1)).sup
      (fun n => w493020 A n d (w684830 k H d) (C k d * (1 + k * H))) + 1))
      (Finset.mem_range.2 (Nat.lt_succ_of_le w795580))
    refine Nat.le_of_succ_le ((Nat.le_div_iff_mul_le w262360).2 ?_)
    rw [mul_comm]
    exact (Nat.mul_le_mul w836084 (Nat.succ_le_succ h1)).trans (h2.trans hm₀)
  by_contra hneg
  rw [not_le] at hneg
  have w508451 : (w389621 (fun s => σ (e s)) (fun s => σ (α s)) (m₀ / L)).re < 0 := by
    rw [w744310, w814855]; exact_mod_cast hneg
  have w520115 : (w429092 (fun s => σ (e s)) (fun s => σ (α s)) R (m₀ / L)).re < 0 := by
    rcases (w997474 _ hq).2 with h | h
    · exact absurd h.1 (not_lt.2 w508451.le)
    · exact h.2
  obtain ⟨m', hm', w526648⟩ := w751008 n _ _ R w157310 hV _ w520115 (max (m₀ / L) w364035)
  have w758702 : (w389621 (fun s => σ (e s)) (fun s => σ (α s)) m').re < 0 := by
    rcases (w997474 m' (hq.trans ((le_max_left _ _).trans hm'))).2 with h | h
    · exact absurd h.2 (not_lt.2 w526648.le)
    · exact h.1
  rw [w744310] at w758702
  have w619423 : w364035 ≤ L * m' + m₀ % L := by
    have := (le_max_right _ _).trans hm'
    have := Nat.le_mul_of_pos_left m' w262360
    omega
  have := w015891 _ w619423
  have h' : (0 : ℝ) ≤ u (L * m' + m₀ % L) := by exact_mod_cast this
  linarith

theorem w927677 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hCF : w872613) (w756927 : w227852) (hRS : w995612) (w054985 : w944254)
    (hCS : w818995 A) (w734784 : w624443) (hC : w937905 C) :
    w682054 (w114975 A C) := by
  intro k H a u hu w625139 m₀
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨K, w768789, iN, σ, τ, L, hτ, w795580, w262360, w836084, hD, w394419⟩ :=
    w480126 C hCF w756927 hRS hC hu
  have hr : m₀ % L < L := Nat.mod_lt _ w262360
  obtain ⟨n, α, e, hnk, hnd, he, w066438, w845982, w759487⟩ := w394419 (m₀ % L) hr
  have w814855 : L * (m₀ / L) + m₀ % L = m₀ := Nat.div_add_mod m₀ L
  have hW : ∀ m, (w389621 (fun s => σ (e s)) (fun s => σ (α s)) m).im = 0 := by
    intro m; rw [← w759487 m]; simp
  have w744310 : ∀ m, (w389621 (fun s => σ (e s)) (fun s => σ (α s)) m).re = u (L * m + m₀ % L) := by
    intro m; rw [← w759487 m]; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h := w744310 (m₀ / L)
    simp only [w389621, Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re] at h
    rw [w814855] at h
    have h' : (u m₀ : ℝ) < 0 := by exact_mod_cast hneg
    linarith
  obtain ⟨R, hR1, w043364⟩ := w440001 σ α hn
  have hV : ∀ m, (w429092 (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0 :=
    fun m => w054985 n _ _ (w341490 σ hnd) hW R m
  have w997474 := fun m hm =>
    hCS K σ τ hτ n (w684830 k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H))
      α e hnd he w066438 w845982 hD hW R hR1 w043364 m hm
  set T := w493020 A n (Module.finrank ℚ K) (w684830 k H (Module.finrank ℚ K))
      (C k (Module.finrank ℚ K) * (1 + k * H))
  set w689164 := w748694 n (Module.finrank ℚ K) (w684830 k H (Module.finrank ℚ K))
  have hbound : L * (T + w689164 + 1) ≤ w114975 A C k H := by
    have h1 := Finset.le_sup (f := fun n => w493020 A n (Module.finrank ℚ K)
      (w684830 k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H)) +
        w748694 n (Module.finrank ℚ K) (w684830 k H (Module.finrank ℚ K)))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hnk))
    have h2 := Finset.le_sup (f := fun d => w026530 d * ((Finset.range (k + 1)).sup
      (fun n => w493020 A n d (w684830 k H d) (C k d * (1 + k * H)) +
        w748694 n d (w684830 k H d)) + 1))
      (Finset.mem_range.2 (Nat.lt_succ_of_le w795580))
    exact (Nat.mul_le_mul w836084 (Nat.succ_le_succ h1)).trans h2
  have w619423 : w114975 A C k H < m₀ :=
    not_le.1 fun hle => not_le.2 hneg (w625139 m₀ hle)
  have hq : T ≤ m₀ / L := by
    refine Nat.le_of_succ_le ((Nat.le_div_iff_mul_le w262360).2 ?_)
    rw [mul_comm]
    exact (Nat.mul_le_mul_left L (by omega : T + 1 ≤ T + w689164 + 1)).trans (hbound.trans w619423.le)
  have w508451 : (w389621 (fun s => σ (e s)) (fun s => σ (α s)) (m₀ / L)).re < 0 := by
    rw [w744310, w814855]; exact_mod_cast hneg
  have w520115 : (w429092 (fun s => σ (e s)) (fun s => σ (α s)) R (m₀ / L)).re < 0 := by
    rcases (w997474 _ hq).2 with h | h
    · exact absurd h.1 (not_lt.2 w508451.le)
    · exact h.2
  obtain ⟨m', w329179, w315080, w526648⟩ :=
    w734784 K σ τ hτ n (w684830 k H (Module.finrank ℚ K)) α e R hnd.1 w066438 w845982 hV ⟨_, w520115⟩ T
  have w758702 : (w389621 (fun s => σ (e s)) (fun s => σ (α s)) m').re < 0 := by
    rcases (w997474 m' w329179).2 with h | h
    · exact absurd h.2 (not_lt.2 w526648.le)
    · exact h.1
  rw [w744310] at w758702
  have w740289 : L * m' + m₀ % L ≤ w114975 A C k H := by
    have w911673 : L * m' + m₀ % L < L * (T + w689164 + 1) := by
      have h7 : L * (m' + 1) ≤ L * (T + w689164 + 1) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at h7
      omega
    omega
  have := w625139 _ w740289
  have h' : (0 : ℝ) ≤ u (L * m' + m₀ % L) := by exact_mod_cast this
  linarith

theorem w934842 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hCF : w872613) (w756927 : w227852) (hRS : w995612) (w054985 : w944254)
    (w209814 : w663054) (w928473 : w643663) (w368621 : w498912) (w917316 : w866871)
    (hTR : w025597) (w208960 : w493600) (w734784 : w624443) :
    w571622 A C := by
  intro hA hC
  have hCS := w917316 A w209814 w054985 w928473 w368621 hA
  exact ⟨w912395 A C hCF w756927 hRS w054985 hCS (w208960 hTR) hC,
    w927677 A C hCF w756927 hRS w054985 hCS w734784 hC⟩

theorem w448846 (w638046 : w017560) (w756927 : w227852)
    (w750199 : w522002) (w406982 : w218396) (w279836 : w637014) (w928473 : w643663)
    (w246785 : w688536) (hKW : w068704) (w224744 : w183595) (w095606 : w948250)
    (w885552 : w651625) (w257914 : w207837) (w795290 : w136042) (w333706 : w673999) :
    w624443 :=
  w638046 w756927 (w750199 w406982 w279836 w928473) w246785 hKW (w224744 w095606 w885552 w257914 w795290 w333706 w928473) w928473

theorem w679235 (hCF : w872613) (w756927 : w227852)
    (hRS : w995612) (w054985 : w944254) (w209814 : w663054) (w928473 : w643663)
    (w368621 : w498912) (w917316 : w866871) (hTR : w025597) (w208960 : w493600)
    (w734784 : w624443) (w491196 : w015580) : w143279 := by
  rintro ⟨A, w539986, hA⟩ C w190810 hC
  obtain ⟨h1, h2⟩ := w934842 (fun n e d t => A (n, e, d, t)) (fun n d => C (n, d))
    hCF w756927 hRS w054985 w209814 w928473 w368621 w917316 hTR w208960 w734784 hA hC
  obtain ⟨c1, c2⟩ := w491196 A C w539986 w190810
  exact ⟨_, _, c1, c2, h1, h2⟩

end w439130.v447140.v804606
