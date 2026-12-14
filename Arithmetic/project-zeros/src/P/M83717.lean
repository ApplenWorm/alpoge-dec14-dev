module

public import P.M69642
public import P.M50779
public import P.M49581
public import P.M96835
public import P.M52947
public import P.M07785
public import P.M70640
public import P.M45229

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466 w920300.w403676.w593334

theorem w110535 {A : v746865} (d : v622112 A) {k : ℕ} (E : w494126 A k) {p : ℤ × ℤ}
    (hp : IsCoprime p.1 p.2) (hoff : E.w932892 (v385319 p)) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.w492462) :
    ∃ c : Fin k → ℝ,
      (∀ v, (E.R v : ℝ) * (E.w629235 e).v857391 - (E.w629235 e).w625229 (E.g v) (E.z v) (E.R v) ≤ c v) ∧
      (∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        A.w546686 ℓ (w781849 p e) (E.w915440 e)) ∧
      ∑ v, Real.log |(E.u v p : ℝ)| * c v ≤ A.v918804 (w781849 p e) (E.w915440 e) := by
  classical
  obtain ⟨d', rfl⟩ : ∃ d', e = d' + 1 := ⟨e - 1, by omega⟩
  set D := E.tov999155 with hD
  set F : Multiset (Fin k) → A.M.Sub (Fin (d' + 1)) := fun m => w883580.w111032 D (d' + 1) m (d' + 1) with hF
  set rep : Fin k → Multiset (Fin k) := fun w => Multiset.replicate (2 * D.R w) w with hrep
  set pre : ℕ → Multiset (Fin k) := fun n =>
    ∑ w ∈ Finset.univ.filter (fun w : Fin k => (w : ℕ) < n), rep w with hpre
  set c : Fin k → ℝ := fun v => w322504.w553964 (F (pre v + rep v)) - w322504.w553964 (F (pre v)) with hc
  have w494584 : ∀ v : Fin k, Finset.univ.filter (fun w : Fin k => (w : ℕ) < (v : ℕ) + 1) =
      insert v (Finset.univ.filter (fun w : Fin k => (w : ℕ) < v)) := by
    intro v
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
      · exact Or.inr h'
      · exact Or.inl (Fin.ext h')
    · rintro (rfl | h)
      · omega
      · omega
  have hnot : ∀ v : Fin k, v ∉ Finset.univ.filter (fun w : Fin k => (w : ℕ) < v) := by
    intro v
    simp
  have w949282 : ∀ v : Fin k, pre ((v : ℕ) + 1) = pre v + rep v := by
    intro v
    simp only [hpre]
    rw [w494584 v, Finset.sum_insert (hnot v), add_comm]
  have w264725 : pre k = w883580.w868658 D := by
    simp only [hpre]
    rw [Finset.filter_true_of_mem (fun w _ => w.isLt)]
    rw [Finset.sum_eq_multiset_sum]
    rfl
  have hsub : ∀ v : Fin k, pre v + rep v ≤ w883580.w868658 D := by
    intro v
    rw [← w949282 v, ← w264725]
    simp only [hpre]
    exact Finset.sum_le_sum_of_subset (fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      omega)
  have w800715 : ∀ v, (E.R v : ℝ) * (E.w629235 (d' + 1)).v857391 - (E.w629235 (d' + 1)).w625229 (E.g v) (E.z v) (E.R v) ≤ c v :=
    fun v => w524048 E he₁ he v (pre v) (hsub v)
  have hchain : ∀ ℓ : Nat.Primes, ∀ n : ℕ, E.w915440 (d' + 1) ≤ F (pre n) ∧
      ENNReal.ofReal (∑ v ∈ Finset.univ.filter (fun w : Fin k => (w : ℕ) < n),
          (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        (A.pl ℓ).T.rel ((A.w199037 ℓ (F (pre n))).map (w781849 p (d' + 1)))
          ((A.w199037 ℓ (E.w915440 (d' + 1))).map (w781849 p (d' + 1))) := by
    intro ℓ n
    induction n with
    | zero =>
      have h0 : pre 0 = 0 := by simp [hpre]
      have hF0 : F (pre 0) = E.w915440 (d' + 1) := by
        rw [h0]
        exact w883580.w892096 D (d' + 1)
      refine ⟨hF0.ge, ?_⟩
      have hemp : Finset.univ.filter (fun w : Fin k => (w : ℕ) < 0) = ∅ := by
        ext w
        simp
      rw [hemp, Finset.sum_empty, ENNReal.ofReal_zero]
      exact zero_le
    | succ n ih =>
      obtain ⟨hle, hrel⟩ := ih
      by_cases hn : n < k
      · set v : Fin k := ⟨n, hn⟩ with w573381
        have w865778 : (v : ℕ) = n := rfl
        have hps := w949282 v
        rw [w865778] at hps
        have w596599 := w494584 v
        rw [w865778] at w596599
        obtain ⟨w465220, w237594⟩ := w689070 E hp hoff ℓ d' v (pre n) (2 * D.R v)
        refine ⟨?_, ?_⟩
        · rw [hps]; exact hle.trans w465220
        · rw [w596599, Finset.sum_insert (by rw [← w865778]; exact hnot v), hps]
          rw [w101176 ℓ (w781849 p (d' + 1)) hle w465220]
          have w144612 : c v = w322504.w553964 (F (pre n + rep v)) - w322504.w553964 (F (pre n)) := by
            simp only [hc, w865778]
          rw [w144612]
          refine ENNReal.ofReal_add_le.trans (add_le_add w237594 hrel)
      · have w596599 : Finset.univ.filter (fun w : Fin k => (w : ℕ) < n + 1) =
            Finset.univ.filter (fun w : Fin k => (w : ℕ) < n) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> intro _ <;> omega
        have hps : pre (n + 1) = pre n := by simp only [hpre]; rw [w596599]
        rw [w596599, hps]
        exact ⟨hle, hrel⟩
  have hc0 : ∀ v, 0 ≤ c v := by
    intro v
    obtain ⟨w465220, -⟩ := w689070 E hp hoff ⟨2, Nat.prime_two⟩ d' v (pre v) (2 * D.R v)
    have := w322504.w168669 w465220
    simp only [hc]
    linarith
  have hτ : ∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
      A.w546686 ℓ (w781849 p (d' + 1)) (E.w915440 (d' + 1)) := by
    intro ℓ
    obtain ⟨-, hrel⟩ := hchain ℓ k
    rw [Finset.filter_true_of_mem (fun w _ => w.isLt), w264725] at hrel
    have hF' : F (w883580.w868658 D) = E.w977455 (d' + 1) (d' + 1) :=
      w883580.w121484 D (by omega)
    rw [hF'] at hrel
    refine hrel.trans ?_
    unfold v746865.w546686
    apply w924590.w473026 (A.pl ℓ).T.tow924590
    calc (A.w199037 ℓ (E.w977455 (d' + 1) (d' + 1))).map (w781849 p (d' + 1))
        ≤ A.w199037 ℓ ((E.w977455 (d' + 1) (d' + 1)).map (w837720 ℚ (w781849 p (d' + 1)))) := A.w536965 ℓ _ _
      _ = A.w199037 ℓ ((E.w915440 (d' + 1)).map (w837720 ℚ (w781849 p (d' + 1)))) := by
        rw [w668174.w110156, ← E.w515711 (d' + 1) hoff.1, E.w203641 (d' + 1) hoff]
  refine ⟨c, w800715, hτ, ?_⟩
  set s : Finset Nat.Primes := Finset.univ.biUnion fun v =>
    (w668174.w938316 (w668174.w746958 E hoff v)).toFinset with hs
  have hw : A.v968609 (E.w915440 (d' + 1)) := v746865.w797744 E.tov999155 E.fin (d' + 1)
  have hfin : ∀ ℓ : Nat.Primes, A.w546686 ℓ (w781849 p (d' + 1)) (E.w915440 (d' + 1)) ≠ ⊤ :=
    fun ℓ => v746865.w892656 ℓ (d.summable _ _ hw)
  have h1 : ∀ ℓ : Nat.Primes, ∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v ≤
      A.w884184 ℓ (w781849 p (d' + 1)) (E.w915440 (d' + 1)) := fun ℓ => by
    rw [v746865.w868590]
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin ℓ)).1 (hτ ℓ)
  have w463900 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h2 : ∀ v, Real.log |(E.u v p : ℝ)| =
      ∑ ℓ ∈ s, (padicValInt ℓ (E.u v p) : ℝ) * Real.log ℓ := by
    intro v
    rw [w668174.w534353 (s := s) (u := E.u v p) (fun ℓ hℓ => by
      rw [hs, Finset.mem_biUnion]
      exact ⟨v, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hℓ⟩)]
  have hsum := w337974 (A := A) (t := w781849 p (d' + 1)) (S := E.w915440 (d' + 1)) (d.summable _ _ hw)
  have hnn : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * A.w884184 ℓ (w781849 p (d' + 1)) (E.w915440 (d' + 1)) := fun ℓ =>
    mul_nonneg (w463900 ℓ) (by rw [v746865.w868590]; exact ENNReal.toReal_nonneg)
  calc ∑ v, Real.log |(E.u v p : ℝ)| * c v
      = ∑ v, c v * ∑ ℓ ∈ s, (padicValInt ℓ (E.u v p) : ℝ) * Real.log ℓ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [h2 v, mul_comm]
    _ = ∑ ℓ ∈ s, Real.log ℓ * ∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ ℓ ∈ s, Real.log ℓ * A.w884184 ℓ (w781849 p (d' + 1)) (E.w915440 (d' + 1)) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h1 ℓ) (w463900 ℓ)
    _ ≤ A.v918804 (w781849 p (d' + 1)) (E.w915440 (d' + 1)) := by
        unfold v746865.v918804
        exact hsum.sum_le_tsum s (fun ℓ _ => hnn ℓ)

end w920300.w403676
