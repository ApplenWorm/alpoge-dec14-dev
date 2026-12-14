import P.M88757
import P.M34083
import P.M85731

open scoped BigOperators
noncomputable section

namespace w403962.w820376.w049159
open w439130 w357961 w357961.w560388.w846893 MvPolynomial

set_option maxHeartbeats 4000000 in
private theorem w801474 {G : ℕ → ℕ}
    (hc : ∀ d N n k a a' κ E : ℕ, d * (E + E * N + κ * a') ≤ G (d + N + n + k + a + a' + κ + E))
    (w795580 : ∀ d N n k a a' κ E s w040448 : ℕ,
      w040448 ≤ (d + a' + (d * (E + E * N) + κ + 1) + s + 2) ^ 4 →
      1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
        d * (k + (E * N + κ * a' + k) + E) + w040448 ≤ G (d + N + n + k + a + a' + κ + E + s)) :
    w003258.w615660 G := by
  intro d N n k a a' κ E hn
  refine ⟨d * (E + E * N + κ * a'), hc d N n k a a' κ E, fun Γ k' hk' => ?_⟩
  obtain ⟨w040448, w352744, hD⟩ :=
    w820376.w057328.w973225 d a' (d * (E + E * N) + κ + 1) (fun i => Γ i)
  rw [Fin.sum_univ_eq_sum_range (fun j => Γ j) d] at w352744
  have hk₀ := (w795580 d N n k a a' κ E _ w040448 w352744).trans hk'
  clear hk'
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro p _ K α β σ μ _ _ _ _ _ _ den num e u mon τ γ' t s γ hden w295639 hsurj hτ w387345 w225853 w528902 hγ
    x hx
  obtain ⟨-, -, -, w887421, -⟩ := w508681 p K (m + 1)
  have w578897 : 1 ≤ k' := by omega
  have w058584 : k ≤ k' := by omega
  have w352744 : (w040448 : ℝ) ≤ k' := by exact_mod_cast (show w040448 ≤ k' by omega)
  have hA1 : (d : ℝ) * (E + k) ≤ k' := by exact_mod_cast (show d * (E + k) ≤ k' by omega)
  have hA2 : (2 * E * (N + 1) + a + k + E + d * (E + k + 1) : ℝ) ≤ k' := by
    exact_mod_cast (show 2 * E * (N + 1) + a + k + E + d * (E + k + 1) ≤ k' by omega)
  have w427030 : (d * (k + (E * N + κ * a' + k) + E) + w040448 : ℝ) ≤ k' := by
    exact_mod_cast (show d * (k + (E * N + κ * a' + k) + E) + w040448 ≤ k' by omega)
  have w076856 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have w336326 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have w916769 : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
  have w551961 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  have w846707 : 0 ≤ t := (w551961 (.inr (.inl 0))).trans (hτ _).2
  have hs₀ : (0 : ℝ) ≤ d * (k + (E * N + κ * a' + k) + E) := by positivity
  unfold w487073.v801307.w363468 at w225853
  choose 𝒳 w015779 w048716 hloc form w799991 w755710 w000349 using w225853
  set τ' := fun q : w487073.v801307.w195809 α β μ × Fin d => τ q.1 with hτ'
  set U : ℕ → Unit → v129527 K (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) := fun j _ =>
    (∏ i, w199037 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K
        (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
      (if j = 0 then 1 else Γ (j - 1)) with hU
  set w625294 := w783971 p K (m + 1) k' (w003258.w606065.w627607 p K (m + 1) den num e u a E
      mon) with w271105
  set Z := fun j => null p K (m + 1) k' (w003258.w606065.w627607 p K
      (m + 1) den num e u a E mon) τ' γ U j with w512847
  have hx' : ∀ Q ∈ Z (d + 1), ev K
      (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) x Q = 0 := hx
  set w929335 := fun i : Fin d => w199037 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 1), i)) with w075897
  set w048350 := fun i : Fin d => w199037 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 0), i)) with w051239
  set w597595 := fun i : Fin d => w199037 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 2), i)) with w623420
  set w103826 := fun i : Fin d => w199037 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 3), i)) with w703229
  set ub := fun i : Fin d => w199037 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K
      (X (.inl (.inl u), i)) with w108786
  set w381785 := fun i : Fin d => w199037 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K
    (rename (fun l => w003258.w606065.w590413 (μ := μ) i (Sum.inl l))
        (map (w487073.v801307.w479697 K m) (den i))) with w440617
  set w448691 := fun i : Fin d => w199037 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K
    (rename (fun s => w003258.w606065.w590413 (μ := μ) i (Sum.inl (e s)))
        (form i)) with w170025
  set P := fun i : Fin d => w759676.v576004 p K (m + 1)
      (w003258.w606065.w590413 (μ := μ) (α := α) (β := β) i) with hP
  set V := fun i : Fin d => (𝒳 i).map (P i).toLinearMap with hV
  have w416294 : U 0 () = ∏ i, w597595 i := by simp only [hU, w623420, ↓reduceIte, pow_one]
  have hUs : ∀ j, U (j + 1) () = (∏ i, w103826 i) ^ Γ j := fun j => by
    simp only [hU, w703229, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hX1 : ∀ (l : w487073.v801307.w195809 α β μ) (i : Fin d),
      w199037 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K
              (X (l, i)) ∈ w271546 p _ K 1 1 :=
    fun l i => w487073.v801307.w786542 m 1 (l, i) zero_le_one
  have w041117 : ∀ (l : w487073.v801307.w195809 α β μ) (i : Fin d),
      w199037 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K (X (l, i)) ∈ w271546 p _ K τ'
              (τ l) :=
    fun l i => w487073.v801307.w786542 m τ' (l, i) (w551961 l)
  have w837071 : ∀ i, w381785 i ∈ w271546 p
      (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K 1 N := fun i => by
    refine w759676.w364079 ?_ (w487073.v801307.w094907 m
      (rename (fun l => w003258.w606065.w590413 (μ := μ) i (Sum.inl l))
          (map (w487073.v801307.w479697 K m) (den i))) 1 1 zero_le_one
      fun _ _ => le_rfl)
    have h1 := (totalDegree_rename_le
        (fun l => w003258.w606065.w590413 (μ := μ) (β := β) i (Sum.inl l)) _).trans
      ((w487073.v801307.w889084 (w487073.v801307.w479697 K m) (den i)).trans (hden i))
    rw [one_mul]
    exact_mod_cast h1
  have w696204 : ∀ i, w381785 i ∈ w271546 p
      (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K τ' (t * N) :=
      fun i => by
    refine w759676.w364079 ?_ (w487073.v801307.w094907 m
      (rename (fun l => w003258.w606065.w590413 (μ := μ) i (Sum.inl l))
          (map (w487073.v801307.w479697 K m) (den i))) τ' t w846707 fun l
          _ => (hτ l.1).2)
    have h1 := (totalDegree_rename_le
        (fun l => w003258.w606065.w590413 (μ := μ) (β := β) i (Sum.inl l)) _).trans
      ((w487073.v801307.w889084 (w487073.v801307.w479697 K m) (den i)).trans (hden i))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) w846707
  have w990671 : ∀ i, w448691 i ∈ w271546 p
      (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K 1 κ := fun i => by
    refine w759676.w364079 ?_ (w487073.v801307.w094907 m
      (rename (fun s => w003258.w606065.w590413 (μ := μ) i (Sum.inl (e s))) (form i)) 1
          1 zero_le_one
      fun _ _ => le_rfl)
    have h1 := (totalDegree_rename_le
        (fun s => w003258.w606065.w590413 (μ := μ) (β := β) i (Sum.inl (e s))) _).trans
      (w755710 i).totalDegree_le
    rw [one_mul]
    exact_mod_cast h1
  have w990476 : ∀ i, w448691 i ∈ w271546 p
      (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K τ' (t * κ) :=
      fun i => by
    refine w759676.w364079 ?_ (w487073.v801307.w094907 m
      (rename (fun s => w003258.w606065.w590413 (μ := μ) i (Sum.inl (e s))) (form i))
          τ' t w846707 fun l _ => (hτ l.1).2)
    have h1 := (totalDegree_rename_le
        (fun s => w003258.w606065.w590413 (μ := μ) (β := β) i (Sum.inl (e s))) _).trans
      (w755710 i).totalDegree_le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) w846707
  have hR1 : ∀ i, w929335 i - w048350 i * w381785 i ∈ w625294 :=
      fun i => w003258.w606065.w823502 den num e u a E mon m k' w578897 i
  have w043364 : ∀ i, w597595 i - ub i ^ a * w929335 i ^ E ∈ w625294 :=
    fun i => w003258.w606065.w769587 den num e u a E mon m k' w578897 i
  have hPdeg : ∀ i (ω : w487073.v801307.w195809 α β μ × Fin d → ℝ) (c : ℝ) A,
      A ∈ w271546 p (fun _ : α ⊕ β => m + 1) K (ω ∘ w003258.w606065.w590413 (μ := μ) i) c →
        P i A ∈ w271546 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K ω c :=
    fun i => (w887421 (w003258.w606065.w590413 i)
        (w003258.w606065.w457772 i)).1
  have w151981 : ∀ i,
      (w783971 p K (m + 1) k (w759676.w008463 p K (m + 1) (den i) (num i))).map (P
          i).toLinearMap ≤ w625294 :=
    fun i => (Submodule.map_mono (w759676.w680634 w058584 _)).trans
      (w003258.w606065.w376706 den num e u a E mon (m + 1) k' w887421 i)
  have w224487 : ∀ i (M : Submodule K (v129527 K fun _ : α ⊕ β => m + 1)) (c : ℝ) A,
      A ∈ M * w271546 p (fun _ : α ⊕ β => m + 1) K 1 c →
        P i A ∈
          M.map (P i).toLinearMap * w271546 p
              (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K 1 c := by
    intro i M c A hA
    have h1 := Submodule.mem_map_of_mem (f := (P i).toLinearMap) hA
    rw [Submodule.map_mul] at h1
    exact mul_le_mul' le_rfl
        (Submodule.map_le_iff_le_comap.2 fun B hB => Submodule.mem_comap.2 (hPdeg i 1 c B hB)) h1
  have w344368 : ∀ i, P i (w759676.w128597 p K (m + 1) (β := β) (den i)) = w381785 i :=
      fun i => by
    rw [w487073.v801307.w372345]
    exact w003258.w606065.w161766 (m + 1) w887421 i Sum.inl _
  have w577635 : ∀ i, P i (w759676.w072006 p K (m + 1) (β := β) u) = ub i := fun i => by
    rw [w487073.v801307.w264736, ← rename_X (R := K) (Sum.inl : α → α ⊕ β) u]
    exact (w003258.w606065.w161766 (m + 1) w887421 i Sum.inl (X u)).trans
        (by rw [rename_X]; try rfl)
  have w627885 : ∀ i, P i (w199037 p _ K (rename (fun s => Sum.inl (e s)) (form i))) = w448691 i :=
    fun i => w003258.w606065.w161766 (m + 1) w887421 i _ _
  have w774620 : ∀ i, V i ≤ w271546 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K 1 k :=
    fun i => Submodule.map_le_iff_le_comap.2 fun Q hQ => Submodule.mem_comap.2
        (hPdeg i 1 k Q (w015779 i hQ))
  have w698382 : ∀ i, V i ≤ w271546 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K τ' γ' :=
    fun i => Submodule.map_le_iff_le_comap.2 fun Q hQ => Submodule.mem_comap.2
        (hPdeg i τ' γ' Q (w048716 i hQ))
  have w570251 : ∀ q : Fin d → v129527 K
      (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1), (∀ i, q i ∈ V i) →
      ∏ i, w929335 i ^ E * q i ∈ Z 1 := by
    intro q hq
    have w912812 : ∀ i, q i ∈ w271546 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K 1 k :=
      fun i => w774620 i (hq i)
    have hrep : ∀ i, ∃ B, B ∈ w271546 p
        (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K 1 k ∧
        w929335 i ^ E * q i - w597595 i * B ∈ w625294 * w271546 p
            (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K 1
          (2 * E * (N + 1) + a + k + E) := by
      intro i
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      have w694074 : P i Q = q i := hQq
      obtain ⟨B, hB, w641823⟩ := hloc i Q hQ
      have w982678 : P i B ∈ w271546 p
          (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K 1 k := hPdeg i 1 k B hB
      refine ⟨P i B, w982678, ?_⟩
      have hrel : w381785 i ^ E * (q i - ub i ^ a * P i B) ∈ w625294 * w271546 p
          (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K 1 k := by
        have h1 := w224487 i _ k _ w641823
        simp only [map_mul, map_pow, map_sub] at h1
        rw [w344368, w577635, w694074] at h1
        exact mul_le_mul' (w151981 i) le_rfl h1
      have hx1 : w929335 i ∈ w271546 p
          (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K 1 (N + 1) :=
        w759676.w364079 (by linarith) (hX1 _ i)
      have hy1 : w048350 i * w381785 i ∈ w271546 p
          (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K 1 (N + 1) :=
        w759676.w364079 (by linarith) (w294710 (hX1 _ i) (w837071 i))
      have w462571 := w487073.v801307.w615887 (M := w625294) (by positivity) hx1 hy1 (hR1 i) E
      have hdiff : q i - ub i ^ a * P i B ∈ w271546 p
          (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K 1
          (a + k) := by
        refine sub_mem (w759676.w364079 (by linarith) (w912812 i)) ?_
        exact w759676.w364079 (le_of_eq (by ring)) (w294710 (w539713 (hX1 _ i) a) w982678)
      have e1 : w929335 i ^ E * q i - w597595 i * P i B =
          (w929335 i ^ E - (w048350 i * w381785 i) ^ E) * (q i - ub i ^ a * P i B) +
            (w381785 i ^ E * (q i - ub i ^ a * P i B)) * w048350 i ^ E -
              (w597595 i - ub i ^ a * w929335 i ^ E) * P i B := by ring
      have w530810 : (0 : ℝ) ≤ 2 * E * (N + 1) := by positivity
      rw [e1]
      refine sub_mem (add_mem ?_ ?_) ?_
      · exact w759676.w585190 le_rfl
          (by linarith) (w759676.w070643 w462571 hdiff)
      · exact w759676.w585190 le_rfl
          (by linarith) (w759676.w070643 hrel (w539713 (hX1 _ i) E))
      · exact w759676.w585190 le_rfl
          (by linarith) (w759676.w070643
              (w759676.w127800 le_rfl (w043364 i)) w982678)
    choose B hB w881476 using hrep
    have hc0 : (0 : ℝ) ≤ E + k + 1 := by positivity
    have hdiff := w487073.v801307.w207868 (M := w625294) Finset.univ (fun i => w929335 i ^ E * q i)
        (fun i => w597595 i * B i) hc0
      (fun i _ => w759676.w364079 (by linarith)
          (w294710 (w539713 (hX1 _ i) E) (w912812 i)))
      (fun i _ => w759676.w364079 (by linarith) (w294710 (hX1 _ i) (hB i)))
          (fun i _ => w881476 i)
    rw [Finset.card_univ, Fintype.card_fin] at hdiff
    have w285732 : ∏ i, w597595 i * B i ∈
        Submodule.span K {∏ i, w597595 i} * w271546 p
            (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K 1
            (d * k) := by
      rw [Finset.prod_mul_distrib]
      refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
      have h1 := w487073.v801307.w923681 Finset.univ B (fun _ => (k : ℝ)) fun i _ => hB i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    refine w759676.w306543 (j := 0) ?_ ?_ ?_
    · have h1 := w487073.v801307.w923681 Finset.univ (fun i => w929335 i ^ E * q i)
          (fun _ => (E + k : ℝ))
        fun i _ =>
        w759676.w364079 (le_of_eq (by ring)) (w294710 (w539713 (hX1 _ i) E) (w912812 i))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact w759676.w364079 hA1 h1
    · have h1 := w487073.v801307.w923681 Finset.univ (fun i => w929335 i ^ E * q i)
        (fun _ => (γ' + E * τ (.inr (.inl 1)) : ℝ)) fun i _ =>
          w759676.w364079 (le_of_eq
              (by ring)) (w294710 (w539713 (w041117 _ i) E) (w698382 i (hq i)))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact w759676.w364079 w528902 h1
    · intro f
      cases f
      rw [w416294]
      have e2 : ∏ i, w929335 i ^ E * q i =
          ∏ i, w597595 i * B i + (∏ i, w929335 i ^ E * q i - ∏ i, w597595 i * B i) := by ring
      rw [e2]
      refine add_mem (w759676.w585190 (le_sup_left.trans le_sup_left) ?_ w285732)
        (w759676.w585190 (le_sup_right.trans le_sup_left) ?_ hdiff)
      · have : (d : ℝ) * k ≤ d * (E + k) := mul_le_mul_of_nonneg_left (by linarith) w579870
        linarith
      · linarith
  have w886603 : ∀ i, w381785 i ^ E * w448691 i ^ a' ∈
      (V i ⊔ w625294) * w271546 p
          (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K 1 k := fun i => by
    have h1 := w224487 i _ k _ (w000349 i)
    simp only [map_mul, map_pow] at h1
    rw [w344368, w627885, Submodule.map_sup] at h1
    exact mul_le_mul' (sup_le_sup le_rfl (w151981 i)) le_rfl h1
  have w776970 : ∏ i, w929335 i ^ E * (w381785 i ^ E * w448691 i ^ a') ∈
      (Z 1 ⊔ w625294) * w271546 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K 1
          (d * (k + (E * N + κ * a' + k) + E)) := by
    have hc₁ : (0 : ℝ) ≤ E * N + κ * a' + k := by positivity
    have h1 := w487073.v801307.w397001 V w625294 (Z 1) (fun i => w929335 i ^ E)
        (fun i => w381785 i ^ E * w448691 i ^ a')
      (c := (k : ℝ)) (c₁ := (E * N + κ * a' + k : ℝ)) (c₂ := (E : ℝ)) w532320 hc₁ w076856
      (fun i => (w774620 i).trans (w759676.w364079 (by
        have := mul_nonneg w076856 w595136
        have := mul_nonneg w336326 w916769
        linarith)))
      (fun i => w759676.w364079 (le_of_eq (by ring)) (w539713 (hX1 _ i) E))
      w570251 w886603
      (fun i => w759676.w364079 (by linarith)
          (w294710 (w539713 (w837071 i) E) (w539713 (w990671 i) a')))
    rw [Fintype.card_fin] at h1
    exact h1
  set g := ∏ i, w929335 i ^ E * w381785 i ^ E with hg
  set α' := fun (i : Fin d) (j : μ) => (form i).coeff (mon j) with hα'
  set ℓ := fun (b : Fin d → μ) (i : Fin d) => ∑ j, α' i j •
    w199037 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K
            (X (.inr (.inr (.inr (b i, j, true))), i))
            with hℓ
  set tt := fun (b : Fin d → μ) (i : Fin d) =>
    w199037 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K
            (X (.inr (.inr (.inl (b i))), i)) with w654578
  set w340883 := fun (b : Fin d → μ) (i : Fin d) => ∑ j, α' i j •
    w199037 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K
            (X (.inr (.inr (.inr (b i, j, false))), i))
            with w920957
  set F' := fun (b : Fin d → μ) (j : ℕ) => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, w103826 i' ^ Γ i else w448691 i ^ a'
        with hF'
  have w690706 : ∀ i, w448691 i = ∑ j, α' i j • w199037 p
      (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K
      (rename (fun s => w003258.w606065.w590413 (μ := μ) i (Sum.inl (e s)))
          (monomial (mon j) (1 : K))) :=
      fun i => by
    have h1 := congrArg
        (fun F => w199037 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K
      (rename (fun s => w003258.w606065.w590413 (μ := μ) i (Sum.inl (e s))) F))
          (w003258.w606065.w444929 mon w295639 hsurj (w755710 i))
    simp only [map_sum, map_smul] at h1
    exact h1
  have w290263 : ∀ b i, ℓ b i - (tt b i * w448691 i + w103826 i * w340883 b i) ∈ w625294 := fun b i => by
    rw [w690706 i]
    simp only [hℓ, w920957]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_sub]
    exact Submodule.smul_mem _ _ (w003258.w606065.w282111 den num e u a E mon m
        k' w578897 i (b i) j)
  have w643909 : ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) = d * (E + E * N) + κ + 1 := by push_cast; ring
  have w660565 : (0 : ℝ) ≤ d * (E + E * N) := by positivity
  have w036437 : (1 : ℝ) ≤ ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) := by rw [w643909]; linarith
  have w003901 : g ∈ w271546 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K 1
      ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) := by
    have h1 := w487073.v801307.w923681 Finset.univ (fun i => w929335 i ^ E * w381785 i ^ E)
        (fun _ => (E + E * N : ℝ))
        fun i _ =>
      w759676.w364079 (le_of_eq
          (by ring)) (w294710 (w539713 (hX1 _ i) E) (w539713 (w837071 i) E))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact w759676.w364079 (by rw [w643909]; linarith) h1
  have w703883 : ∀ (b : Fin d → μ) (i : Fin d) (flag : Bool), ∑ j, α' i j •
      w199037 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K
              (X (.inr (.inr (.inr (b i, j, flag))), i)) ∈
        w271546 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K 1
                ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) :=
    fun b i flag => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (w759676.w364079 w036437 (hX1 _ i))
  have w147444 : ∀ (b : Fin d → μ) (j : Fin d), F' b (j + 1) ∈ w271546 p _ K 1 w040448 ∧
      F' b (j + 1) ∈ (Submodule.span K {(∏ i, w103826 i) ^ Γ j} ⊔ w625294 ⊔ Submodule.span K {F' b j}) *
        w271546 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K 1 w040448 :=
    fun b => hD p K (w487073.v801307.w195809 α β μ × Fin d) (m + 1) w625294 g w448691 (ℓ b) (tt b) w103826
        (w340883 b) w003901 fun i =>
      ⟨w759676.w364079 (by rw [w643909]; linarith) (w990671 i), w703883 b i true,
        w759676.w364079 w036437 (hX1 _ i), w759676.w364079 w036437 (hX1 _ i),
            w703883 b i false, w290263 b i⟩
  have w741465 : g ∈ w271546 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K τ'
      (d * (E * t + E * (t * N))) := by
    have h1 := w487073.v801307.w923681 Finset.univ (fun i => w929335 i ^ E * w381785 i ^ E)
      (fun _ => (E * t + E * (t * N) : ℝ)) fun i _ =>
        w294710 (w759676.w364079 (mul_le_mul_of_nonneg_left (hτ _).2 w076856) (w539713
            (w041117 _ i) E))
          (w539713 (w696204 i) E)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1
  have w408700 : ∀ (b : Fin d → μ) (j : ℕ), j < d →
      F' b (j + 1) ∈ w271546 p
          (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K τ' (γ (j + 1)) := by
    intro b j w080892
    have w110546 : 1 ≤ d := by omega
    set Af : ℕ → ℝ := fun i => ((a' + Γ i : ℕ) : ℝ) * s + ((d - 1 : ℕ) : ℝ) *
        ((Γ i : ℝ) * τ (.inr (.inl 3)))
      with w004698
    set w189078 : ℝ := (a' : ℝ) * (t * κ) with w190810
    have w819175 : 0 ≤ w189078 := by positivity
    have hfac : ∀ i : Fin d,
        (if (i : ℕ) < j + 1 then ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, w103826 i' ^ Γ i
        else w448691 i ^ a') ∈ w271546 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K τ'
          (if (i : ℕ) < j + 1 then Af i else w189078) := by
      intro i
      by_cases hi : (i : ℕ) < j + 1
      · rw [ite_eq_left hi, ite_eq_left hi]
        have w133444 : ℓ b i ∈ w271546 p
            (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K τ' s :=
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
              (w759676.w364079 (w387345 (b i) j) (w041117 _ i))
        have h1 := w487073.v801307.w923681 (Finset.univ.erase i) (fun i' => w103826 i' ^ Γ i)
          (fun _ => (Γ i : ℝ) * τ (.inr (.inl 3))) fun i' _ => w539713 (w041117 _ i') (Γ i)
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin,
          nsmul_eq_mul] at h1
        exact w294710 (w539713 w133444 (a' + Γ i)) h1
      · rw [ite_eq_right hi, ite_eq_right hi]
        exact w539713 (w990476 i) a'
    have w728137 := w487073.v801307.w923681 Finset.univ _
        (fun i : Fin d => if (i : ℕ) < j + 1 then Af i else w189078)
      fun i _ => hfac i
    have hsum : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else w189078) ≤
        ∑ i ∈ Finset.range (j + 1), Af i + d * w189078 := by
      have h1 : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else w189078) ≤
          ∑ i : Fin d, ((if (i : ℕ) < j + 1 then Af i else 0) + w189078) :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> linarith
      have h2 : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else 0) =
          ∑ i ∈ Finset.range (j + 1), Af i := by
        rw [Fin.sum_univ_eq_sum_range (fun i => if i < j + 1 then Af i else 0) d,
          ← Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      rw [Finset.sum_add_distrib, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at h1
      exact h1
    have w459112 : ∑ i ∈ Finset.range (j + 1), Af i = ∑ i ∈ Finset.range (j + 1),
        (((a' : ℝ) + (Γ i : ℝ)) * s + (Γ i : ℝ) * ((d : ℝ) - 1) * τ (.inr (.inl 3))) :=
      Finset.sum_congr rfl fun i _ => by
        simp only [w004698]
        push_cast [Nat.cast_sub w110546]
        ring
    have w538766 := hγ j w080892
    push_cast at w538766
    have w385885 : (d : ℝ) * w189078 = d * a' * t * κ := by rw [w190810]; ring
    refine w759676.w364079 ?_ (w294710 w741465 w728137)
    linarith [hsum, w459112, w538766, w385885]
  have w920414 : ∀ (b : Fin d → μ) (j : ℕ), j ≤ d →
      F' b j ∈ (Z (j + 1) ⊔ w625294) * w271546 p
          (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K 1
        (d * (k + (E * N + κ * a' + k) + E)) ∧ (1 ≤ j → F' b j ∈ Z (j + 1)) := by
    intro b j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, fun h => absurd h (by norm_num)⟩
      have e0 : F' b 0 = ∏ i, w929335 i ^ E * (w381785 i ^ E * w448691 i ^ a') := by
        simp only [hF', hg, Nat.not_lt_zero, ↓reduceIte]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by ring
      rw [e0]
      exact w776970
    | succ j ih =>
      intro hj
      have w080892 : j < d := hj
      have ih1 := (ih w080892.le).1
      obtain ⟨w795580, w477261⟩ := w147444 b ⟨j, w080892⟩
      have hle : (Submodule.span K {(∏ i, w103826 i) ^ Γ j} ⊔ w625294 ⊔ Submodule.span K {F' b j}) *
            w271546 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K 1 w040448 ≤
          (Submodule.span K {(∏ i, w103826 i) ^ Γ j} ⊔ w625294 ⊔ Z (j + 1)) *
            w271546 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K 1 k' := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        refine sup_le (sup_le ?_ ?_) ?_
        · exact mul_le_mul' (le_sup_left.trans le_sup_left) (w759676.w364079 w352744)
        · exact mul_le_mul' (le_sup_right.trans le_sup_left) (w759676.w364079 w352744)
        · exact (w487073.v801307.w407040 ih1).trans
            (mul_le_mul' (sup_le le_sup_right (le_sup_right.trans le_sup_left))
                (w759676.w364079 w427030))
      have hmem : F' b (j + 1) ∈ Z (j + 1 + 1) := by
        refine w759676.w306543 (j := j + 1) (w759676.w364079 w352744 w795580)
            (w408700 b j w080892) ?_
        intro f
        cases f
        rw [hUs j]
        exact hle w477261
      exact ⟨w759676.w127800 hs₀ (Submodule.mem_sup_left hmem), fun _ => hmem⟩
  have w655024 : ∀ l, ev K (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) x
      (w199037 p (fun _ : w487073.v801307.w195809 α β μ × Fin d => m + 1) K (X l)) =
          (x l).coeff 0 ^ p ^ m :=
      fun l => by
    rw [w003258.w606065.w666800, eval_X]
  have hp0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  rcases Nat.eq_zero_or_pos d with w579870 | w110546
  · subst w579870
    exfalso
    have h1 := hx' 1 (w759676.w306543 (j := 0) (w759676.w531832
        (Nat.cast_nonneg _))
      (w759676.w531832 (by simpa using w528902)) fun f => by
        cases f
        rw [w416294, Finset.univ_eq_empty, Finset.prod_empty]
        have h2 : (1 : v129527 K _) ∈ (Submodule.span K {1} ⊔ ⊥ ⊔ w625294) * w271546 p _ K 1 (k' : ℝ) :=
          w759676.w467095 ⊥ w625294 (w759676.w531832 (Nat.cast_nonneg _))
        rw [sup_bot_eq] at h2
        exact w759676.w585190 le_sup_left le_rfl h2)
    rw [map_one] at h1
    exact one_ne_zero h1
  by_contra hcon
  push Not at hcon
  have hnz : ∀ i, (x (.inr (.inl 1), i)).coeff 0 ≠ 0 ∧
      (eval (fun l => x (.inl (.inl l), i)) (den i)).coeff 0 ≠ 0 ∧
      (x (.inr (.inl 3), i)).coeff 0 ≠ 0 ∧
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ≠ 0 := by
    intro i
    have h := hcon i
    have w557112 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det =
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det.coeff 0 :=
      (RingHom.map_det (WittVector.constantCoeff (p := p) (R := K))
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i))).symm
    rw [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, ← w557112]
      at h
    simp only [ne_eq, mul_eq_zero, not_or] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hα0 : ∀ i, (fun j => α' i j) ≠ 0 := by
    intro i h0
    apply w799991 i
    rw [w003258.w606065.w444929 mon w295639 hsurj (w755710 i)]
    exact Finset.sum_eq_zero fun j _ => by
      rw [show (form i).coeff (mon j) = 0 from congrFun h0 j, zero_smul]
  have w908846 : ∀ i, ∃ b,
      ∑ j, α' i j * (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ m ≠ 0 := by
    intro i
    by_contra w264725
    push Not at w264725
    have w025206 :
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ m).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun j => α' i j, hα0 i, funext fun b => ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← w264725 b]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have w613992 := RingHom.map_det (iterateFrobenius K p m)
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0)
    have h1 :
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ^ p ^ m = 0 := by
      rw [← iterateFrobenius_def, w613992]
      exact w025206
    exact (hnz i).2.2.2 ((pow_eq_zero_iff hp0).1 h1)
  choose b hb using w908846
  have w000881 := hx' _ ((w920414 b d le_rfl).2 w110546)
  have w772004 : F' b d = g * ∏ i : Fin d,
      (ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, w103826 i' ^ Γ i) := by
    simp only [hF']
    exact congrArg (g * ·) (Finset.prod_congr rfl fun i _ => ite_eq_left i.isLt)
  rw [w772004, hg, map_mul, map_prod, map_prod] at w000881
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      (Finset.prod_ne_zero_iff.2 fun i _ => ?_) w000881
  · rw [map_mul, map_pow, map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)
    · simp only [w075897]
      rw [w655024]
      exact pow_ne_zero _ (hnz i).1
    · simp only [w440617]
      rw [w003258.w606065.w666800, eval_rename]
      have h2 := pow_ne_zero (p ^ m) (hnz i).2.1
      rw [w003258.w606065.w233588] at h2
      exact h2
  · rw [map_mul, map_pow, map_prod]
    refine mul_ne_zero (pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.2 fun i' _ => ?_)
    · simp only [hℓ]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, w655024]
      exact hb i
    · rw [map_pow]
      refine pow_ne_zero _ ?_
      simp only [w703229]
      rw [w655024]
      exact pow_ne_zero _ (hnz i').2.2.1

end w403962.w820376.w049159
namespace w403962.w820376.w057328
open w439130 w820376.w049159

theorem w627152.w372455 : w426908 w003258.w615660 := fun _ _ _ h =>
  w801474 (w698171 h) (w043394 h)

end w403962.w820376.w057328
