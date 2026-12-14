module
public import P.M19796

@[expose] public section

noncomputable section

namespace w439130.w611278

open w357961 w357961.w560388.w846893 MvPolynomial w439130

private theorem w796135 (x : ℤ) : 0 ≤ v023688 x := Real.log_nonneg (le_max_left _ _)

private theorem w135669 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : w271546 p dep K ω γ ≤ w271546 p dep K ω γ' :=
  fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

private theorem w826001 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') (r : w300491 p κ (v129527 K fun _ : ι => n)) (τ : ι → ℝ) {γ γ' : ℕ → ℝ}
    (hγ : ∀ j, γ j ≤ γ' j) (U : ℕ → φ → v129527 K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ' U j
  | 0 => le_rfl
  | j + 1 => by
    have hk' : w271546 p (fun _ : ι => n) K 1 k ≤ w271546 p (fun _ : ι => n) K 1 k' :=
      w135669 (by exact_mod_cast hk)
    have h0 : w783971 p K n k r ≤ w783971 p K n k' r := by
      unfold w783971
      exact Submodule.map_mono (inf_le_inf_left _ (w135669 (by exact_mod_cast hk)))
    have ih := w826001 p K n hk r τ hγ U j
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf hk' (w135669 (hγ j)))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup le_rfl h0) ih) hk'))

private theorem w786542 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (u : ι) :
    w199037 p (fun _ : ι => 2) (w080701.w702044 p) (X u) ∈
      w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 1 := by
  have := Fintype.ofFinite ι
  classical
  have h := w952297 (p := p) (dep := fun _ : ι => 2) (K := w080701.w702044 p)
    (fun _ => by norm_num) (isHomogeneous_X (w080701.w702044 p) u)
  exact w606670.2 fun a ha => by rw [w423200.1 h a ha]; norm_num

private theorem w858392 {ι : Type} (K Q : ℕ) (hK : 1 ≤ K) {J : ℝ} (w513829 : 0 ≤ J) (u : ι) :
    v665907 K Q J (X u : MvPolynomial ι ℤ) := by
  classical
  refine ⟨(totalDegree_X u).le.trans hK, fun m => ?_⟩
  rw [coeff_X]
  split_ifs <;> simpa [v023688] using w513829

theorem w639588 : w752203 := by
  intro w170365 w573414 w164660 ι _ _ V k hk η hη
  obtain ⟨T, k₁, p₀, w513829⟩ := w573414 ι V (k + 1)
  obtain ⟨C₀, p₁, hT⟩ := w164660 ι V (k + 1) T k₁
  set C : ℝ := max C₀ 0 with hC
  set a : ℕ := ⌈(C + 1) / η⌉₊ + 1 with ha
  have ha0 : 0 < a := Nat.succ_pos _
  have w200222 : C + 1 ≤ a * η := by
    have h1 : (C + 1) / η ≤ a := by
      rw [ha]; push_cast; exact (Nat.le_ceil _).trans (by linarith)
    rwa [div_le_iff₀ hη] at h1
  obtain ⟨k', hk'⟩ := hT a ha0
  set D : ℕ := ∑ i, (V.eqn i).totalDegree with hD
  set K : ℕ := k + k' + a + p₀ + p₁ + Fintype.card ι + Fintype.card V.dependent + D + 2 with w423438
  obtain ⟨J₀', Q, hQ⟩ := w170365 ι V.dependent Unit 2 1 K (by omega) (by omega)
    (by simp; omega) (by norm_num) (by omega) (by omega)
  set L : ℝ := ∑ i, ∑ m ∈ (V.eqn i).support, v023688 ((V.eqn i).coeff m) with hL
  have w262360 : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun m _ => w796135 _
  refine ⟨max (max (J₀' : ℝ) (Q * L)) 1, ?_⟩
  intro J z τ u γ M hJ₀ hτ hz hzu hγ hM w779513 w354958 hP
  have hJ1 : 1 ≤ J := (le_max_right _ _).trans hJ₀
  have w632629 : 0 < J := by linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  by_contra hlt
  push Not at hlt
  have w472424 : ∀ i, v665907 K Q J (V.eqn i) ∧ eval z (V.eqn i) = 0 := by
    intro i
    refine ⟨⟨?_, fun m => ?_⟩, hz i⟩
    · have : (V.eqn i).totalDegree ≤ D :=
        Finset.single_le_sum (f := fun i => (V.eqn i).totalDegree) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    · have hm : v023688 ((V.eqn i).coeff m) ≤ L := by
        by_cases hm : m ∈ (V.eqn i).support
        · calc v023688 ((V.eqn i).coeff m) ≤ ∑ m ∈ (V.eqn i).support, v023688 ((V.eqn i).coeff m) :=
                Finset.single_le_sum (f := fun m => v023688 ((V.eqn i).coeff m))
                  (fun _ _ => w796135 _) hm
            _ ≤ L := Finset.single_le_sum
                (f := fun i => ∑ m ∈ (V.eqn i).support, v023688 ((V.eqn i).coeff m))
                (fun _ _ => Finset.sum_nonneg fun _ _ => w796135 _) (Finset.mem_univ i)
        · rw [notMem_support_iff.1 hm]; simpa [v023688] using w262360
      calc (Q : ℝ) * v023688 ((V.eqn i).coeff m) ≤ Q * L :=
            mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
        _ ≤ J := (le_max_right _ _).trans ((le_max_left _ _).trans hJ₀)
  have w922105 : v023688 (z u) ≤ J / 4 := by
    have := (hτ u).1
    have := (hτ u).2.2
    nlinarith
  have w502249 : a * γ + C + 1 / (K : ℝ) ≤ a * (v023688 (z u) / J) := by
    have h1 : γ + η < v023688 (z u) / J := by rw [lt_div_iff₀ w632629]; exact hlt
    have h2 : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hK1
    have h3 : (a : ℝ) * (γ + η) ≤ a * (v023688 (z u) / J) :=
      mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)
    nlinarith
  obtain ⟨p, hp, w729626, w344882, w532567⟩ := hQ J z V.eqn (fun _ _ => X u) (fun _ _ => a) τ
    (fun _ => a * γ + C) M ((le_max_left _ _).trans ((le_max_left _ _).trans hJ₀))
    (fun l => ⟨(hτ l).1, (hτ l).2.2⟩) w472424
    (fun j _ => ⟨fun _ => ⟨w858392 K Q (by omega) w632629.le u, show a ≤ K by omega, by simpa using hzu,
        by simpa using w922105⟩, fun x y h => (h (Subsingleton.elim x y)).elim,
      by positivity, by simpa using w502249⟩)
    hM (w354958.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ K by omega)) w632629.le))
  obtain ⟨P, R, w248363, w937202, w116809, hPz, hPR⟩ := hP p (by omega) w729626
  have hA : P - w199037 p _ _ (X u) * R ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 (k + 1 : ℕ) := by
    refine Submodule.sub_mem _ (w135669 (by push_cast; linarith) w248363) ?_
    exact w135669 (by push_cast; linarith) (w294710 (w786542 p u) w937202)
  obtain ⟨B, hB, w969555⟩ := w513829 p (by omega) _ hA fun S _ _ x hx => by
    rw [map_sub, hPR S x hx, sub_self]
  have hΔ : ¬ (p : ℤ) ∣ eval z V.Δ := fun h => w729626 (h.trans w779513)
  obtain ⟨P', hP', w535245⟩ := hk' p (by omega) τ (fun l => ⟨(hτ l).2.1, by linarith [(hτ l).2.2]⟩)
    u γ P R B (w135669 (by push_cast; linarith) w248363)
    (w135669 (by push_cast; linarith) w937202) w116809 hB w969555 z hz hΔ hPz
  apply w535245
  apply w532567
  have hmono := w826001 p (w080701.w702044 p) 2 (show k' ≤ K by omega) (V.v064536 p) τ
    (γ := fun _ => a * γ + C₀) (γ' := fun _ => a * γ + C)
    (fun _ => by linarith [le_max_left C₀ 0])
    (fun _ (_ : Unit) => w199037 p (fun _ : ι => 2) (w080701.w702044 p) (X u) ^ a) 1 hP'
  simp only [map_X]
  exact hmono

end w439130.w611278
