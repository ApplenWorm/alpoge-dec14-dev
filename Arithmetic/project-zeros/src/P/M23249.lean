module

public import P.M26907
public import P.M95856
public import P.M86277

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w117123

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem flat :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
      (∀ p : R.supp, ∀ b : Fin w231743.I,
        (R.L' p).w727536 w231743.a₀ (fun k : {k : R.w558414 // R.w600635 k = b} => R.S k.1) w231743.sc.n ⌈w231743.x ^ (a + 3)⌉₊) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun w402844 _ w908345 w066321 c B => ?_⟩
  refine ⟨max 8 (15 + 3 * ((a + 12) * cH + 10 * (a + 8))), fun w231743 R hx p b => ?_⟩
  have w418287 : 8 ≤ w231743.x := le_trans (le_max_left _ _) hx
  have hxC : 15 + 3 * ((a + 12) * cH + 10 * (a + 8)) ≤ w231743.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < w231743.x := by linarith
  have hx1 : 1 ≤ w231743.x := by linarith
  have ha := R.w128842
  have w702812 : (1 : ℝ) ≤ cH := by exact_mod_cast R.w146648
  have w400209 : 1 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by nlinarith
  have hη : 0 < w231743.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) w231743.w835297
  have w103363 := w231743.w551512
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.w309291
  have w018422 : 0 < R.w253013 := div_pos hη (by linarith)
  have w646715 : R.w253013 ≤ w231743.η := div_le_self hη.le hM
  have w712051 : R.w253013 ≤ 1 / 10 := by linarith
  have w762708 : w231743.x ≤ (R.q₀ : ℝ) := by
    have h1 : w231743.x ≤ w231743.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8)) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 w400209
    exact h1.trans R.w313123
  have w190203 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.w639599.pos
  have w922451 : Real.log w231743.x ≤ R.w388437 := Real.log_le_log hx0 w762708
  have hL2 : 2 ≤ R.w388437 := by
    have he : Real.exp 2 ≤ 8 := by
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have : Real.exp 2 ≤ R.q₀ := by linarith
    have h2 := Real.log_le_log (Real.exp_pos 2) this
    rw [Real.log_exp] at h2
    exact h2
  have hT : (1 : ℝ) ≤ w231743.sc.T ^ c := one_le_pow₀ (by linarith [w231743.sc.w487912])
  have hh : 1 ≤ w231743.h := hT.trans w231743.w370779.w712866
  have ha₀ : 0 < w231743.a₀ := mul_pos (by linarith) hx0
  have hn : w231743.x ≤ (w231743.sc.n : ℝ) := by rw [w231743.w370779.n_eq]; exact Nat.le_ceil _
  have hnm : ∀ ν τ u, w697876 w231743.η (fun j => (w231743.ψ ν τ j : ℝ)) (w231743.start ν) u ≠ 0 →
      (w231743.start ν : ℝ) * w231743.η ≤ u ∧ u < w231743.start ν * w231743.η + β₀ ∧ ∃ j, w231743.ψ ν τ j ≠ 0 :=
    fun ν τ u h => w092651.w681040 hη (fun j hj => w231743.ψ_zero ν τ j hj) h
  have w890274 : ∀ ν τ u, w697876 w231743.η (fun j => (w231743.ψ ν τ j : ℝ)) (w231743.start ν) u ≠ 0 →
      0 ≤ u ∧ u < Real.log w231743.x := by
    intro ν τ u h
    obtain ⟨h1, h2, -⟩ := hnm ν τ u h
    have := w231743.w944765 ν
    exact ⟨le_trans (by positivity) h1, by linarith⟩
  have hnd : ∀ ν ν' τ u, ν ≠ ν' → w231743.w683382 ν = w231743.w683382 ν' →
      w697876 w231743.η (fun j => (w231743.ψ ν τ j : ℝ)) (w231743.start ν) u ≠ 0 →
      w697876 w231743.η (fun j => (w231743.ψ ν' τ j : ℝ)) (w231743.start ν') u ≠ 0 → False := by
    intro ν ν' τ u w713276 hb h h'
    obtain ⟨h1, h2, h3⟩ := hnm ν τ u h
    obtain ⟨w860464, h2', w977972⟩ := hnm ν' τ u h'
    rcases w231743.w560302 ν ν' w713276 hb τ h3 w977972 with hc | hc <;> linarith
  have w661309 : ∀ b' τ u, 0 ≤ w231743.w664428 b' τ u := by
    intro b' τ u; unfold w177254.w664428 w738418
    exact Finset.sum_nonneg fun ν _ => w092651.w643934 _ _ _ _
  have w938704 : ∀ b' τ u, ∃ m : ℕ, w231743.w664428 b' τ u = m := by
    intro b' τ u; unfold w177254.w664428 w738418
    refine Finset.sum_induction _ (fun r : ℝ => ∃ m : ℕ, r = m) ?_ ⟨0, by simp⟩
      fun ν _ => w092651.w322110 _ _ _ _
    rintro _ _ ⟨m, rfl⟩ ⟨m', rfl⟩; exact ⟨m + m', by push_cast; ring⟩
  have w549536 : ∀ b' τ u, w231743.w664428 b' τ u ≤ w231743.sc.n := by
    intro b' τ u; unfold w177254.w664428 w738418
    by_cases h : ∃ ν, w231743.w683382 ν = b' ∧ w697876 w231743.η (fun j => (w231743.ψ ν τ j : ℝ)) (w231743.start ν) u ≠ 0
    · obtain ⟨ν, w671714, hν⟩ := h
      rw [Finset.sum_eq_single_of_mem ν (by simp [w671714]) ?_]
      · have := w231743.num_le ν
        exact (w092651.w417406 (M := w231743.num ν) (fun j => w231743.w267505 ν τ j) u).trans (by linarith)
      · intro ν' hν' w713276; by_contra hc
        exact hnd ν' ν τ u w713276 ((Finset.mem_filter.1 hν').2.trans w671714.symm) hc hν
    · push Not at h
      rw [Finset.sum_eq_zero fun ν hν => h ν (Finset.mem_filter.1 hν).2]; positivity
  have w814891 : ∀ b' (i : ℕ) τ u, w383082 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 b') i τ u ≠ 0 →
      R.w388437 ≤ u ∧ u < 2 * R.w388437 := by
    intro b' i τ u h
    have hp : v758983 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 b') τ u ≠ 0 := by
      unfold w383082 at h; split_ifs at h
      · exact h
      · exact absurd rfl h
    constructor
    · by_contra hc; push Not at hc
      exact hp (w693939 w018422 τ (Or.inl hc))
    · by_contra hc; push Not at hc
      exact hp (w693939 w018422 τ (Or.inr hc))
  have hpc : ∀ b' (i : ℕ) τ u, w383082 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 b') i τ u = 0 ∨
      w383082 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 b') i τ u = v758983 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 b') τ u := by
    intro b' i τ u; unfold w383082; split_ifs <;> simp
  have hS0 : ∀ k τ u, 0 ≤ R.S k τ u := by
    intro k τ u; cases k with
    | inl ν => exact w092651.w643934 _ _ _ _
    | inr bi =>
      show 0 ≤ w383082 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 bi.1) bi.2 τ u
      rcases hpc bi.1 bi.2 τ u with h | h <;> rw [h]
      exact w842339 (w549536 bi.1) τ u
  have w357101 : ∀ k τ u, ∃ m : ℕ, R.S k τ u = m := by
    intro k τ u; cases k with
    | inl ν => exact w092651.w322110 _ _ _ _
    | inr bi =>
      show ∃ m : ℕ, w383082 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 bi.1) bi.2 τ u = m
      rcases hpc bi.1 bi.2 τ u with h | h <;> rw [h]
      · exact ⟨0, by simp⟩
      · exact w458102 (w661309 bi.1) (w549536 bi.1) (w938704 bi.1) τ u
  have w886785 : ∀ k τ u, R.S k τ u ≤ w231743.sc.n := by
    intro k τ u; cases k with
    | inl ν =>
      have := w231743.num_le ν
      exact (w092651.w417406 (M := w231743.num ν) (fun j => w231743.w267505 ν τ j) u).trans (by linarith)
    | inr bi =>
      show w383082 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 bi.1) bi.2 τ u ≤ w231743.sc.n
      rcases hpc bi.1 bi.2 τ u with h | h <;> rw [h]
      · positivity
      · exact w287663 (w661309 bi.1) τ u
  have w808475 : ∀ k τ u, R.S k τ u ≠ 0 → 0 ≤ u ∧ u < 2 * R.w388437 := by
    intro k τ u h; cases k with
    | inl ν => have := w890274 ν τ u h; exact ⟨this.1, by linarith⟩
    | inr bi => have := w814891 bi.1 bi.2 τ u h; exact ⟨by linarith, this.2⟩
  have w219403 : ∀ k k' τ u, R.w600635 k = R.w600635 k' → k ≠ k' → R.S k τ u = 0 ∨ R.S k' τ u = 0 := by
    intro k k' τ u hb w713276
    by_contra hc; push Not at hc; obtain ⟨h, h'⟩ := hc
    cases k with
    | inl ν => cases k' with
      | inl ν' => exact hnd ν ν' τ u (fun e => w713276 (by rw [e])) hb h h'
      | inr bi' => have := w890274 ν τ u h; have := (w814891 bi'.1 bi'.2 τ u h').1; linarith
    | inr bi => cases k' with
      | inl ν' => have := w890274 ν' τ u h'; have := (w814891 bi.1 bi.2 τ u h).1; linarith
      | inr bi' =>
        obtain ⟨w747348, i⟩ := bi; obtain ⟨w583709, i'⟩ := bi'
        have hb' : w747348 = w583709 := hb
        subst hb'
        have hii : (i : ℕ) ≠ i' := fun e => w713276 (by rw [Fin.ext e])
        rcases w562420 (η' := R.w253013) (L := R.w388437) (n := w231743.sc.n) (F := w231743.w664428 w747348) hii τ u with e | e
        · exact h e
        · exact h' e
  refine
    { w643409 := ha₀
      nonneg := fun k τ u => hS0 k.1 τ u
      nat := fun k τ u => w357101 k.1 τ u
      sum_le := ?_
      w821279 := fun k k' τ u w713276 => w219403 k.1 k'.1 τ u (k.2.trans k'.2.symm) (fun e => w713276 (Subtype.ext e))
      w247121 := ?_
      supp := ?_
      w162415 := ?_ }
  · intro τ u
    by_cases h : ∃ k : {k : R.w558414 // R.w600635 k = b}, R.S k.1 τ u ≠ 0
    · obtain ⟨w450000, w532320⟩ := h
      rw [Finset.sum_eq_single w450000 (fun k _ w713276 => (w219403 k.1 w450000.1 τ u (k.2.trans w450000.2.symm)
        (fun e => w713276 (Subtype.ext e))).resolve_right w532320) (by simp)]
      exact w886785 w450000.1 τ u
    · push Not at h; rw [Finset.sum_eq_zero fun k _ => h k]; positivity
  · rintro ⟨k, hk⟩
    have w667311 : (1 : ℝ) / 10 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    cases k with
    | inl ν =>
      refine ⟨w231743.start ν * w231743.η, fun τ u h => ?_⟩
      obtain ⟨h1, h2, -⟩ := hnm ν τ u h
      have := R.w002751
      exact ⟨h1, by linarith⟩
    | inr bi =>
      obtain ⟨hW, w571209⟩ := w519570 w018422 w712051
      refine ⟨(((⌈R.w388437 / R.w253013⌉ : ℤ) : ℝ) + ((bi.2 : ℕ) : ℝ) * (w548596 R.w253013 : ℝ)) * R.w253013,
        fun τ u h => ?_⟩
      have hz : u < (((⌈R.w388437 / R.w253013⌉ : ℤ) : ℝ) + ((bi.2 : ℕ) : ℝ) * (w548596 R.w253013 : ℝ)) * R.w253013 ∨
          (((⌈R.w388437 / R.w253013⌉ : ℤ) : ℝ) + (((bi.2 : ℕ) : ℝ) + 1) * (w548596 R.w253013 : ℝ)) * R.w253013 ≤ u →
          w383082 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 bi.1) bi.2 τ u = 0 := fun w573381 =>
        w319466 w018422 w712051 _ τ (by exact_mod_cast w573381)
      have h' : ¬ _ := fun w573381 => h (hz w573381)
      push Not at h'
      have w759487 : (((⌈R.w388437 / R.w253013⌉ : ℤ) : ℝ) + (((bi.2 : ℕ) : ℝ) + 1) * (w548596 R.w253013 : ℝ)) * R.w253013 =
          (((⌈R.w388437 / R.w253013⌉ : ℤ) : ℝ) + ((bi.2 : ℕ) : ℝ) * (w548596 R.w253013 : ℝ)) * R.w253013 +
            R.w253013 * (w548596 R.w253013 : ℝ) := by ring
      exact ⟨h'.1, by linarith [h'.2]⟩
  · rintro ⟨k, hk⟩ τ u h
    obtain ⟨hu0, hu2⟩ := w808475 k τ u h
    have hβ : (R.L' p).g.β = R.β := R.w174129 p.1 p.2
    have h3 : Real.exp (3 * R.w388437) = (R.q₀ : ℝ) ^ 3 := by
      unfold w497097.w388437
      rw [show 3 * Real.log R.q₀ = ((3 : ℕ) : ℝ) * Real.log R.q₀ by norm_num, Real.exp_nat_mul,
        Real.exp_log w190203]
    constructor
    · rw [hβ, R.β_eq, ← h3, Real.exp_neg]
      show w231743.h * w231743.x / _ < w231743.h * w231743.x * _
      rw [← div_eq_mul_inv]
      exact div_lt_div_of_pos_left ha₀ (Real.exp_pos _) (Real.exp_lt_exp.2 (by linarith))
    · have htop := R.w048497 p.1 p.2
      have w399561 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      calc w231743.a₀ * Real.exp (-u) ≤ w231743.a₀ := mul_le_of_le_one_right ha₀.le w399561
        _ ≤ _ := by
          show w231743.h * w231743.x ≤ (R.pl p.1 p.2).g.β * Real.exp ((((R.pl p.1 p.2).w646443 - (R.pl p.1 p.2).m₁ : ℕ) : ℝ) *
            (R.pl p.1 p.2).N₁ * (R.pl p.1 p.2).g.η)
          rw [Nat.cast_sub (R.pl p.1 p.2).w940696, R.w174129 p.1 p.2]
          exact htop
  · intro τ
    set m := ⌈β₀ / w231743.η⌉₊ with hm
    have w212918 : β₀ ≤ m * w231743.η := by
      have := Nat.le_ceil (β₀ / w231743.η); rwa [div_le_iff₀ hη] at this
    set D : Finset ℝ := (Finset.univ.filter (fun ν => w231743.w683382 ν = b)).biUnion
      (fun ν => (Finset.range (m + 1)).image (fun j : ℕ => ((w231743.start ν : ℝ) + j) * w231743.η)) with hD
    set w744042 : Finset ℤ := ((Finset.range (R.v958648 + 2)).image
        (fun j : ℕ => ⌈R.w388437 / R.w253013⌉ + (j : ℤ) * (w548596 R.w253013 : ℤ))) ∪ {⌊2 * R.w388437 / R.w253013⌋} ∪
      D.biUnion (fun d => {⌊(d + R.w388437) / R.w253013⌋ - 1, ⌊(d + R.w388437) / R.w253013⌋, ⌊(d + R.w388437) / R.w253013⌋ + 1})
      with w962639
    have hFc : ∀ v v', v ≤ v' → (∀ d ∈ D, d < v ∨ v' < d) → w231743.w664428 b τ v = w231743.w664428 b τ v' := by
      intro v v' w920957 hd
      unfold w177254.w664428 w738418
      refine Finset.sum_congr rfl fun ν hν =>
        w092651.w557131 hη m w212918 (fun j hj => w231743.ψ_zero ν τ j hj) w920957 fun j hj => hd _ ?_
      exact Finset.mem_biUnion.2 ⟨ν, by simpa using hν, Finset.mem_image.2 ⟨j, hj, rfl⟩⟩
    have key : ∀ (k : {k : R.w558414 // R.w600635 k = b}) (v v' : ℝ), v ≤ v' →
        (∀ z ∈ D ∪ w744042.image (fun z : ℤ => (z : ℝ) * R.w253013), z < v ∨ v' < z) →
        R.S k.1 τ v = R.S k.1 τ v' := by
      rintro ⟨k, hk⟩ v v' w920957 hs
      have w599326 : ∀ d ∈ D, d < v ∨ v' < d := fun d hd => hs d (Finset.mem_union_left _ hd)
      have hsS : ∀ z ∈ w744042, (z : ℝ) * R.w253013 < v ∨ v' < z * R.w253013 := fun z hz =>
        hs _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
      cases k with
      | inl ν =>
        have hk' : w231743.w683382 ν = b := hk
        refine w092651.w557131 hη m w212918 (fun j hj => w231743.ψ_zero ν τ j hj) w920957 fun j hj => w599326 _ ?_
        exact Finset.mem_biUnion.2 ⟨ν, by simpa using hk', Finset.mem_image.2 ⟨j, hj, rfl⟩⟩
      | inr bi =>
        obtain ⟨w747348, i⟩ := bi
        have hb1 : w747348 = b := hk
        subst w747348
        obtain ⟨hW, -⟩ := w519570 w018422 w712051
        have w937041 : (0 : ℤ) < (w548596 R.w253013 : ℤ) := by exact_mod_cast hW
        have w256073 : (i : ℕ) < R.v958648 := i.2
        show w383082 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 b) i τ v = w383082 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 b) i τ v'
        rw [w092651.w432242, w092651.w432242]
        refine w092651.w695921 w018422 _ w920957 fun z hz hz' => ?_
        obtain ⟨w922698, hz2⟩ := w092651.w732657 w018422 hz hz'
        have hnot : z + 1 ∉ w744042 := by
          intro hm'
          rcases hsS _ hm' with h | h <;> push_cast at h <;> linarith
        have hcol : ∀ j : ℕ, j < R.v958648 + 2 → ⌈R.w388437 / R.w253013⌉ + (j : ℤ) * (w548596 R.w253013 : ℤ) ∈ w744042 :=
          fun j hj => Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩))
        have hDz : ∀ d ∈ D, d < (z : ℝ) * R.w253013 - R.w388437 ∨ ((z : ℝ) + 2) * R.w253013 - R.w388437 < d := by
          intro d hd
          by_contra hc; push Not at hc
          have he1 : z ≤ ⌊(d + R.w388437) / R.w253013⌋ := Int.le_floor.2 (by rw [le_div_iff₀ w018422]; linarith)
          have w441559 : ⌊(d + R.w388437) / R.w253013⌋ < z + 3 :=
            Int.floor_lt.2 (by push_cast; rw [div_lt_iff₀ w018422]; nlinarith)
          apply hnot
          refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨d, hd, ?_⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        have w203289 : w231743.w664428 b τ ((z : ℝ) * R.w253013 - R.w388437) = w231743.w664428 b τ (((z : ℝ) + 1) * R.w253013 - R.w388437) :=
          hFc _ _ (by nlinarith) fun d hd => (hDz d hd).imp id fun h => by nlinarith
        have w392273 : w231743.w664428 b τ (((z : ℝ) + 1) * R.w253013 - R.w388437) =
            w231743.w664428 b τ (((z : ℝ) + 2) * R.w253013 - R.w388437) :=
          hFc _ _ (by nlinarith) fun d hd => (hDz d hd).imp (fun h => by nlinarith) id
        refine w092651.w501081 w018422 w937041 ?_ ?_ ?_ ?_ w203289 w392273
        · intro e; apply hnot; rw [e]; exact hcol i (by omega)
        · intro e; apply hnot; rw [e]
          have := hcol (i + 1) (by omega); push_cast at this; exact this
        · intro e; apply hnot; rw [e]
          have := hcol 0 (by omega); simpa using this
        · intro e; apply hnot; rw [e]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    refine ⟨D ∪ w744042.image (fun z : ℤ => (z : ℝ) * R.w253013), ?_, ?_⟩
    · have w058356 : (D.card : ℝ) ≤ w231743.x * (m + 1) := by
        have h1 : D.card ≤ (Finset.univ.filter (fun ν => w231743.w683382 ν = b)).card * (m + 1) := by
          refine Finset.card_biUnion_le.trans ?_
          refine (Finset.sum_le_sum (g := fun _ => m + 1) fun ν _ => Finset.card_image_le.trans (by simp)).trans ?_
          simp
        have h2 := w231743.w335799 b
        calc (D.card : ℝ) ≤ (((Finset.univ.filter (fun ν => w231743.w683382 ν = b)).card * (m + 1) : ℕ) : ℝ) := by
              exact_mod_cast h1
          _ ≤ w231743.x * (m + 1) := by push_cast; gcongr
      have w270548 : w744042.card ≤ (R.v958648 + 2) + 1 + 3 * D.card := by
        refine (Finset.card_union_le _ _).trans ?_
        refine add_le_add ((Finset.card_union_le _ _).trans
          (add_le_add (Finset.card_image_le.trans (by simp)) (by simp))) ?_
        refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_sum fun d _ => Finset.card_le_three).trans ?_
        simp [mul_comm]
      have w890153 : (D ∪ w744042.image (fun z : ℤ => (z : ℝ) * R.w253013)).card ≤ D.card + w744042.card :=
        (Finset.card_union_le _ _).trans (add_le_add le_rfl Finset.card_image_le)
      have w076856 : 0 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by linarith
      have hP : (R.v958648 : ℝ) ≤ 3 + 3 * ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * w231743.x := by
        have h1 : (R.v958648 : ℝ) ≤ 3 * R.w388437 := w672787 w018422 w712051 hL2
        have h2 : R.w388437 ≤ Real.log 2 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log w231743.x := by
          unfold w497097.w388437
          have hq := R.w993878
          calc Real.log R.q₀ ≤ Real.log (2 * w231743.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8))) :=
                Real.log_le_log w190203 hq
            _ = Real.log 2 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log w231743.x := by
              rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx0]
        have h3 : Real.log w231743.x ≤ w231743.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
        have h4 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
        have h5 := mul_le_mul_of_nonneg_left h3 w076856
        linarith
      have hcard : ((D ∪ w744042.image (fun z : ℤ => (z : ℝ) * R.w253013)).card : ℝ) ≤ w231743.x ^ (a + 3) :=
        (Nat.cast_le.2 w890153).trans (w092651.v708517 hx1 hxC w076856 ha R.w225735 R.w002751 w231743.w835297 hη w058356 hP
          (by omega))
      exact Nat.cast_le.1 (hcard.trans (Nat.le_ceil _))
    · intro k u u' hs
      rcases le_total u u' with h | h
      · exact key k u u' h fun z hz => by
          have := hs z hz; rwa [min_eq_left h, max_eq_right h] at this
      · exact (key k u' u h fun z hz => by
          have := hs z hz; rwa [min_eq_right h, max_eq_left h] at this).symm

end w920300.w117123
