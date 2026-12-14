module
public import P.M24467

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w089469

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

variable {κ m k N w990750 : ℕ}

def v978183 (𝓔 : Finset (w536022 κ m → ℤ)) (N : ℕ) (w563352 : Finset (w536022 κ k → ℤ)) (w990750 : ℕ) (x : w799124 𝓔 N)
    (γ : w799124 w563352 w990750) : w536022 κ m → ℤ :=
  fun α => (((x.2 α).val : ℤ) + w269484 k (w877402 w563352 w990750 γ) α) / (N : ℤ)

private theorem w990853 [NeZero N] (r : ZMod N) (E : ℤ) :
    (((r + (E : ZMod N)).val : ℕ) : ℤ) = ((r.val : ℤ) + E) % (N : ℤ) := by
  have h : r + (E : ZMod N) = (((r.val : ℤ) + E : ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.val_intCast]

private theorem w043525 [NeZero N] (E : ℤ) :
    (((Finset.univ.filter fun r : ZMod N => ((r.val : ℤ) + E) / (N : ℤ) ≠ 0).card : ℕ) : ℤ) ≤ |E| := by
  classical
  set S := Finset.univ.filter fun r : ZMod N => ((r.val : ℤ) + E) / (N : ℤ) ≠ 0 with hS
  have hsub : S.image (fun r : ZMod N => (r.val : ℤ)) ⊆
      Finset.Ico ((N : ℤ) - E) (N : ℤ) ∪ Finset.Ico 0 (-E) := by
    intro z hz
    simp only [hS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    have w573381 : ((r.val : ℕ) : ℤ) < N := by exact_mod_cast r.val_lt
    have w961853 : (0 : ℤ) ≤ ((r.val : ℕ) : ℤ) := Int.natCast_nonneg _
    simp only [Finset.mem_union, Finset.mem_Ico]
    by_contra hc
    apply hr
    apply Int.ediv_eq_zero_of_lt <;> omega
  have hinj : Function.Injective (fun r : ZMod N => (r.val : ℤ)) := by
    intro a b h
    have h' : ((a.val : ℕ) : ℤ) = b.val := h
    exact ZMod.val_injective N (by exact_mod_cast h')
  have h1 : S.card ≤ E.toNat + (-E).toNat := by
    rw [← Finset.card_image_of_injective S hinj]
    calc _ ≤ (Finset.Ico ((N : ℤ) - E) (N : ℤ) ∪ Finset.Ico 0 (-E)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Ico ((N : ℤ) - E) (N : ℤ)).card + (Finset.Ico 0 (-E)).card := Finset.card_union_le _ _
      _ = E.toNat + (-E).toNat := by rw [Int.card_Ico, Int.card_Ico]; congr 2 <;> ring
  rw [Int.toNat_add_toNat_neg_eq_natAbs] at h1
  calc ((S.card : ℕ) : ℤ) ≤ ((E.natAbs : ℕ) : ℤ) := by exact_mod_cast h1
    _ = |E| := Int.natCast_natAbs E

private theorem w647566 [NeZero N] (𝓔 : Finset (w536022 κ m → ℤ)) (α : w536022 κ m) (g : ZMod N → ℕ) :
    (∑ x : w799124 𝓔 N, g (x.2 α)) * N = Fintype.card (w799124 𝓔 N) * ∑ r, g r := by
  classical
  have hsplit : ∀ h : ZMod N → ℕ, ∑ f : w536022 κ m → ZMod N, h (f α) =
      Fintype.card ({j // j ≠ α} → ZMod N) * ∑ r, h r := by
    intro h
    rw [← (Equiv.piSplitAt α (fun _ => ZMod N)).symm.sum_comp]
    simp only [Equiv.piSplitAt_symm_apply]
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_const, Finset.card_univ, Finset.mul_sum]
  have hcard : Fintype.card (w536022 κ m → ZMod N) = N * Fintype.card ({j // j ≠ α} → ZMod N) := by
    rw [Fintype.card_congr (Equiv.piSplitAt α (fun _ => ZMod N)), Fintype.card_prod, ZMod.card]
  rw [Fintype.sum_prod_type]
  simp only [hsplit, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod, hcard,
    Fintype.card_coe]
  ring

theorem w706996 [NeZero N] (𝓔 : Finset (w536022 κ m → ℤ)) (w563352 : Finset (w536022 κ k → ℤ)) (x : w799124 𝓔 N)
    (γ : w799124 w563352 w990750) :
    w877402 𝓔 N (w897904 𝓔 N w563352 w990750 x γ) =
      w877402 𝓔 N x + w269484 k (w877402 w563352 w990750 γ) - (N : ℤ) • v978183 𝓔 N w563352 w990750 x γ := by
  funext α
  have h := w990853 (x.2 α) (w269484 k (w877402 w563352 w990750 γ) α)
  simp only [w877402, w897904, v978183, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [h, Int.emod_def]
  ring

theorem w625388 [NeZero N] {𝓔 : Finset (w536022 κ m → ℤ)} {w563352 : Finset (w536022 κ k → ℤ)} {B : ℝ}
    (hB : ∀ γ α, |(w877402 w563352 w990750 γ α : ℝ)| ≤ B) (hBN : B < N) (x : w799124 𝓔 N) (γ : w799124 w563352 w990750) :
    v978183 𝓔 N w563352 w990750 x γ ∈ Fintype.piFinset fun _ => ({-1, 0, 1} : Finset ℤ) := by
  rw [Fintype.mem_piFinset]
  intro α
  have hN : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  have hE : |w269484 k (w877402 w563352 w990750 γ) α| < (N : ℤ) := by
    unfold w269484
    split_ifs with h
    · have h2 : |(w877402 w563352 w990750 γ (α.1, ⟨α.2, Nat.lt_succ_of_le h⟩) : ℝ)| < N :=
        lt_of_le_of_lt (hB γ _) hBN
      exact_mod_cast h2
    · simpa using hN
  have w573381 : (((x.2 α).val : ℕ) : ℤ) < N := by exact_mod_cast (x.2 α).val_lt
  have w961853 : (0 : ℤ) ≤ (((x.2 α).val : ℕ) : ℤ) := Int.natCast_nonneg _
  rw [abs_lt] at hE
  show (((x.2 α).val : ℤ) + w269484 k (w877402 w563352 w990750 γ) α) / (N : ℤ) ∈ ({-1, 0, 1} : Finset ℤ)
  generalize ((x.2 α).val : ℤ) = v at *
  generalize w269484 k (w877402 w563352 w990750 γ) α = E at *
  have w245098 := Int.mul_ediv_add_emod (v + E) N
  have hr0 := Int.emod_nonneg (v + E) hN.ne'
  have hr1 := Int.emod_lt_of_pos (v + E) hN
  generalize (v + E) / (N : ℤ) = q at *
  generalize (v + E) % (N : ℤ) = s at *
  have w094685 : q ≤ 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have w423175 : -1 ≤ q := by
    by_contra hc
    push Not at hc
    nlinarith
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem w590147 [NeZero N] [NeZero w990750] {𝓔 : Finset (w536022 κ m → ℤ)} {w563352 : Finset (w536022 κ k → ℤ)} {B : ℝ}
    (hB : ∀ γ α, |(w877402 w563352 w990750 γ α : ℝ)| ≤ B) (hB₀ : 0 ≤ B) (hBN : B ≤ N) :
    ((Finset.univ.filter fun p : w799124 𝓔 N × w799124 w563352 w990750 => v978183 𝓔 N w563352 w990750 p.1 p.2 ≠ 0).card : ℝ) ≤
      (κ * (m + 1) * B / N) * (Fintype.card (w799124 𝓔 N) * Fintype.card (w799124 w563352 w990750)) := by
  classical
  set R := Fintype.card (w799124 𝓔 N) with hR
  set w879198 := Fintype.card (w799124 w563352 w990750) with w937202
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hγ : ∀ (α : w536022 κ m) (γ : w799124 w563352 w990750),
      (((∑ x : w799124 𝓔 N, if v978183 𝓔 N w563352 w990750 x γ α ≠ 0 then 1 else 0 : ℕ)) : ℝ) ≤ B / N * R := by
    intro α γ
    have hs := w647566 (N := N) 𝓔 α
      (fun r : ZMod N => if ((r.val : ℤ) + w269484 k (w877402 w563352 w990750 γ) α) / (N : ℤ) ≠ 0 then 1 else 0)
    have hb := w043525 (N := N) (w269484 k (w877402 w563352 w990750 γ) α)
    set c := (Finset.univ.filter fun r : ZMod N =>
      ((r.val : ℤ) + w269484 k (w877402 w563352 w990750 γ) α) / (N : ℤ) ≠ 0).card with hc
    have hE : |(w269484 k (w877402 w563352 w990750 γ) α : ℝ)| ≤ B := by
      unfold w269484
      split_ifs with h
      · exact hB γ _
      · simpa using hB₀
    have hb' : (c : ℝ) ≤ B := by
      have : ((c : ℤ) : ℝ) ≤ ((|w269484 k (w877402 w563352 w990750 γ) α| : ℤ) : ℝ) := by exact_mod_cast hb
      push_cast at this
      linarith
    have w344415 : (∑ x : w799124 𝓔 N, if v978183 𝓔 N w563352 w990750 x γ α ≠ 0 then 1 else 0 : ℕ) * N = R * c := by
      rw [hc, Finset.card_filter]
      exact hs
    have hs' : (((∑ x : w799124 𝓔 N, if v978183 𝓔 N w563352 w990750 x γ α ≠ 0 then 1 else 0 : ℕ)) : ℝ) * N =
        R * c := by exact_mod_cast w344415
    rw [div_mul_eq_mul_div, le_div_iff₀ hN, hs']
    nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  have hα : ∀ α : w536022 κ m, ((Finset.univ.filter fun p : w799124 𝓔 N × w799124 w563352 w990750 =>
      v978183 𝓔 N w563352 w990750 p.1 p.2 α ≠ 0).card : ℝ) ≤ B / N * (R * w879198) := by
    intro α
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm, Nat.cast_sum]
    calc _ ≤ ∑ γ : w799124 w563352 w990750, B / N * R := Finset.sum_le_sum fun γ _ => hγ α γ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsub : (Finset.univ.filter fun p : w799124 𝓔 N × w799124 w563352 w990750 => v978183 𝓔 N w563352 w990750 p.1 p.2 ≠ 0) ⊆
      Finset.univ.biUnion fun α : w536022 κ m =>
        Finset.univ.filter fun p : w799124 𝓔 N × w799124 w563352 w990750 => v978183 𝓔 N w563352 w990750 p.1 p.2 α ≠ 0 := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hp ⊢
    by_contra hc
    push Not at hc
    exact hp (funext hc)
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc _ ≤ ((∑ α : w536022 κ m, (Finset.univ.filter fun p : w799124 𝓔 N × w799124 w563352 w990750 =>
        v978183 𝓔 N w563352 w990750 p.1 p.2 α ≠ 0).card : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ α : w536022 κ m, B / N * (R * w879198) := by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum fun α _ => hα α
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
      push_cast
      ring

end w920300.v193216.w089469
