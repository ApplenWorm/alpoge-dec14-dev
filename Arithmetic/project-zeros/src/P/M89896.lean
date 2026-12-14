module

public import P.M70545
import P.M73749
import P.M12953
import P.M24550

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {I I' J : Finset w656522} {j : ℕ}

def w731238.split (h : I ⊆ J) (h' : I' ⊆ J) (ω : w731238 J j) : w731238 I j × w731238 I' j :=
  (ω.v163401 h, ω.v163401 h')

theorem w731238.w803393 (h : I ⊆ J) (h' : I' ⊆ J) (w513829 : J ⊆ I ∪ I') :
    Function.Injective (w731238.split h h' : w731238 J j → _) := by
  intro ω ω' e
  simp only [w731238.split, Prod.mk.injEq] at e
  refine Subtype.ext (funext fun i => funext fun n => ?_)
  rcases mem_union.1 (w513829 n.2) with hn | hn
  exacts [congrArg (·.1 i ⟨n, hn⟩) e.1, congrArg (·.1 i ⟨n, hn⟩) e.2]

private theorem w731238.w403292 {Y : v973332 w656522} {ω ω' : w731238 I j} :
    ω.w501155 Y = ω'.w501155 Y ↔ ∀ i, Y (v973109 I (ω.1 i)) (v973109 I (ω'.1 i)) := by
  simp only [funext_iff, w731238.w501155, v500975, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact forall_congr' fun i => ⟨fun e => (e _).2 (Y.refl' _),
    fun e _ => ⟨Y.trans' (Y.symm' e), Y.trans' e⟩⟩

theorem w731238.w492758 (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : v973332 w656522} (hY : Y.w662836 I) (hY' : Y'.w662836 I')
    (ω ω' : w731238 J j) :
    ω.w501155 (Y ⊓ Y') = ω'.w501155 (Y ⊓ Y') ↔
      (ω.v163401 h).w501155 Y = (ω'.v163401 h).w501155 Y ∧ (ω.v163401 h').w501155 Y' = (ω'.v163401 h').w501155 Y' := by
  rw [← w731238.w287119 h hY, ← w731238.w287119 h' hY']
  simp only [w731238.w403292, ← forall_and]
  exact forall_congr' fun _ => Setoid.inf_iff_and

private theorem w603136 (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : v973332 w656522} (hY : Y.w662836 I)
    (hY' : Y'.w662836 I') :
    #(univ.image (w731238.w501155 (Y ⊓ Y') : w731238 J j → w199009 J j)) ≤
      #(univ.image (w731238.w501155 Y : w731238 I j → w199009 I j)) *
        #(univ.image (w731238.w501155 Y' : w731238 I' j → w199009 I' j)) := by
  let P := fun ω : w731238 J j => ((ω.v163401 h).w501155 Y, (ω.v163401 h').w501155 Y')
  have hP : Function.FactorsThrough (w731238.w501155 (Y ⊓ Y')) P :=
    fun ⦃_ _⦄ e => (w731238.w492758 h h' hY hY' _ _).2 (Prod.ext_iff.1 e)
  rw [← card_product]
  refine card_le_card_of_surjOn (Function.extend P (w731238.w501155 (Y ⊓ Y')) fun _ _ => ∅) ?_
  intro x hx
  obtain ⟨ω, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
  exact ⟨P ω, by simp [P], hP.extend_apply _ ω⟩

private theorem w607121 (hj : #I ≤ j) (Y : v973332 w656522) :
    (0 : ℝ) < #(univ.image (w731238.w501155 Y : w731238 I j → w199009 I j)) := by
  obtain ⟨ω⟩ := w731238.v221347 hj
  exact_mod_cast card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ ω)⟩

theorem w777141 (I I' : Finset w656522) (hd : Disjoint I I') :
    ∃ C : ℝ, ∀ (j : ℕ), #(I ∪ I') ≤ j →
    ∀ Y Y' : v973332 w656522, Y.w662836 I → Y'.w662836 I' →
      w856124 (Y ⊓ Y') (I ∪ I') j ≤ w856124 Y I j + w856124 Y' I' j ∧
      w856124 Y I j + w856124 Y' I' j ≤ w856124 (Y ⊓ Y') (I ∪ I') j + C * (j + 1) := by
  obtain ⟨C₁, h₁⟩ := w850303 I
  obtain ⟨C₂, h₂⟩ := w850303 I'
  obtain ⟨C₃, h₃⟩ := w850303 (I ∪ I')
  refine ⟨C₁ + C₂ + C₃, fun j w513829 Y Y' hY hY' => ?_⟩
  have hI := (card_le_card subset_union_left).trans w513829
  have hI' := (card_le_card subset_union_right).trans w513829
  refine ⟨?_, ?_⟩
  · have := w603136 (j := j) subset_union_left subset_union_right hY hY'
    unfold w856124
    rw [← Real.log_mul (w607121 hI Y).ne' (w607121 hI' Y').ne']
    exact Real.log_le_log (w607121 w513829 _) (by exact_mod_cast this)
  · obtain ⟨-, b₁⟩ := abs_le.1 (h₁ Y j hI)
    obtain ⟨-, b₂⟩ := abs_le.1 (h₂ Y' j hI')
    obtain ⟨a₃, -⟩ := abs_le.1 (h₃ (Y ⊓ Y') j w513829)
    rw [w054016 hd hY hY', mul_add] at a₃
    linarith

private theorem w332895 : w856124 (w253013 I) I j = w156585 I j := by
  have inj : Function.Injective (w731238.w501155 (w253013 I) : w731238 I j → w199009 I j) := by
    refine fun ω ω' e => Subtype.ext (funext fun i => funext fun n => ?_)
    have e' : (fun n : I => v973109 I (ω.1 i) n) = fun n : I => v973109 I (ω'.1 i) n :=
      w731238.w403292.1 e i
    simpa [v973109] using congrFun e' n
  rw [w856124, w156585, card_image_of_injective _ inj, card_univ]

private theorem w204932 (hj : #I ≤ j) (Y : v973332 w656522) : w856124 Y I j ≤ w156585 I j :=
  Real.log_le_log (w607121 hj Y) (by exact_mod_cast card_image_le.trans_eq card_univ)

private theorem w681013 (hj : #I ≤ j) : (0 : ℝ) < Fintype.card (w731238 I j) := by
  have := w731238.v221347 hj
  exact_mod_cast Fintype.card_pos

private theorem w590946 : Fintype.card (w731238 I j) ≤ Fintype.card (v176951 I) ^ 2 ^ j := by
  have := Fintype.card_le_of_injective (fun ω : w731238 I j => ω.1) Subtype.val_injective
  rwa [Fintype.card_fun, Fintype.card_fin] at this

private theorem w382308 (hd : Disjoint I I') :
    ∃ c : ℕ, ∀ j : ℕ, #(I ∪ I') + 1 ≤ j →
    (Fintype.card (w731238 I j) * Fintype.card (w731238 I' j) : ℝ) ≤
      (2 ^ j) ^ c * Fintype.card (w731238 (I ∪ I') j) := by
  obtain ⟨C, hC⟩ := w777141 I I' hd
  refine ⟨⌈4 * |C|⌉₊, fun j hj => ?_⟩
  have w513829 : #(I ∪ I') ≤ j := by omega
  have hI := (card_le_card subset_union_left).trans w513829
  have hI' := (card_le_card subset_union_right).trans w513829
  have key := (hC j w513829 (w253013 I) (w253013 I') le_rfl le_rfl).2
  rw [w332895, w332895] at key
  have hle := w204932 w513829 (w253013 I ⊓ w253013 I')
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have w303194 : C * (j + 1) ≤ ⌈4 * |C|⌉₊ * j * Real.log 2 := by
    have hX : (j + 1 : ℝ) ≤ 4 * (j * Real.log 2) := by nlinarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : (0 : ℝ) ≤ j + 1),
      mul_le_mul_of_nonneg_left hX (abs_nonneg C),
      mul_le_mul_of_nonneg_right (Nat.le_ceil (4 * |C|)) (by positivity : (0 : ℝ) ≤ j * Real.log 2)]
  have hW := w681013 w513829
  rw [← Real.log_le_log_iff (mul_pos (w681013 hI) (w681013 hI')) (by positivity),
    Real.log_mul (w681013 hI).ne' (w681013 hI').ne',
    Real.log_mul (by positivity) hW.ne', Real.log_pow, Real.log_pow]
  unfold w156585 at key hle
  linarith

open Classical in
theorem w620536 (h : I ⊆ J) (h' : I' ⊆ J) (hd : Disjoint I I') (w513829 : J ⊆ I ∪ I') :
    ∃ C : ℕ, ∀ j : ℕ, #J + 1 ≤ j →
      ∃ (m lo hi : ℕ) (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))),
      0 < lo ∧ m ≤ (2 ^ j) ^ C ∧
      (1 - 1 / 2 ^ j : ℝ) * m * Fintype.card (w731238 J j) ≤
        lo * (Fintype.card (w731238 I j) * Fintype.card (w731238 I' j)) ∧
      (hi : ℝ) * (Fintype.card (w731238 I j) * Fintype.card (w731238 I' j)) ≤
        (1 + 1 / 2 ^ j : ℝ) * m * Fintype.card (w731238 J j) ∧
      ∀ (a : w731238 I j) (a' : w731238 I' j),
        #{c | ∃ ω : w731238 J j, ((g c).1 • ω.v163401 h, (g c).2 • ω.v163401 h') = (a, a')} ∈
          Set.Icc lo hi := by
  obtain rfl : J = I ∪ I' := Subset.antisymm w513829 (union_subset h h')
  obtain ⟨c, hc⟩ := w382308 hd
  set D := Fintype.card (v176951 I) * Fintype.card (v176951 I')
  refine ⟨c + D + 5, fun j hj => ?_⟩
  have w960050 : #(I ∪ I') ≤ j := by omega
  have hI := (card_le_card subset_union_left).trans w960050
  have hI' := (card_le_card subset_union_right).trans w960050
  have hW := w681013 w960050
  set N : ℝ := Fintype.card (w731238 I j) * Fintype.card (w731238 I' j)
  have hN : 0 < N := mul_pos (w681013 hI) (w681013 hI')
  set p : ℝ := Fintype.card (w731238 (I ∪ I') j) / N
  have w237598 : p * N = Fintype.card (w731238 (I ∪ I') j) := div_mul_cancel₀ _ hN.ne'
  have hp0 : 0 < p := div_pos hW hN
  have hk : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
  have hε : (1 : ℝ) / 2 ^ j < 1 :=
    (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega))
  have w393929 : N ≤ (D : ℝ) ^ 2 ^ j := by
    simp only [N]
    exact_mod_cast (Nat.mul_le_mul (w590946 (I := I) (j := j))
      (w590946 (I := I') (j := j))).trans_eq (mul_pow _ _ _).symm
  have hp : 1 ≤ ((2 ^ j : ℕ) : ℝ) ^ c * p := by
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]; push_cast; exact hc j (by omega)
  have hm := w825238.w646843 hk hN w393929 hp
  push_cast at hm
  obtain ⟨g, hg⟩ := w825238.w924584 (Equiv.Perm (Fin (2 ^ j)))
    (S := univ.map ⟨w731238.split h h', w731238.w803393 h h' w513829⟩) (p := p) (ε := 1 / 2 ^ j)
    (by rw [card_map, card_univ]; exact w237598) (by positivity) hε.le
    (m := (2 ^ j) ^ (c + D + 5)) (by push_cast; exact hm)
  set q : ℝ := ((2 ^ j) ^ (c + D + 5) : ℕ) * p with hq
  have w190203 : 0 < q := mul_pos (by positivity) hp0
  refine ⟨_, ⌈(1 - 1 / 2 ^ j) * q⌉₊, ⌊(1 + 1 / 2 ^ j) * q⌋₊, g,
    Nat.ceil_pos.2 (mul_pos (by linarith) w190203), le_rfl, ?_, ?_, fun a a' => ?_⟩
  · calc _ = (1 - 1 / 2 ^ j) * q * N := by rw [hq, ← w237598]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hN.le
  · calc _ ≤ (1 + 1 / 2 ^ j) * q * N :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (by positivity) w190203.le)) hN.le
      _ = _ := by rw [hq, ← w237598]; ring
  · simpa [w731238.split] using hg (a, a')

end w357961.v174784
