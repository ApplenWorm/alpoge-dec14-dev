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

def w731238.split (h : I ⊆ J) (h' : I' ⊆ J) (ω : w731238 J j) : w731238 I j × w731238 I' j := (ω.v163401 h, ω.v163401 h')

theorem w731238.w803393 (h : I ⊆ J) (h' : I' ⊆ J) (w513829 : J ⊆ I ∪ I') :
    Function.Injective (w731238.split h h' : w731238 J j → _) := by
  intro ω ω' e
  refine Subtype.ext (funext fun i => funext fun n => ?_)
  rcases mem_union.1 (w513829 n.2) with hn | hn
  · exact congrArg (fun η : w731238 I j × w731238 I' j => η.1.1 i ⟨n, hn⟩) e
  · exact congrArg (fun η : w731238 I j × w731238 I' j => η.2.1 i ⟨n, hn⟩) e

private theorem w731238.w403292 {Y : v973332 w656522} {ω ω' : w731238 I j} :
    ω.w501155 Y = ω'.w501155 Y ↔ ∀ i, Y (v973109 I (ω.1 i)) (v973109 I (ω'.1 i)) := by
  simp only [funext_iff, w731238.w501155, v500975, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact forall_congr' fun _ => ⟨fun h => (h _).2 (Y.refl _), fun h _ => ⟨Y.trans (Y.symm h), Y.trans h⟩⟩

theorem w731238.w492758 (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : v973332 w656522} (hY : Y.w662836 I) (hY' : Y'.w662836 I') (ω ω' : w731238 J j) :
    ω.w501155 (Y ⊓ Y') = ω'.w501155 (Y ⊓ Y') ↔
      (ω.v163401 h).w501155 Y = (ω'.v163401 h).w501155 Y ∧ (ω.v163401 h').w501155 Y' = (ω'.v163401 h').w501155 Y' := by
  rw [← w731238.w287119 h hY, ← w731238.w287119 h' hY']
  simp only [w731238.w403292]
  exact forall_and

private theorem w603136 (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : v973332 w656522} (hY : Y.w662836 I) (hY' : Y'.w662836 I') :
    #(univ.image (w731238.w501155 (Y ⊓ Y') : w731238 J j → w199009 J j)) ≤
      #(univ.image (w731238.w501155 Y : w731238 I j → w199009 I j)) *
        #(univ.image (w731238.w501155 Y' : w731238 I' j → w199009 I' j)) := by
  let pair (ω : w731238 J j) := ((ω.v163401 h).w501155 Y, (ω.v163401 h').w501155 Y')
  have hfac : Function.FactorsThrough (w731238.w501155 (Y ⊓ Y')) pair := fun ω ω' e =>
    (w731238.w492758 h h' hY hY' ω ω').2 (Prod.ext_iff.1 e)
  rw [← card_product]
  refine card_le_card_of_surjOn (Function.extend pair (w731238.w501155 (Y ⊓ Y')) fun _ _ => ∅) fun z hz => ?_
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hz
  exact ⟨pair ω, mem_coe.2 (mem_product.2 ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩),
    hfac.extend_apply _ ω⟩

private theorem w607121 (hj : #I ≤ j) (Y : v973332 w656522) :
    (0 : ℝ) < #(univ.image (w731238.w501155 Y : w731238 I j → w199009 I j)) :=
  have := w731238.v221347 hj
  Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _))

theorem w777141 (I I' : Finset w656522) (hd : Disjoint I I') : ∃ C : ℝ, ∀ (j : ℕ), #(I ∪ I') ≤ j →
    ∀ Y Y' : v973332 w656522, Y.w662836 I → Y'.w662836 I' →
      w856124 (Y ⊓ Y') (I ∪ I') j ≤ w856124 Y I j + w856124 Y' I' j ∧
      w856124 Y I j + w856124 Y' I' j ≤ w856124 (Y ⊓ Y') (I ∪ I') j + C * (j + 1) := by
  obtain ⟨C, hC⟩ := w850303 I
  obtain ⟨C', hC'⟩ := w850303 I'
  obtain ⟨C'', hC''⟩ := w850303 (I ∪ I')
  refine ⟨C + C' + C'', fun j hj Y Y' hY hY' => ⟨?_, ?_⟩⟩
  · have hI := (card_le_card (subset_union_left (s₂ := I'))).trans hj
    have hI' := (card_le_card (subset_union_right (s₁ := I))).trans hj
    rw [w856124, w856124, w856124, ← Real.log_mul (w607121 hI Y).ne' (w607121 hI' Y').ne', ← Nat.cast_mul]
    exact Real.log_le_log (w607121 hj _)
      (Nat.cast_le.2 (w603136 subset_union_left subset_union_right hY hY'))
  · have h₁ := (abs_le.1 (hC Y j ((card_le_card subset_union_left).trans hj))).2
    have h₂ := (abs_le.1 (hC' Y' j ((card_le_card subset_union_right).trans hj))).2
    have h₃ := (abs_le.1 (hC'' (Y ⊓ Y') j hj)).1
    rw [w054016 hd hY hY'] at h₃
    linarith

private theorem w332895 : w856124 (w253013 I) I j = w156585 I j := by
  have hinj : Function.Injective (w731238.w501155 (w253013 I) : w731238 I j → w199009 I j) := fun ω ω' e =>
    Subtype.ext <| funext fun i => funext fun n => by
      simpa [v973109] using w359708.w947243.1 (w731238.w403292.1 e i) n n.2
  rw [w856124, card_image_of_injective _ hinj, card_univ, w156585]

private theorem w204932 (hj : #I ≤ j) (Y : v973332 w656522) : w856124 Y I j ≤ w156585 I j :=
  Real.log_le_log (w607121 hj Y) (Nat.cast_le.2 card_image_le)

private theorem w681013 (hj : #I ≤ j) : (0 : ℝ) < Fintype.card (w731238 I j) :=
  Nat.cast_pos.2 (Fintype.card_pos_iff.2 (w731238.v221347 hj))

private theorem w590946 : Fintype.card (w731238 I j) ≤ Fintype.card (v176951 I) ^ 2 ^ j := by
  have := Fintype.card_le_of_injective (fun ω : w731238 I j => ω.1) Subtype.val_injective
  rwa [Fintype.card_fun, Fintype.card_fin] at this

private theorem w382308 (hd : Disjoint I I') : ∃ c : ℕ, ∀ j : ℕ, #(I ∪ I') + 1 ≤ j →
    (Fintype.card (w731238 I j) * Fintype.card (w731238 I' j) : ℝ) ≤ (2 ^ j) ^ c * Fintype.card (w731238 (I ∪ I') j) := by
  obtain ⟨C, hC⟩ := w777141 I I' hd
  refine ⟨⌈4 * |C|⌉₊, fun j hj => ?_⟩
  have w513829 : #(I ∪ I') ≤ j := by omega
  have hI := w681013 ((card_le_card subset_union_left).trans w513829)
  have hI' := w681013 ((card_le_card subset_union_right).trans w513829)
  have h := (hC j w513829 (w253013 I) (w253013 I') le_rfl le_rfl).2
  rw [w332895, w332895] at h
  have hconst : C * (j + 1) ≤ ⌈4 * |C|⌉₊ * (j * Real.log 2) := by
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.2 (by omega)
    have w463900 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc C * (j + 1) ≤ |C| * (j + j) := by gcongr; exact le_abs_self C
      _ = 4 * |C| * (j * (1 / 2)) := by ring
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  rw [← Real.log_le_log_iff (mul_pos hI hI') (mul_pos (by positivity) (w681013 w513829)),
    Real.log_mul hI.ne' hI'.ne', Real.log_mul (by positivity) (w681013 w513829).ne', Real.log_pow, Real.log_pow]
  exact h.trans ((add_le_add (w204932 w513829 _) hconst).trans_eq (add_comm _ _))

open Classical in
theorem w620536 (h : I ⊆ J) (h' : I' ⊆ J) (hd : Disjoint I I') (w513829 : J ⊆ I ∪ I') :
    ∃ C : ℕ, ∀ j : ℕ, #J + 1 ≤ j → ∃ (m lo hi : ℕ) (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))),
      0 < lo ∧ m ≤ (2 ^ j) ^ C ∧
      (1 - 1 / 2 ^ j : ℝ) * m * Fintype.card (w731238 J j) ≤
        lo * (Fintype.card (w731238 I j) * Fintype.card (w731238 I' j)) ∧
      (hi : ℝ) * (Fintype.card (w731238 I j) * Fintype.card (w731238 I' j)) ≤
        (1 + 1 / 2 ^ j : ℝ) * m * Fintype.card (w731238 J j) ∧
      ∀ (a : w731238 I j) (a' : w731238 I' j),
        #{c | ∃ ω : w731238 J j, ((g c).1 • ω.v163401 h, (g c).2 • ω.v163401 h') = (a, a')} ∈ Set.Icc lo hi := by
  obtain rfl : J = I ∪ I' := w513829.antisymm (union_subset h h')
  obtain ⟨c, hc⟩ := w382308 hd
  let D := Fintype.card (v176951 I) * Fintype.card (v176951 I')
  refine ⟨c + D + 5, fun j hj => ?_⟩
  have w960050 : #(I ∪ I') ≤ j := by omega
  have hk : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
  set N : ℝ := Fintype.card (w731238 I j) * Fintype.card (w731238 I' j) with hN
  have w595136 : 0 < N :=
    mul_pos (w681013 ((card_le_card h).trans w960050)) (w681013 ((card_le_card h').trans w960050))
  have w393929 : N ≤ (D : ℝ) ^ 2 ^ j := by
    rw [hN, Nat.cast_mul, mul_pow]
    exact_mod_cast Nat.mul_le_mul w590946 w590946
  let p : ℝ := Fintype.card (w731238 (I ∪ I') j) / N
  have hp0 : 0 < p := div_pos (w681013 w960050) w595136
  have w237598 : p * N = Fintype.card (w731238 (I ∪ I') j) := div_mul_cancel₀ _ w595136.ne'
  have w912463 : 1 ≤ ((2 ^ j : ℕ) : ℝ) ^ c * p := by
    rw [← mul_div_assoc, one_le_div w595136, Nat.cast_pow, Nat.cast_two]
    exact hc j hj
  have hε : (0 : ℝ) < 1 / 2 ^ j := by positivity
  have hε' : (1 / 2 ^ j : ℝ) < 1 := (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega))
  have hm := w825238.w646843 hk w595136 w393929 w912463
  set m := (2 ^ j) ^ (c + D + 5)
  have hm0 : (0 : ℝ) < m := by positivity
  rw [Nat.cast_pow 2 j, Nat.cast_two] at hm
  obtain ⟨g, hg⟩ := w825238.w924584 (Equiv.Perm (Fin (2 ^ j)))
    (S := univ.map ⟨w731238.split h h', w731238.w803393 h h' w513829⟩) (p := p) (by rw [card_map, card_univ, w237598])
    hε hε'.le hm
  refine ⟨m, ⌈(1 - 1 / 2 ^ j) * (m * p)⌉₊, ⌊(1 + 1 / 2 ^ j) * (m * p)⌋₊, g,
    Nat.ceil_pos.2 (mul_pos (sub_pos.2 hε') (mul_pos hm0 hp0)), le_rfl, ?_, ?_, fun a a' => ?_⟩
  · rw [← w237598, ← mul_assoc _ p, mul_assoc _ (m : ℝ) p]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) w595136.le
  · rw [← w237598, ← mul_assoc _ p, mul_assoc _ (m : ℝ) p]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) w595136.le
  · convert hg (a, a') using 4
    simp [w731238.split]

end w357961.v174784
