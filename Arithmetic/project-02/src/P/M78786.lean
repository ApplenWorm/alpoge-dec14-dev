import P.M24859
import P.M26172
import P.M57118
import P.M18817
import P.M56704

noncomputable section

namespace w439130.w618655

open Module w902588 IntermediateField w848704 w893729 w893729.v999155 w893729.v234420
open scoped Classical

namespace w982969

theorem w024018 {k : Type} [Field k] [CharZero k] (T : Finset k) : ∃ l ≤ T.card, ((l : ℕ) : k) ∉ T := by
  obtain ⟨c, h1, h2⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T)
    (t := (Finset.range (T.card + 1)).image Nat.cast) (by rw [Finset.card_image_of_injective _ Nat.cast_injective]; simp)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp h1
  exact ⟨l, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl), h2⟩

variable {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K]

theorem choose (cl : w325526) (w287158 : w984841.w387482) (pd : w794478 k K) (fd : w152631 k K) {u : K} {n : ℕ}
    (hj : ∀ c, u ≠ algebraMap k K c) (hn : w668302 k u ≤ n) : ∃ (l l' : ℕ) (X : Frame k K) (s : ℕ) (b : Fin s → k),
      l ≤ 2 * w236986 k K + 4 * n ∧ l' ≤ 2 * w236986 k K + 4 * n ∧ s ≤ 2 * w236986 k K + 4 * n + 2 ∧ w668302 k X.x ≤ n ∧
      X.x = l' + (u - l)⁻¹ ∧ v782116 X b ∧ w850173 2 X b ∧ ∀ i, b i ≠ 0 := by
  have := w030724.w734117 (k := k) K
  have w444202 (X : Frame k K) (h : w668302 k X.x ≤ n) : X.K.support.card ≤ 2 * w236986 k K + 4 * n := by
    have := fd.w444202 X
    rw [show {P | X.K P ≠ 0} = ↑X.K.support by ext; simp, Set.ncard_coe_finset] at this
    omega
  obtain ⟨D₀, h₀⟩ := cl.w348956 k K _ hj
  let Z : Frame k K := ⟨u, D₀, h₀⟩
  obtain ⟨l, w283160, hl⟩ := w024018 (Z.K.support.image fun y => y.val u)
  have h1 : u - l ≠ 0 := sub_ne_zero.mpr (by simpa using hj l)
  obtain ⟨D, hD⟩ := cl.w348956 k K (u - l)⁻¹ fun c hc => hj (l + c⁻¹) (by simp [← hc])
  let Y : Frame k K := ⟨_, D, hD⟩
  have w492105 : w668302 k (u - l)⁻¹ ≤ n := (pd.inv _).trans_le (le_trans (by simpa using w457893 pd u l) hn)
  obtain ⟨l', bl', hl'⟩ := w024018 (Y.K.support.image fun y => -y.val (u - l)⁻¹)
  let X : Frame k K := ⟨l' + (u - l)⁻¹, D, by rw [map_add, hD, D.map_natCast, zero_add]⟩
  have dX : w668302 k X.x ≤ n := (pd.add _ _).trans (by
    have := pd.const l'
    rw [map_natCast] at this
    omega)
  let B : Finset k := {1, 2} ∪ (X.K.support.filter fun y => y.v494659 0 X.x).image fun y => y.val X.x
  have hB (c) : c ∈ B ↔ c = 1 ∨ c = 2 ∨ ∃ y : w877358 k K, y.v494659 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = c := by
    simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
      Finsupp.mem_support_iff, or_assoc, and_assoc, and_left_comm]
  refine ⟨l, l', X, B.card, fun i => B.equivFin.symm i, w283160.trans (Finset.card_image_le.trans (w444202 Z hn)),
    bl'.trans (Finset.card_image_le.trans (w444202 Y w492105)), ?_, dX, rfl,
    ⟨Subtype.val_injective.comp B.equivFin.symm.injective,
    ?_, fun y h h' => ⟨B.equivFin ⟨_, (hB _).mpr (.inr (.inr ⟨y, h, h', rfl⟩))⟩, by simp⟩, fun y => ?_⟩,
    fun i => ?_, fun i h => ?_⟩
  · exact (Finset.card_union_le _ _).trans ((add_le_add Finset.card_le_two (Finset.card_image_le.trans
      ((Finset.card_filter_le _ _).trans (w444202 X dX)))).trans_eq (add_comm _ _))
  · exact (Finset.card_pair (by norm_num : (1 : k) ≠ 2)).ge.trans (Finset.card_le_card Finset.subset_union_left)
  · refine cl.w252861 k K y _ _ _ (y.w826404 (m := 0) (by omega) (by simpa using y.w133803 cl.w041664 l')) (.inr ?_)
    rw [y.w926864 cl.w633397 h1]
    by_contra h
    have h2 := (w287158 k K Z y).2.2 1 (-l) one_ne_zero
    rw [one_smul, map_neg, map_natCast, ← sub_eq_add_neg] at h2
    change y.v121985 (u - l) ≠ 0 → Z.K y = y.v121985 (u - l) - 1 at h2
    exact hl (Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr (by omega),
      (v753664.w358285 cl (.inr (by rw [map_natCast]; omega))).2⟩)
  · rcases (hB _).mp (B.equivFin.symm i).2 with h | h | h
    exacts [.inl ⟨1, one_le_two, by simpa using h⟩, .inl ⟨2, le_rfl, by simpa using h⟩, .inr h]
  · rcases (hB _).mp (B.equivFin.symm i).2 with h' | h' | ⟨y, w223984, y2, w501625⟩
    · exact one_ne_zero (h'.symm.trans h)
    · exact two_ne_zero (h'.symm.trans h)
    · have := (v753664.v121055 cl ⟨w223984, w501625.trans h⟩ (.const cl (l' : k))).2
      exact hl' (Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr y2, by simpa [X, neg_eq_iff_eq_neg] using this⟩)

theorem w683273 (w222759 : w727229) {X : Frame k K} {s : ℕ} {b : Fin s → k} (hb : v782116 X b) {z : Fin 2 → K} {w r N : ℕ}
    {f : Fin r → K} (hf : v359387 X w f) (w302158 : ∀ φ ∈ X.R w 0,
      (∀ J : ℕ × ℕ × ℕ, J ≤ (N, N, N) → (J.1 : k) ∉ Set.range b → w664351 X z J φ = 0) → φ = 0) :
    ∃ J : Fin r → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range b) ∧
      (Matrix.of fun i j => w664351 X z (J j) (f i)).det ≠ 0 := by
  have lin (J : ℕ × ℕ × ℕ) (w513829 : (J.1 : k) ∉ Set.range b) (a : Fin r → k) :
      w664351 X z J (∑ i, a i • f i) = ∑ i, a i * w664351 X z J (f i) := by
    obtain ⟨μ, hμ⟩ := w222759 k K X s b hb z J w w513829
    rw [← hμ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (v359387.v509008 hf i)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hμ _ (v359387.v509008 hf i), smul_eq_mul]
  let C : Set (Fin r → k) :=
    {c | ∃ J : ℕ × ℕ × ℕ, (J ≤ (N, N, N) ∧ (J.1 : k) ∉ Set.range b) ∧ c = fun i => w664351 X z J (f i)}
  have top : Submodule.span k C = ⊤ := by
    by_contra h
    obtain ⟨l, w702372, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
    have h1 := Fintype.linearIndependent_iff.mp hf.1 (fun i => l fun j => if i = j then 1 else 0)
      (w302158 _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (v359387.v509008 hf i))
        fun J hN w513829 => by
          have := hl (Submodule.subset_span ⟨J, ⟨hN, w513829⟩, rfl⟩)
          rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
          rw [lin J w513829]
          exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans this)
    exact w702372 (LinearMap.ext fun x => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [h1])
  have ex := Submodule.exists_fun_fin_finrank_span_eq k C
  rw [show finrank k (Submodule.span k C) = r by rw [top]; simp] at ex
  obtain ⟨g, g1, -, g2⟩ := ex
  choose J w513829 hg using g1
  refine ⟨J, w513829, ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp ?_)).ne_zero⟩
  convert g2 using 1
  exact funext fun j => (hg j).symm

end w982969

theorem w579879 : w627205 := by
  intro o w851052 _ _
  have cl := o.w537204.w482450
  have re := w678756 cl o.val.w308158
  have w222759 := w793744 cl o.val.w308158 re
  have w097175 := w575336 o.term.w581994 w222759 (w714954 cl o.val o.val.w801561 re)
  refine ⟨fun p => (2 * p.2.1 + p.2.2 + 1) * (2 * p.1 ^ 2 + 2 * p.1) +
    (2 * p.2.1 + p.2.2 + 1) * ((2 * p.1 ^ 2 + 4 * p.1 + 2) * p.1) +
    (p.1 * (p.1 + p.1 * (2 * p.1 * p.1)) + p.1 * (p.1 + p.1 * (2 * p.1 * p.1))) +
    (2 * p.1 ^ 2 + 4 * p.1 + 2 + 2 * p.1), by fun_prop, ?_⟩
  intro K _ _ _ z G g n n₀ n₁ N ⟨hz, w400965, w979360, G2⟩ hg h2 h₀ h₁ hN
  dsimp only at hN
  have pd := w851052.w668302 w687479 K
  have fd := w851052.form w687479 K
  obtain ⟨hn, w902116, j, hj⟩ := w851052.w284285 w687479 K z G n hz w400965 G2 w979360
  obtain ⟨l, l', X, s, b, w283160, bl', bs, dX, hx, hb, hex, w713276⟩ := w982969.choose cl o.w537204.w702554 pd fd hj (hn j)
  replace bs : s ≤ 2 * n ^ 2 + 4 * n + 2 := by omega
  have key (w : ℕ) : ∃ e : Fin (dim g w) → K, w ∈ v673867 n₀ n₁ → v359387 X w e ∧ ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ,
      (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : w687479) ∉ Set.range b) ∧
        ∀ i j, w664351 X z (J j) (e i) = if i = j then 1 else 0 := by
    by_cases hw : w ∈ v673867 n₀ n₁
    swap
    · exact ⟨0, fun h => absurd h hw⟩
    obtain ⟨w247127, w187560⟩ := w073174 h₀ h₁ hw
    obtain ⟨f, hf⟩ := (v059528 o.w946033 X hg h2).2 w w247127
    obtain ⟨J, h3, h4⟩ := w982969.w683273 (N := N) w222759 hb hf fun φ hφ =>
      w982969.w611696 pd cl o.val re hb hz hn dX hφ (fd.form X w φ hφ) (le_trans (by gcongr) hN)
    obtain ⟨⟨e, h5, w911673⟩, -⟩ := (w097175 w687479 K X s b hb z w _ f hf).2 J (fun j => (h3 j).2) h4
    exact ⟨e, fun _ => ⟨h5, J, h3, w911673⟩⟩
  choose e he using key
  have rk : v957260 X ≤ n := (pd.rank _ (w255467 X)).1.symm.trans_le dX
  have w379032 : s * (2 * n₀ + n₁ + 1) * v957260 X ≤ (2 * n₀ + n₁ + 1) * ((2 * n ^ 2 + 4 * n + 2) * n) := by
    rw [mul_comm s, mul_assoc]
    gcongr
  exact ⟨X, s, b, e, fun i => (hex i).imp_left fun ⟨m, h, h'⟩ => ⟨m, by omega, h'⟩, ⟨h2, h₀, h₁⟩, hg,
    ⟨j, l, l', by omega, by omega, hx⟩, hb, w713276, ⟨by unfold w514595; omega, le_rfl⟩, he⟩

end w439130.w618655
