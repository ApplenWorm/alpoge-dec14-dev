module
public import P.M11735

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D]


namespace w321505

theorem w190493 {T : v556251} {ι : Type} [Fintype ι] (X : ℕ → T.Sub ι) (Y : T.Sub ι)
    (hX : ∀ n, X n ∈ T.C ι) (h : Tendsto (fun n => T.rel (X n) Y + T.rel Y (X n)) atTop (𝓝 0)) :
    Y ∈ T.C ι := by
  have ho : T.o.pow ι ∈ T.C ι := v556251.w909028
  have hw : ∀ A A' P : T.Sub ι, T.rel (A ⊔ P) (A' ⊔ P) ≤ T.rel A A' := fun A A' P => by
    rw [w722360 A (le_sup_right : P ≤ A' ⊔ P)]
    exact w292405 A le_sup_left
  have w054873 : ∀ N : ℕ, Y ⊔ T.w857491 N (T.o.pow ι) ∈ T.L ι := by
    intro N
    refine T.closed (fun n => X n ⊔ T.w857491 N (T.o.pow ι)) _ (fun n => T.w830435 N _ (hX n)) ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
      (fun n => add_le_add (hw _ _ _) (hw _ _ _))
  have hcomp : ∀ n : ℕ, Y ⊔ T.w857491 n (T.o.pow ι) =
      (Y ⊔ T.w857491 (n + 1 : ℕ) (T.o.pow ι)) ⊔ T.w857491 n (T.o.pow ι) := by
    intro n
    rw [sup_assoc, sup_eq_right.2 (v556251.w884251 (by exact_mod_cast Nat.le_succ n) ho)]
  obtain ⟨Y', hY', w893354⟩ := T.limit (fun n => Y ⊔ T.w857491 n (T.o.pow ι)) w054873 hcomp
  have w876266 : ∀ n : ℕ, Y' ⊔ T.w857491 n (T.o.pow ι) = Y ⊔ T.w857491 n (T.o.pow ι) := w893354
  have hb1 : ∀ n, T.rel Y' (X n) ≤ T.rel Y (X n) := fun n => by
    rw [T.w317171 Y' hY' (X n) (hX n)]
    refine iSup_le fun φ => ?_
    rw [sup_right_comm, w876266 φ, sup_right_comm, sup_assoc, w100135]
    exact w292405 Y le_sup_left
  have hb2 : ∀ n, T.rel (X n) Y' ≤ T.rel (X n) Y := fun n => by
    rw [T.w317171 (X n) (hX n) Y' hY']
    refine iSup_le fun φ => ?_
    rw [sup_assoc, w876266 φ, w100135]
    exact w292405 (X n) le_sup_left
  have h1 : T.rel Y' Y ≤ 0 := ge_of_tendsto' h fun n =>
    calc T.rel Y' Y ≤ T.rel Y' (X n) + T.rel (X n) Y := T.w668624 _ _ _
      _ ≤ T.rel Y (X n) + T.rel (X n) Y := add_le_add (hb1 n) le_rfl
      _ = T.rel (X n) Y + T.rel Y (X n) := add_comm _ _
  have h2 : T.rel Y Y' ≤ 0 := ge_of_tendsto' h fun n =>
    calc T.rel Y Y' ≤ T.rel Y (X n) + T.rel (X n) Y' := T.w668624 _ _ _
      _ ≤ T.rel Y (X n) + T.rel (X n) Y := add_le_add le_rfl (hb2 n)
      _ = T.rel (X n) Y + T.rel Y (X n) := add_comm _ _
  have e : Y = Y' := le_antisymm (T.strict (le_antisymm h2 bot_le)) (T.strict (le_antisymm h1 bot_le))
  rw [e]
  exact hY'

end w321505

namespace w194402
variable {T : v556251} {ω : Module.Basis D ℤ O} {f : ℕ} {w382319 : w823327 T ω f} {B : w490216 T ω f}

theorem w701679 (hf : 0 < f) {ι : Type} [Fintype ι] (A : ℕ → w382319.Q.tov747052.Sub ι) (A' : w382319.Q.tov747052.Sub ι)
    (hA : ∀ n, A n ∈ w164282 w382319 B ι)
    (h : Tendsto (fun n => w382319.Q.rel (A n) A' + w382319.Q.rel A' (A n)) atTop (𝓝 0)) : A' ∈ w164282 w382319 B ι := by
  have hT : Tendsto (fun n => T.rel (w382319.J ι (A n)) (w382319.J ι A') + T.rel (w382319.J ι A') (w382319.J ι (A n)))
      atTop (𝓝 0) := by
    simp_rw [w382319.w549798, ← mul_add]
    simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.natCast_ne_top f))
  have hC : w382319.J ι A' ∈ T.C (ι × D) := w321505.w190493 _ _ (fun n => (hA n).1.1) hT
  have hIn : B.w231743 (w382319.J ι A') := by
    show Tendsto (fun φ : ℝ => T.rel (w382319.J ι A') (T.w857491 (-φ) (B.u ι))) atTop (𝓝 0)
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hT) (ε / 2) (ENNReal.half_pos hε.ne')).exists
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 (hA n).1.2) (ε / 2) (ENNReal.half_pos hε.ne')] with φ hφ
    calc T.rel (w382319.J ι A') (T.w857491 (-φ) (B.u ι))
        ≤ T.rel (w382319.J ι A') (w382319.J ι (A n)) + T.rel (w382319.J ι (A n)) (T.w857491 (-φ) (B.u ι)) := T.w668624 _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (le_add_self.trans hn) hφ
      _ = ε := ENNReal.add_halves ε
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hT) 1 zero_lt_one).exists
  refine ⟨⟨hC, hIn⟩, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(hA n).2, ?_⟩)
    (T.w668624 _ (w382319.J ι (A n)) _)⟩
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hn)

theorem w763810 (hf : 0 < f) {ι : Type} [Fintype ι] (S : ℕ → w382319.Q.tov747052.Sub ι) (hS : ∀ n, S n ∈ w164282 w382319 B ι)
    (h : ∀ n : ℕ, S n = S (n + 1) ⊔ w144581 w382319 (n : ℝ) ((w382319.w619113 B).pow ι)) :
    ∃ S' ∈ w176785 w382319 B ι, ∀ n : ℕ, S' ⊔ w144581 w382319 (n : ℝ) ((w382319.w619113 B).pow ι) = S n := by
  classical
  have ho : T.o.pow (ι × D) ∈ T.C (ι × D) := v556251.w909028
  have hu := B.w206807 (κ := ι)
  have hu' := B.w381319 (κ := ι)
  have w576915 : B.u' ι ≤ T.o.pow (ι × D) := (le_sup_right : B.u' ι ≤ B.u ι ⊔ B.u' ι).trans (B.sup ι).le
  have hXC : ∀ n, w382319.J ι (S n) ∈ T.C (ι × D) := fun n => (hS n).1.1
  have w108043 : ∀ n, B.w231743 (w382319.J ι (S n)) := fun n => (hS n).1.2
  have hX : ∀ n : ℕ, w382319.J ι (S n) = w382319.J ι (S (n + 1)) ⊔ T.w857491 n (B.u ι) := fun n => by
    rw [h n, w382319.w013170, w838581]
  have hanti : ∀ n, w382319.J ι (S n) ≤ w382319.J ι (S 0) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ k ih => exact (le_sup_left.trans (hX k).ge).trans ih
  have w780414 : ∀ N : ℕ, w382319.J ι (S N) ⊔ T.w857491 N (B.u' ι) ∈ T.L (ι × D) := by
    intro N
    have w299347 : w382319.J ι (S N) ⊔ T.w857491 N (B.u' ι) ∈ T.C (ι × D) := (T.C _).sup_mem (hXC N) (T.w647272 _ _ hu')
    refine (v556251.w440715 w299347).2 ?_
    rw [← B.sup ι]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) (w338162 _ _ _)
    · exact ne_top_of_le_ne_top (hS N).2 (w292405 _ le_sup_left)
    · refine ne_top_of_le_ne_top ?_ (w292405 _ le_sup_right)
      rw [(B.pure' ι).w530617 (Nat.cast_nonneg N)]
      exact ENNReal.ofReal_ne_top
  have hcomp : ∀ n : ℕ, w382319.J ι (S n) ⊔ T.w857491 n (B.u' ι) =
      (w382319.J ι (S (n + 1)) ⊔ T.w857491 (n + 1 : ℕ) (B.u' ι)) ⊔ T.w857491 n (T.o.pow (ι × D)) := by
    intro n
    rw [B.w103770, hX n]
    have hle : T.w857491 ((n + 1 : ℕ) : ℝ) (B.u' ι) ≤ T.w857491 n (B.u' ι) :=
      v556251.w884251 (by exact_mod_cast Nat.le_succ n) hu'
    apply le_antisymm
    · exact sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
        (le_sup_right.trans le_sup_right)
    · exact sup_le (sup_le (le_sup_left.trans le_sup_left) (hle.trans le_sup_right))
        (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
  obtain ⟨U, w899486, w819670⟩ := T.limit (fun N => w382319.J ι (S N) ⊔ T.w857491 N (B.u' ι)) w780414 hcomp
  have w326820 : ∀ n : ℕ, U ⊔ T.w857491 n (T.o.pow (ι × D)) = w382319.J ι (S n) ⊔ T.w857491 n (B.u' ι) := w819670
  have w416294 : U ≤ w382319.J ι (S 0) := by
    refine v556251.w733473 w899486 (hXC 0) fun φ => ?_
    calc U ≤ U ⊔ T.w857491 φ (T.o.pow (ι × D)) := le_sup_left
      _ = w382319.J ι (S φ) ⊔ T.w857491 φ (B.u' ι) := w326820 φ
      _ ≤ w382319.J ι (S 0) ⊔ T.w857491 φ (T.o.pow (ι × D)) :=
        sup_le_sup (hanti φ) ((v556251.w369498 _ hu' ho).2 w576915)
  have w949940 : B.w231743 U := w490216.w231743.mono B (w108043 0) w416294
  have w852122 : w937777 T ω U := fun a => by
    have w512742 : ∀ φ : ℕ, w937777 T ω (w382319.J ι (S φ) ⊔ T.w857491 φ (B.u' ι)) := fun φ =>
      w774424 T ω (w382319.w899903 _) (w509531 hu' (B.w202664 ι) _)
    refine v556251.w733473 (T.w944867 _ _ w899486) w899486 fun φ => ?_
    calc w711097 T ω a U ≤ w711097 T ω a (w382319.J ι (S φ) ⊔ T.w857491 φ (B.u' ι)) :=
          v747052.Sub.v146988 _ (le_sup_left.trans (w326820 φ).le)
      _ ≤ w382319.J ι (S φ) ⊔ T.w857491 φ (B.u' ι) := w512742 φ a
      _ = U ⊔ T.w857491 φ (T.o.pow (ι × D)) := (w326820 φ).symm
  have w371901 : ∀ n : ℕ, U ⊔ T.w857491 n (B.u ι) = w382319.J ι (S n) := by
    intro n
    have w658283 : B.w231743 (U ⊔ T.w857491 n (B.u ι)) :=
      w490216.w231743.v479243 B w949940 (w490216.w231743.w857491 B hu (w490216.w601464 B) _)
    have he : U ⊔ T.w857491 n (B.u ι) ⊔ T.w857491 n (B.u' ι) = w382319.J ι (S n) ⊔ T.w857491 n (B.u' ι) := by
      rw [sup_assoc, ← B.w103770, w326820]
    have h1 := w490216.w658667 B w658283 (w108043 n) (n : ℝ)
    have h2 := w490216.w658667 B (w108043 n) w658283 (n : ℝ)
    rw [he, T.w644840 (le_refl (w382319.J ι (S n) ⊔ T.w857491 n (B.u' ι)))] at h1 h2
    exact le_antisymm (T.strict h1.symm) (T.strict h2.symm)
  have w513829 : w382319.J ι (w382319.w958161 U) = U := w382319.w112363 w852122
  refine ⟨w382319.w958161 U, ?_, fun n => ?_⟩
  · refine ⟨?_, ?_⟩ <;> rw [w513829]
    exacts [w899486, w949940]
  · apply (w382319.J ι).injective
    rw [w382319.w013170, w838581, w513829, w371901 n]

end w194402

end w883580.Field
