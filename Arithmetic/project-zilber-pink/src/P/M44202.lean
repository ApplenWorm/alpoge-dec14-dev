module
public import P.M52545

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w357961.w903466

variable {K : Type} [Field K] (W : w058570 K) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, w131897 → Γ j}

theorem w880288 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type} [DecidableEq σ]
    (u : σ → X) {i j : σ} (hij : i ≠ j) (hu : ∀ k, k ≠ i → k ≠ j → u k = 0) :
    ∀ l : List σ, l.Nodup →
      (l.map u).foldr (· ⊞₂ ·) 0 = (if i ∈ l then u i else 0) ⊞₂ (if j ∈ l then u j else 0)
  | [], _ => by simp
  | a :: t, hl => by
    have ha : a ∉ t := (List.nodup_cons.1 hl).1
    have ih := w880288 u hij hu t (List.nodup_cons.1 hl).2
    simp only [List.map_cons, List.foldr_cons, List.mem_cons]
    rw [ih]
    by_cases hai : a = i
    · subst hai
      have w110581 : j ≠ a := Ne.symm hij
      simp [ha, w110581]
    · by_cases haj : a = j
      · subst haj
        have hia : i ≠ a := Ne.symm hai
        simp only [ha, hia, false_or, if_false, true_or, if_true, w360789]
        exact w661912 _ _
      · have hia : i ≠ a := Ne.symm hai
        have w110581 : j ≠ a := Ne.symm haj
        simp [hu a hai haj, hia, w110581]

theorem w685882 (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (w512847 : w380137 Z) (hL : ∀ j, Loc (Z j)) {κ : Type} (s : Finset κ) (τ : κ → ι → ℝ≥0) :
    w381257 s (fun i => w392675 W Z (τ i)) = w392675 W Z (∑ i ∈ s, τ i) := by
  have h0 : w392675 W Z 0 = 0 := by simpa using w568908 W (Z := Z) (0 : ℝ≥0) (0 : ι → ℝ≥0)
  have key : ∀ l : List κ, (l.map fun i => w392675 W Z (τ i)).foldr (· ⊞₂ ·) 0 = w392675 W Z (l.map τ).sum := by
    intro l
    induction l with
    | nil => simp [h0]
    | cons a t ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons, ih, w794198 W hK w512847 hL]
  unfold w381257
  rw [key]
  congr 1
  exact Finset.sum_map_toList s τ

theorem w853629 [DecidableEq ι] (w512847 : w380137 Z) (hL : ∀ j, Loc (Z j)) {i j : ι} (hij : i ≠ j) :
    w851296 W (v908891 (Z i) (Z j)) = w392675 W Z (Pi.single i 1 + Pi.single j 1) := by
  have hR : w392675 W Z (Pi.single i 1 + Pi.single j 1) = w851296 W (Z i) ⊞₂ w851296 W (Z j) := by
    unfold w392675 w381257
    rw [w880288 _ hij ?_ _ (Finset.nodup_toList _)]
    · simp [Pi.single_apply, hij, Ne.symm hij]
    · intro k hki hkj
      simp [Pi.single_apply, hki, hkj]
  rw [hR]
  obtain ⟨g, I, hd, w578199⟩ := w512847.w731748
  have key := (w878789 (W := W) (w188743 (w578199 i) (w578199 j) (hd hij))).1
  have w573381 : w205776 g (v908891 (Z i) (Z j)) = v908891 (w205776 g (Z i)) (w205776 g (Z j)) := rfl
  rw [← w573381, ← w700113 g ((hL i).v908891 (hL j)), ← w700113 g (hL i), ← w700113 g (hL j), ← w497732] at key
  exact MulAction.injective g key

theorem w582714 [DecidableEq ι] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (w512847 : w380137 Z) (hL : ∀ j, Loc (Z j)) {κ : Type} [Fintype κ]
    (e : κ → ι) (he : Function.Injective e) :
    w851296 W (fun ω k => Z (e k) ω) = w392675 W Z (∑ k, Pi.single (e k) 1) := by
  obtain ⟨g, I, hd, w578199⟩ := w512847.w731748
  have w396579 : ∀ j, Loc (w205776 g (Z j)) := fun j => (hL j).w205776 g
  have hY : w380137 fun j => w205776 g (Z j) := w063112.w902886 w578199 hd
  have w502759 : w380137 fun k => w205776 g (Z (e k)) :=
    w063112.w902886 (fun k => w578199 (e k)) fun a b hab => hd (he.ne hab)
  have w920414 : w851296 W (fun ω k => w205776 g (Z (e k)) ω) =
      w392675 W (fun j => w205776 g (Z j)) (∑ k, Pi.single (e k) 1) := by
    rw [← w685882 W hK hY w396579 Finset.univ,
      show w851296 W (fun ω k => w205776 g (Z (e k)) ω) = w392675 W (fun k => w205776 g (Z (e k))) 1 from
        (w231015 W w502759 fun k => w396579 (e k)).symm]
    simp only [w801805]
    unfold w392675
    simp
  have w707145 : w851296 W (fun ω k => w205776 g (Z (e k)) ω) = g • w851296 W (fun ω k => Z (e k) ω) :=
    (w700113 g (Loc.v361912 fun k => hL (e k))).symm
  have w257099 : ∀ t : ι → ℝ≥0, w392675 W (fun j => w205776 g (Z j)) t = g • w392675 W Z t := by
    intro t
    unfold w392675
    rw [w093033]
    congr 1
    funext j
    rw [smul_comm, w700113 g (hL j)]
  refine MulAction.injective g ?_
  show g • _ = g • _
  rw [← w707145, ← w257099]
  exact w920414

theorem w006552 (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) {Z' : ∀ j, w131897 → Γ j} (w518767 : w380137 fun j => v908891 (Z j) (Z' j)) (hL : ∀ j, Loc (Z j))
    (hL' : ∀ j, Loc (Z' j)) (t : ι → ℝ≥0) :
    dist (w392675 W Z t) (w392675 W Z' t) ^ 2 ≤ ∑ j, (t j : ℝ) ^ 2 * dist (w851296 W (Z j)) (w851296 W (Z' j)) ^ 2 := by
  obtain ⟨g, I, hd, w578199⟩ := w518767.w731748
  have h1 : ∀ j, DependsOn (w205776 g (Z j)) (I j : Set v642603) := fun j _ _ h => congrArg Prod.fst (w578199 j h)
  have h2 : ∀ j, DependsOn (w205776 g (Z' j)) (I j : Set v642603) := fun j _ _ h => congrArg Prod.snd (w578199 j h)
  have w396579 : ∀ j, Loc (w205776 g (Z j)) := fun j => (hL j).w205776 g
  have w108873 : ∀ j, Loc (w205776 g (Z' j)) := fun j => (hL' j).w205776 g
  have w413901 : w380137 fun j => w205776 g (Z j) := w063112.w902886 h1 hd
  have w272685 : w380137 fun j => w205776 g (Z' j) := w063112.w902886 h2 hd
  have w257099 : ∀ V : ∀ j, w131897 → Γ j, (∀ j, Loc (V j)) → w392675 W (fun j => w205776 g (V j)) t = g • w392675 W V t := by
    intro V hV
    unfold w392675
    rw [w093033]
    congr 1
    funext j
    rw [smul_comm, w700113 g (hV j)]
  have hF : ∀ j, dist (w851296 W (Z j)) (w851296 W (Z' j)) = dist (w851296 W (w205776 g (Z j))) (w851296 W (w205776 g (Z' j))) := by
    intro j
    rw [← w700113 g (hL j), ← w700113 g (hL' j), _root_.dist_smul]
  rw [← _root_.dist_smul g (w392675 W Z t) (w392675 W Z' t), ← w257099 Z hL, ← w257099 Z' hL']
  simp only [hF]
  have w168253 : ∀ j, (t j : ℝ) * w530770 (w851296 W (w205776 g (Z j))) (w851296 W (w205776 g (Z' j))) ≤
      w530770 (w851296 W (w205776 g (Z j))) (w392675 W (fun j => w205776 g (Z' j)) t) := by
    intro j
    have hsum : ∑ k, w530770 (w851296 W (w205776 g (Z j))) (t k • w851296 W (w205776 g (Z' k))) =
        (t j : ℝ) * w530770 (w851296 W (w205776 g (Z j))) (w851296 W (w205776 g (Z' j))) := by
      rw [Finset.sum_eq_single j]
      · rw [w659468]
      · intro k _ hkj
        rw [w659468, (w878789 (W := W) (w188743 (h1 j) (h2 k) (hd (Ne.symm hkj)))).2, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [← hsum]
    unfold w392675
    exact w667358 _ _ _
  have hab : ∑ j, (t j : ℝ) ^ 2 * w530770 (w851296 W (w205776 g (Z j))) (w851296 W (w205776 g (Z' j))) ≤
      w530770 (w392675 W (fun j => w205776 g (Z j)) t) (w392675 W (fun j => w205776 g (Z' j)) t) := by
    have hb : ∑ j, w530770 (w392675 W (fun j => w205776 g (Z' j)) t) (t j • w851296 W (w205776 g (Z j))) ≤
        w530770 (w392675 W (fun j => w205776 g (Z' j)) t) (w392675 W (fun j => w205776 g (Z j)) t) := by
      conv_rhs => rw [show w392675 W (fun j => w205776 g (Z j)) t =
        w381257 Finset.univ (fun j => t j • w851296 W (w205776 g (Z j))) from rfl]
      exact w667358 _ _ _
    calc ∑ j, (t j : ℝ) ^ 2 * w530770 (w851296 W (w205776 g (Z j))) (w851296 W (w205776 g (Z' j)))
        = ∑ j, (t j : ℝ) * ((t j : ℝ) * w530770 (w851296 W (w205776 g (Z j))) (w851296 W (w205776 g (Z' j)))) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j, (t j : ℝ) * w530770 (w851296 W (w205776 g (Z j))) (w392675 W (fun j => w205776 g (Z' j)) t) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (w168253 j) (t j).2
      _ = ∑ j, w530770 (w392675 W (fun j => w205776 g (Z' j)) t) (t j • w851296 W (w205776 g (Z j))) :=
          Finset.sum_congr rfl fun j _ => by rw [w659468, w044525]
      _ ≤ _ := hb
      _ = _ := w044525 _ _
  have hna : w225675 (w392675 W (fun j => w205776 g (Z j)) t) ^ 2 = ∑ j, (t j : ℝ) * t j * H (w205776 g (Z j)) := by
    rw [← w206583, w366109 W hK w413901 w396579]
  have hnb : w225675 (w392675 W (fun j => w205776 g (Z' j)) t) ^ 2 = ∑ j, (t j : ℝ) * t j * H (w205776 g (Z' j)) := by
    rw [← w206583, w366109 W hK w272685 w108873]
  have hr : ∀ j, (t j : ℝ) ^ 2 * dist (w851296 W (w205776 g (Z j))) (w851296 W (w205776 g (Z' j))) ^ 2 =
      (t j : ℝ) * t j * H (w205776 g (Z j)) + (t j : ℝ) * t j * H (w205776 g (Z' j)) -
        2 * ((t j : ℝ) ^ 2 * w530770 (w851296 W (w205776 g (Z j))) (w851296 W (w205776 g (Z' j)))) := by
    intro j
    rw [v758105, w761826 (w396579 j), w761826 (w108873 j)]
    ring
  rw [v758105, hna, hnb, Finset.sum_congr rfl fun j _ => hr j, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [hab]

end w883580
