module
public import P.M37994
public import P.M93186
import P.M15305
import P.M38313

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w080701
variable {p m : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W}
namespace w911996
variable (S : w911996 D) (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ)

def w595411 (g : w234091 p m) {d : ℕ} (j : Fin d → ℕ) : W.M.F :=
  w381257 Finset.univ fun l : Fin d => S.G γ (m + 1) (j l) (w357546 ι (w080701.v099498 g l))

open Classical in
def w975828 (N : w943200 p m) : W.M.F :=
  if h : ∃ q : w234091 p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ N = v930599 q.1 q.2.2 then
    S.w595411 γ ι h.choose.1 h.choose.2.2 else 0

variable {γ} {ι} [W.IsDense] (hγ : w727035 p γ) {g : w234091 p m} {d : ℕ} {j : Fin d → ℕ} {N N' : w943200 p m}
include hγ

private theorem w464432 (hj : ∀ l, j l ≤ m + 1) {d' : ℕ} (h : d ≤ d') :
    S.w595411 γ ι g j = S.w595411 γ ι g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  refine Eq.symm ((w546387.w169312 S (w536483 g d') hγ (fun l => ?_) (Fin.castLEEmb h) fun l hl => ?_).trans
    (w660159 fun l _ => by simp))
  · split_ifs
    exacts [hj _, Nat.zero_le _]
  · exact dite_eq_right fun lt => hl ⟨⟨l, lt⟩, rfl⟩

theorem w157524 (hj : ∀ l, j l ≤ m + 1) {a : w617383 p m} (ha : w820074 a) {i : ℕ} (hi : i ≤ m + 1)
    (h : v642264 a i ≤ v930599 g j) : i * w025060 p γ γ ≤ w530770 (S.G γ (m + 1) i (w357546 ι a)) (S.w595411 γ ι g j) := by
  obtain ⟨d₀, hd₀⟩ := w049001.1 (Submodule.fg_span_singleton (g.1.symm a))
  have low : g.1.symm a ∈ low p m (max d d₀) := w546387.w247039.2 fun l hl =>
    w546387.w247039.1 (hd₀ (Submodule.mem_span_singleton_self _)) l ((le_max_right d d₀).trans hl)
  rw [w359324 (le_max_left d d₀)] at h
  rw [S.w464432 hγ hj (le_max_left d d₀)]
  have hj' : ∀ l : Fin (max d d₀), (if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0) ≤ m + 1 := fun l => by
    split_ifs
    exacts [hj _, Nat.zero_le _]
  have w405995 := w308142 (ι := ι) ha
  rw [w546387.w095900 low] at w405995 ⊢
  exact w546387.w499822 S (w536483 g _) hγ hj' hi ((w105346 hj' hi).1 h).1 w405995
theorem w108929 (hj : ∀ l, j l ≤ m + 1) : w225675 (S.w595411 γ ι g j) ^ 2 = w025060 p γ γ * w339841 (v930599 g j) ⊥ := by
  rw [← w206583, w832138 hj, w595411, w546387.w854967 S (w536483 g d) hγ hγ hj hj]
  simp only [min_self]

private theorem w398800 {g' : w234091 p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (le : v930599 g j ≤ v930599 g' j') :
    w025060 p γ γ * w339841 (v930599 g j) ⊥ ≤ w530770 (S.w595411 γ ι g j) (S.w595411 γ ι g' j') := by
  rw [w044525, w832138 hj, mul_comm, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (w667358 _ _ _)
  rw [w044525]
  exact S.w157524 hγ hj' (w601781 g l) (hj l) ((le_iSup (fun l : Fin d => v642264 (w080701.v099498 g l) (j l)) l).trans le)

private theorem w732182 {g' : w234091 p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (e : v930599 g j = v930599 g' j') : S.w595411 γ ι g j = S.w595411 γ ι g' j' := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [v758105, S.w108929 hγ hj, S.w108929 hγ hj', ← e]
  linarith [S.w398800 (ι := ι) hγ hj hj' e.le]

theorem w561859 (hj : ∀ l, j l ≤ m + 1) : S.w975828 γ ι (v930599 g j) = S.w595411 γ ι g j := by
  have ex : ∃ q : w234091 p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ v930599 g j = v930599 q.1 q.2.2 :=
    ⟨(g, ⟨d, j⟩), hj, rfl⟩
  rw [w975828, dite_eq_left ex]
  exact S.w732182 hγ ex.choose_spec.1 hj ex.choose_spec.2.symm
theorem w953790 : S.w975828 γ ι (⊥ : w943200 p m) = 0 := by
  rw [show (⊥ : w943200 p m) = v930599 1 (Fin.elim0 : Fin 0 → ℕ) from (iSup_of_empty _).symm,
    S.w561859 hγ fun l => l.elim0, w595411, Finset.univ_eq_empty, w715694]
theorem w930692 {a : w617383 p m} (ha : w820074 a) {i : ℕ} (hi : i ≤ m + 1) :
    S.w975828 γ ι (v642264 a i) = S.G γ (m + 1) i (w357546 ι a) := by
  obtain ⟨g, rfl⟩ := ha
  have line : v642264 (w080701.v099498 g 0) i = v930599 g fun _ : Fin 1 => i :=
    (iSup_unique (f := fun l : Fin 1 => v642264 (w080701.v099498 g l) i)).symm
  rw [line, S.w561859 hγ fun _ => hi, w595411, Finset.univ_unique, w068635]
  rfl
theorem w342499 (h : N.FG) : w521195 (S.w975828 γ ι N) ∧ v050344 (w475897 ι N) (S.w975828 γ ι N) ∧
    w225675 (S.w975828 γ ι N) ^ 2 = w025060 p γ γ * w339841 N ⊥ := by
  obtain ⟨g, d, j, hj, rfl⟩ := w546387.w430724 h
  rw [S.w561859 hγ hj]
  refine ⟨(w546387.w099975 S (w536483 g d) hγ hj).1, (w140289 _).1.w381257 fun l _ => ?_, S.w108929 hγ hj⟩
  exact (S.w301108 hγ (hj l) (w308142 (w601781 g l))).mono fun ω ω' e =>
    congrFun ((w383882 hj).2 ω ω' e) l
theorem w952420 (h : N.FG) (g : w234091 p m) : w687699 _ ι g • S.w975828 γ ι N = S.w975828 γ ι (v481252 g N) := by
  obtain ⟨g', d, j, hj, rfl⟩ := w546387.w430724 h
  rw [w251338, S.w561859 hγ hj, S.w561859 hγ hj, w595411, w093033]
  refine w660159 fun l _ => ?_
  rw [(S.w907751 hγ (hj l)).eqv _ _ (w308142 (w601781 g' l)), w503182]
  rfl
theorem w359527 (h : N'.FG) (le : N ≤ N') : w025060 p γ γ * w339841 N ⊥ ≤ w530770 (S.w975828 γ ι N) (S.w975828 γ ι N') := by
  obtain ⟨g, d, j, hj, rfl⟩ := w546387.w430724 (w938530 h le)
  obtain ⟨g', d', j', hj', rfl⟩ := w546387.w430724 h
  rw [S.w561859 hγ hj, S.w561859 hγ hj']
  exact S.w398800 hγ hj hj' le
theorem w977949 {γ' : ℝ → ℝ≥0} (hγ' : w727035 p γ') (le : N ≤ low p m d) :
    w530770 (S.w975828 γ ι N) (S.w975828 γ' ι (low p m d)) = w025060 p γ γ' * w339841 N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := w859952 le
  rw [w546387.w707779 hg hg', S.w561859 hγ hj, S.w561859 hγ' fun _ => le_rfl, w832138 hj, w595411, w595411,
    w546387.w854967 S (w536483 g d) hγ hγ' hj fun _ => le_rfl]
  simp only [min_eq_left (hj _)]
theorem w643178 (h : N.FG) {u : W.M.F} (hu : w406324 u) : 0 ≤ w530770 (S.w975828 γ ι N) u := by
  obtain ⟨g, d, j, hj, rfl⟩ := w546387.w430724 h
  rw [S.w561859 hγ hj, w044525]
  refine le_trans (Finset.sum_nonneg fun l _ => ?_) (w667358 _ _ _)
  rw [w044525]
  exact w398690 (S.w907751 hγ (hj l)) (S.w515524 hγ hγ le_rfl le_rfl (hj l)) (w308142 (w601781 g l)) hu
theorem w163710 (h : N ≤ low p m d) :
    w530770 (w851296 W (w886509 (w490805 (p ^ (m + 1)) ι d))) (S.w975828 γ ι N) = w254600 p γ * w339841 N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := w859952 h
  rw [S.w561859 hγ hj, w832138 hj, w715882 (w546387.w957250 hg hg').1 (w546387.w957250 hg hg').2, w595411,
    w546387.w464325 S (w536483 g d) hγ hj]

end w911996
end w357961.w560388
