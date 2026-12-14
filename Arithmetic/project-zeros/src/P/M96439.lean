module

public import P.M51426

@[expose] public section

noncomputable section

namespace w920300.w196431.w512590

open w357961 w357961.w080701

open Classical in
def w113406 (D : Finset v642603) (c k m : ℕ) : ℕ :=
  if (k, m) ∈ D then Nat.pair c m
  else if (Nat.unpair m).1 = c ∧ (k, (Nat.unpair m).2) ∈ D then (Nat.unpair m).2 else m

theorem w756248 {D : Finset v642603} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (k m : ℕ) :
    (k, Nat.pair c m) ∉ D := fun hm =>
  absurd (hc _ hm) (not_lt.2 (Nat.left_le_pair c m))

theorem w504068 {D : Finset v642603} {c k m : ℕ} (h : (k, m) ∈ D) : w113406 D c k m = Nat.pair c m := by
  simp [w113406, h]

theorem w603563 {D : Finset v642603} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) {k m : ℕ} (h : (k, m) ∈ D) :
    w113406 D c k (Nat.pair c m) = m := by
  simp [w113406, w756248 hc k m, h]

theorem w782552 {D : Finset v642603} {c k m : ℕ} (h1 : (k, m) ∉ D)
    (h2 : ¬((Nat.unpair m).1 = c ∧ (k, (Nat.unpair m).2) ∈ D)) : w113406 D c k m = m := by
  unfold w113406
  rw [ite_cond_eq_false _ _ (eq_false h1), ite_cond_eq_false _ _ (eq_false h2)]

theorem w234612 {D : Finset v642603} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (k : ℕ) :
    Function.Involutive (w113406 D c k) := by
  intro m
  by_cases hm : (k, m) ∈ D
  · rw [w504068 hm, w603563 hc hm]
  · by_cases h2 : (Nat.unpair m).1 = c ∧ (k, (Nat.unpair m).2) ∈ D
    · have hm' : m = Nat.pair c (Nat.unpair m).2 := by rw [← h2.1, Nat.pair_unpair]
      rw [hm', w603563 hc h2.2, w504068 h2.2]
    · rw [w782552 hm h2, w782552 hm h2]

def w066676 {D : Finset v642603} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (k : ℕ) : Equiv.Perm ℕ :=
  Function.Involutive.toPerm _ (w234612 hc k)

theorem w330482 {D : Finset v642603} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (n : v642603) :
    w066047 (w066676 hc) (w066047 (w066676 hc) n) = n := by
  simp only [w066047, w066676, Function.Involutive.coe_toPerm]
  rw [w234612 hc n.1 n.2]
  rfl

theorem w232150 {D : Finset v642603} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) {n : v642603} (hn : n ∈ D) :
    w066047 (w066676 hc) n = v642603.v602423 c n := by
  simp only [w066047, w066676, Function.Involutive.coe_toPerm, v642603.v602423]
  rw [w504068 (show (n.1, n.2) ∈ D from hn)]

theorem w835631 {D : Finset v642603} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) :
    D.image (w066047 (w066676 hc)) = D.image (v642603.v602423 c) :=
  Finset.image_congr fun _ hn => w232150 hc hn

theorem w502131 {D : Finset v642603} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) {n : v642603} (hn : n ∉ D)
    (hn' : n ∉ D.image (v642603.v602423 c)) : w066047 (w066676 hc) n = n := by
  simp only [w066047, w066676, Function.Involutive.coe_toPerm]
  rw [w782552 (show (n.1, n.2) ∉ D from hn)]
  · rfl
  rintro ⟨h1, h2⟩
  apply hn'
  refine Finset.mem_image.2 ⟨(n.1, (Nat.unpair n.2).2), h2, ?_⟩
  simp only [v642603.v602423]
  rw [← h1, Nat.pair_unpair]
  rfl

theorem w732500 {D : Finset v642603} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (n : v642603) :
    w855532.size (w066047 (w066676 hc) n) = w855532.size n := rfl

theorem w121858 (D : Finset v642603) {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) :
    ∃ σ : w354531 v642603, w617952 σ D (D.image (v642603.v602423 c)) := by
  let e : Equiv.Perm v642603 := Function.Involutive.toPerm _ (w330482 hc)
  obtain ⟨g, w044020, hg, -⟩ := w820164 e (fun n => w732500 hc n)
    (D ∪ D.image (v642603.v602423 c)) (fun n hn => by
      simp only [Finset.mem_union, not_or] at hn
      exact w502131 hc hn.1 hn.2)
  have w566702 : g = w266480 (w066676 hc) := by
    ext ω n
    have key := hg ω (e n)
    have hee : e (e n) = n := w330482 hc n
    rw [hee] at key
    rw [key]
    simp only [w266480, Equiv.coe_fn_mk, w066676]
    rfl
  refine ⟨⟨g, ⟨_, w044020⟩⟩, w066676 hc, w566702, w330482 hc, w835631 hc, ?_⟩
  intro n hn hn'
  exact w502131 hc hn hn'

end w920300.w196431.w512590
