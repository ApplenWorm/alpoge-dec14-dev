import Mathlib
import P.M49818
import P.M72770

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.X.w802212

open MvPolynomial w733392.G w733392.E

lemma w180348 (δ : ℕ) (hδ : 1024 ≤ δ) : δ ^ 77 ≤ 2 ^ δ := by
  have hL : 10 ≤ Nat.log 2 δ := Nat.le_log_of_pow_le (by norm_num) (by simpa using hδ)
  have hlt : δ < 2 ^ (Nat.log 2 δ).succ := Nat.lt_pow_succ_log_self (by norm_num) δ
  have hle : 2 ^ Nat.log 2 δ ≤ δ := Nat.pow_log_le_self 2 (by omega)
  have key : ∀ L : ℕ, 10 ≤ L → 77 * (L + 1) ≤ 2 ^ L := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  calc δ ^ 77 ≤ (2 ^ (Nat.log 2 δ).succ) ^ 77 := Nat.pow_le_pow_left hlt.le 77
    _ = 2 ^ (77 * (Nat.log 2 δ + 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (2 ^ Nat.log 2 δ) := Nat.pow_le_pow_right (by norm_num) (key _ hL)
    _ ≤ 2 ^ δ := Nat.pow_le_pow_right (by norm_num) hle

lemma w486622 (δ : ℕ) (hδ : 1024 ≤ δ) : 2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2)) ≤ 2 ^ δ := by
  have h1 : δ ^ 14 + 2 ≤ 2 * δ ^ 14 := by
    have : 2 ≤ δ ^ 14 := le_trans (by omega) (Nat.le_self_pow (by norm_num) δ); omega
  have h2 : δ ^ 62 + 2 ≤ 2 * δ ^ 62 := by
    have : 2 ≤ δ ^ 62 := le_trans (by omega) (Nat.le_self_pow (by norm_num) δ); omega
  calc 2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2)) ≤ 2 * ((2 * δ ^ 14) * (2 * δ ^ 62)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = 8 * δ ^ 76 := by ring
    _ ≤ δ * δ ^ 76 := Nat.mul_le_mul_right _ (by omega)
    _ = δ ^ 77 := by ring
    _ ≤ 2 ^ δ := w180348 δ hδ

lemma w264225 (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ ≤ 2 ^ (δ ^ 2) := by
  calc 2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ = (2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2))) ^ δ := by
        rw [mul_pow, mul_pow, mul_assoc]
    _ ≤ (2 ^ δ) ^ δ := Nat.pow_le_pow_left (w486622 δ hδ) δ
    _ = 2 ^ (δ ^ 2) := by rw [← pow_mul, sq]

lemma w575451 (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 14 + 2) * (δ ^ 62 + 2) ≤ 2 ^ (δ ^ 2) := by
  refine le_trans ?_ (w264225 δ hδ)
  rw [mul_assoc, mul_assoc]
  apply Nat.mul_le_mul_left
  rw [← mul_pow]
  exact Nat.le_self_pow (by omega) _

def v930451 {F : Type} [Field F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → w028937) : Prop :=
  z ≤ 10 ∧ (∀ i, (lam i).IsHomogeneous 1 ∧ (mu i).IsHomogeneous 1) ∧
    (∀ i, bind₁ lam (mu i) = X i) ∧ (∀ i, bind₁ mu (lam i) = X i) ∧
    (∀ i, aeval ξ (lam i) = x i) ∧
    ∀ j : Fin 10, z ≤ j.val → w813283 j (m j) ∧ (m j).totalDegree ≤ δ ∧ aeval ξ (m j) = 0 ∧
      aeval ξ (pderiv j (m j)) ≠ 0

def w761908 (z A w139207 : ℕ) (lam mu m : Fin 10 → w028937) : Prop :=
  (∀ i, w061632 (lam i) ≤ A ∧ w061632 (mu i) ≤ A) ∧ ∀ j : Fin 10, z ≤ j.val → w061632 (m j) ≤ w139207

lemma w765806 {F : Type} [Field F] {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → w028937} (h : w960950 x z δ ξ lam mu m) : v930451 x z δ ξ lam mu m := by
  obtain ⟨hz, ⟨hl, hm, hi1, w264240⟩, hx, hT, w573381⟩ := h
  exact ⟨hz, fun i => ⟨(hl i).1, (hm i).1⟩, hi1, w264240, hx, fun j hj =>
    ⟨(hT j hj).1, (hT j hj).2.1, (w573381 j hj).1, (w573381 j hj).2⟩⟩

lemma w796919 {F : Type} [Field F] {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → w028937} (h : v930451 x z δ ξ lam mu m) (hn : w761908 z (2 ^ (δ ^ 2)) (2 ^ (δ ^ 2)) lam mu m) :
    w960950 x z δ ξ lam mu m := by
  obtain ⟨hz, hh, hi1, w264240, hx, hj⟩ := h
  exact ⟨hz, ⟨fun i => ⟨(hh i).1, (hn.1 i).1⟩, fun i => ⟨(hh i).2, (hn.1 i).2⟩, hi1, w264240⟩, hx,
    fun j w261566 => ⟨(hj j w261566).1, (hj j w261566).2.1, hn.2 j w261566⟩,
    fun j w261566 => ⟨(hj j w261566).2.2.1, (hj j w261566).2.2.2⟩⟩

lemma w641196 (h1b : w316281) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b)
    (i : Fin 10) : bind₁ (w028712 j c) (w381272 j c i) = X i := by
  have := (h1b 10 j c b hb (X i)).2.2.2.2.2.1
  rwa [bind₁_X_right] at this

lemma w969587 (h1b : w316281) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b)
    (i : Fin 10) : bind₁ (w381272 j c) (w028712 j c i) = X i := by
  have := (h1b 10 j c b hb (X i)).2.2.2.2.1
  rwa [bind₁_X_right] at this

lemma w343657 {F : Type} [Field F] (h1b : w316281) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ)
    (hb : ∀ i, c i ≤ b) (ξ : Fin 10 → F) (P : w028937) :
    aeval (w948530 j c ξ) (bind₁ (w381272 j c) P) = aeval ξ P := by
  rw [aeval_bind₁]
  have e : (fun i => aeval (w948530 j c ξ) (w381272 j c i)) = ξ := by
    funext i
    have e1 : aeval (w948530 j c ξ) (w381272 j c i) = aeval ξ (bind₁ (w028712 j c) (w381272 j c i)) := by
      rw [aeval_bind₁]; rfl
    rw [e1, w641196 h1b j c b hb i, aeval_X]
  rw [e]

lemma w544736 (f : Fin 10 → w028937) (hf : ∀ i, (f i).IsHomogeneous 1) (P : w028937) (hP : P.IsHomogeneous 1) :
    (bind₁ f P).IsHomogeneous 1 := by
  have := hP.aeval (g := f) hf
  simpa using this

lemma w753754 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (w381272 j c i).IsHomogeneous 1 := by
  unfold w381272
  split_ifs
  · exact (isHomogeneous_X ℤ i).add (by
      simpa using (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j))
  · exact isHomogeneous_X ℤ i

lemma w917543 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (w028712 j c i).IsHomogeneous 1 := by
  unfold w028712
  split_ifs
  · exact (isHomogeneous_X ℤ i).sub (by
      simpa using (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j))
  · exact isHomogeneous_X ℤ i

lemma w236310 {F : Type} [Field F] (h1b : w316281) {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → w028937} (h : v930451 x z δ ξ lam mu m) (w271445 : Fin 10) (hj0 : w271445.val < z)
    (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b) :
    v930451 x z δ (w948530 w271445 c ξ) (w663739 w271445 c lam) (w525347 w271445 c mu) (w663739 w271445 c m) := by
  obtain ⟨hz, hh, hi1, w264240, hx, hj⟩ := h
  refine ⟨hz, fun i => ⟨w544736 _ (w753754 w271445 c) _ (hh i).1,
    w544736 _ (fun k => (hh k).2) _ (w917543 w271445 c i)⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [w525347]
    rw [bind₁_bind₁]
    have e : (fun k => bind₁ (w663739 w271445 c lam) (mu k)) = w381272 w271445 c := by
      funext k
      show bind₁ (fun i' => bind₁ (w381272 w271445 c) (lam i')) (mu k) = _
      rw [← bind₁_bind₁, hi1 k, bind₁_X_right]
    rw [e, w969587 h1b w271445 c b hb i]
  · intro i
    simp only [w663739]
    rw [bind₁_bind₁]
    have e : (fun k => bind₁ (w525347 w271445 c mu) (w381272 w271445 c k)) = mu := by
      funext k
      show bind₁ (fun i' => bind₁ mu (w028712 w271445 c i')) (w381272 w271445 c k) = mu k
      rw [← bind₁_bind₁, w641196 h1b w271445 c b hb k, bind₁_X_right]
    rw [e, w264240 i]
  · intro i
    simp only [w663739]
    rw [w343657 h1b w271445 c b hb, hx i]
  · intro j w261566
    obtain ⟨hL, hd, h0, hp⟩ := hj j w261566
    have hlt : w271445 < j := by rw [Fin.lt_def]; omega
    have E := h1b 10 w271445 c b hb (m j)
    refine ⟨⟨(E.2.2.2.2.2.2 j hlt).1 hL.1, ?_⟩, ?_, ?_, ?_⟩
    · simp only [w663739]; rw [E.1]; exact hL.2
    · simp only [w663739]; rw [E.1]; exact hd
    · simp only [w663739]; rw [w343657 h1b w271445 c b hb, h0]
    · simp only [w663739]; rw [(E.2.2.2.2.2.2 j hlt).2, w343657 h1b w271445 c b hb]; exact hp

lemma w504219 (i : Fin 10) : w061632 (X i : w028937) = 1 := by
  have := w733392.G.w688363.w594352 (σ := Fin 10) (Finsupp.single i 1) 1
  simpa [X] using this

lemma w905420 {F : Type} [Field F] (h1b : w316281) {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → w028937} (h : v930451 x z δ ξ lam mu m) (A w139207 : ℕ) (hA : 1 ≤ A)
    (hn : w761908 z A w139207 lam mu m) (w271445 : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b) :
    w761908 z (A * (b + 1)) (w139207 * (b + 1) ^ δ) (w663739 w271445 c lam) (w525347 w271445 c mu) (w663739 w271445 c m) := by
  obtain ⟨hz, hh, hi1, w264240, hx, hj⟩ := h
  refine ⟨fun i => ⟨?_, ?_⟩, fun j w261566 => ?_⟩
  · simp only [w663739]
    have E := (h1b 10 w271445 c b hb (lam i)).2.2.1
    refine E.trans ?_
    apply Nat.mul_le_mul (hn.1 i).1
    calc (b + 1) ^ (lam i).totalDegree ≤ (b + 1) ^ 1 :=
          Nat.pow_le_pow_right (by omega) (hh i).1.totalDegree_le
      _ = b + 1 := pow_one _
  · simp only [w525347]
    have E := (w733392.G.w836432 (Fin 10) (Fin 10) (w028712 w271445 c i) mu).1 A hA
      (fun k => (hn.1 k).2)
    refine E.trans ?_
    have hs : w061632 (w028712 w271445 c i) ≤ b + 1 := by
      have E2 := (h1b 10 w271445 c b hb (X i)).2.2.2.1
      rw [bind₁_X_right, w504219, totalDegree_X, one_mul, pow_one] at E2
      exact E2
    have w795580 : A ^ (w028712 w271445 c i).totalDegree ≤ A := by
      calc A ^ (w028712 w271445 c i).totalDegree ≤ A ^ 1 :=
            Nat.pow_le_pow_right hA (w917543 w271445 c i).totalDegree_le
        _ = A := pow_one _
    calc w061632 (w028712 w271445 c i) * A ^ (w028712 w271445 c i).totalDegree ≤ (b + 1) * A :=
          Nat.mul_le_mul hs w795580
      _ = A * (b + 1) := mul_comm _ _
  · simp only [w663739]
    have E := (h1b 10 w271445 c b hb (m j)).2.2.1
    refine E.trans ?_
    exact Nat.mul_le_mul (hn.2 j w261566) (Nat.pow_le_pow_right (by omega) (hj j w261566).2.1)

lemma w496053 {z A w139207 A' w640718 : ℕ} {lam mu m : Fin 10 → w028937} (h : w761908 z A w139207 lam mu m)
    (hA : A ≤ A') (hB : w139207 ≤ w640718) : w761908 z A' w640718 lam mu m :=
  ⟨fun i => ⟨(h.1 i).1.trans hA, (h.1 i).2.trans hA⟩, fun j hj => (h.2 j hj).trans hB⟩

end w733392.X.w802212

namespace w733392.X

open MvPolynomial w733392.G w733392.E

theorem w508244 (h1b : w316281) : w581521 := by
  intro F _ _ x z δ ξ lam mu m hδ hS hlm hm w630743 w367541 c1 c2 hj1 hj2 hc1 w009678
  have hpre := w802212.w765806 hS
  have w143865 : w802212.w761908 z (2 ^ δ) (2 ^ δ) lam mu m := ⟨hlm, hm⟩
  have hA : 1 ≤ 2 ^ δ := Nat.one_le_two_pow
  have w249690 := w802212.w236310 h1b hpre w630743 hj1 c1 _ hc1
  have hn1 := w802212.w905420 h1b hpre _ _ hA w143865 w630743 c1 _ hc1
  have hA1 : 1 ≤ 2 ^ δ * (δ ^ 14 + 1 + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have w726520 := w802212.w236310 h1b w249690 w367541 hj2 c2 _ w009678
  have hn2 := w802212.w905420 h1b w249690 _ _ hA1 hn1 w367541 c2 _ w009678
  have w221899 := w802212.w264225 δ hδ
  have w283160 := w802212.w575451 δ hδ
  have hb1 : 1 ≤ (δ ^ 62 + 2) ^ δ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hb2 : 1 ≤ δ ^ 62 + 2 := by omega
  refine ⟨w802212.w796919 w249690 (w802212.w496053 hn1 ?_ ?_),
    w802212.w796919 w726520 (w802212.w496053 hn2 ?_ ?_)⟩
  · refine le_trans ?_ w283160
    calc 2 ^ δ * (δ ^ 14 + 1 + 1) = 2 ^ δ * (δ ^ 14 + 2) * 1 := by ring
      _ ≤ 2 ^ δ * (δ ^ 14 + 2) * (δ ^ 62 + 2) := Nat.mul_le_mul_left _ hb2
  · refine le_trans ?_ w221899
    calc 2 ^ δ * (δ ^ 14 + 1 + 1) ^ δ = 2 ^ δ * (δ ^ 14 + 2) ^ δ * 1 := by ring
      _ ≤ 2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ := Nat.mul_le_mul_left _ hb1
  · refine le_trans (le_of_eq ?_) w283160; ring
  · refine le_trans (le_of_eq ?_) w221899; ring

end w733392.X
