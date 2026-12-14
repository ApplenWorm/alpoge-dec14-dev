import P.M86570
import P.M68729

namespace w595962.v240081.w991617

open Finset w974679 w823596.w686899

open private w931091 from P.M65116

variable {e C : ℕ → ℕ → ℕ} {α : Type} [Primcodable α] {g N d k t : α → ℕ}

theorem w597404 {f : α → ℕ → ℕ → ℕ} (ht : Computable t)
    (hf : Computable fun x : α × ℕ × ℕ => f x.1 x.2.1 x.2.2) :
    Computable fun x => ∑ g ∈ range (t x + 1), ∑ k ∈ range (t x + 1), f x g k :=
  show Computable fun x => ((List.range (t x + 1)).map fun g => ((List.range (t x + 1)).map (f x g)).sum).sum from
    w980339 (map (v377363 (v639272 ht)) (w980339 (map (v377363 (v639272 (ht.comp .fst)))
      (hf.comp ((Computable.fst.comp .fst).pair ((Computable.snd.comp .fst).pair .snd))))))

variable (he : Computable₂ e) (hC : Computable₂ C) (hg : Computable g) (hN : Computable N) (hd : Computable d)
include he hC hg hN hd

theorem w698345 : Computable fun x => w336552 e C (g x) (N x) (d x) := by
  obtain ⟨r, hr, w485201⟩ : ∃ r, Computable r ∧ ∀ x, w971962 (g x) (N x) (d x) = r x :=
    ⟨_, w160684 hg hN hd, fun _ => rfl⟩
  obtain ⟨c, hc, w382967⟩ : ∃ c, Computable c ∧ ∀ x, w149822 (g x) (N x) = c x :=
    ⟨_, Computable₂.comp (f := w149822) (w277889.w993052.comp w931091) hg hN,
      fun _ => rfl⟩
  obtain ⟨D, hD, w121947⟩ : ∃ D : α × ℕ → ℕ, Computable D ∧ ∀ x j, w820816 (e j) (g x) (N x) (r x) = D (x, j) :=
    ⟨_, w593283 (hg.comp .fst) (hN.comp .fst) he .snd (hr.comp .fst), fun _ _ => rfl⟩
  obtain ⟨T, hT, eT⟩ : ∃ T : α × ℕ → ℕ, Computable T ∧ ∀ x j, bound (e j) (w552354 (g x) (N x) (r x)) = T (x, j) :=
    ⟨_, (w839549 he).comp .snd ((w568399 hg hN hr).comp .fst), fun _ _ => rfl⟩
  obtain ⟨m, hm, em⟩ : ∃ m, Computable m ∧ ∀ x,
      v880516 (g x) (N x) ((List.range (d x + 1)).map fun j => D (x, j)).sum = m x :=
    ⟨_, w388804 hg hN (w980339 (map (v377363 (add hd (.const 1))) hD)), fun _ => rfl⟩
  obtain ⟨S, hS, w459056⟩ : ∃ S : α × ℕ → ℕ, Computable S ∧ ∀ x j,
      ((List.range (T (x, j) + 1)).map (C j)).sum = S (x, j) :=
    ⟨_, w980339 (map (h := fun x n => C x.2 n) (v377363 (add hT (.const 1)))
      (hC.comp (Computable.snd.comp .fst) .snd)), fun _ _ => rfl⟩
  simp only [w336552, w485201, w382967, w121947, eT, em, w459056]
  fun_prop

theorem w238902 : Computable fun x => w632187 e C (g x) (N x) (d x) := by
  obtain ⟨r, hr, w485201⟩ : ∃ r, Computable r ∧ ∀ x, w971962 (g x) (N x) (d x) = r x :=
    ⟨_, w160684 hg hN hd, fun _ => rfl⟩
  obtain ⟨D, hD, w121947⟩ : ∃ D : α × ℕ → ℕ, Computable D ∧ ∀ x j, w820816 (e j) (g x) (N x) (r x) = D (x, j) :=
    ⟨_, w593283 (hg.comp .fst) (hN.comp .fst) he .snd (hr.comp .fst), fun _ _ => rfl⟩
  obtain ⟨S, hS, w459056⟩ : ∃ S, Computable S ∧ ∀ x, w336552 e C (g x) (N x) (d x) = S x :=
    ⟨_, w698345 he hC hg hN hd, fun _ => rfl⟩
  obtain ⟨Z, w512847, eZ⟩ : ∃ Z, Computable Z ∧ ∀ x, w166684 (3 ^ (1 + S x * 2 + 4 ^ g x * d x + d x)) = Z x :=
    ⟨_, w543478.comp (by fun_prop), fun _ => rfl⟩
  simp only [w632187, w485201, w121947, w459056, eZ]
  exact add (w980339 (map (v377363 (add hd (.const 1))) hD)) (add (.const 1) w512847)

omit he hC hN in
theorem w128871 (hk : Computable k) : Computable fun x => w874027 (g x) (k x) (d x) := by
  unfold w874027 w933826 w493923
  fun_prop

attribute [local irreducible] Computable

omit hg hN in
theorem w819126 (ht : Computable t) : Computable fun x => w899227 e C (d x) (t x) := by
  unfold w899227
  refine mul (.const 2) (v038148 (w597404 (f := fun x g k =>
    (w632187 e C g (2 * w493923 g) (w874027 g k (d x)) + 2) * (2 * w493923 g) ^ 2) ht ?_))
  have hN : Computable fun x : α × ℕ × ℕ => 2 * w493923 x.2.1 := by
    unfold w493923
    fun_prop
  have hD := w128871 (Computable.fst.comp .snd) (hd.comp .fst) (Computable.snd.comp .snd)
  have hT := w238902 he hC (Computable.fst.comp .snd) hN hD
  exact mul (add hT (.const 2)) (pow hN (.const 2))

omit hg hN in
theorem w088769 (ht : Computable t) : Computable fun x => w189785 e C (d x) (t x) := by
  unfold w189785
  refine w597404 (f := fun x g k => (w436066 (w874027 g k (d x)) + 2 * 64 ^ g + 2) *
    (((16 * (2 * w493923 g * k) ^ 2) ^ g) ^ 2 + (4 ^ g * w874027 g k (d x) + 2) *
      w145952 e C g (2 * w493923 g) (w874027 g k (d x))) *
    (w874027 g k (d x) * (2 * w493923 g) ^ 2) + w874027 g k (d x)) ht ?_
  have hN : Computable fun x : α × ℕ × ℕ => 2 * w493923 x.2.1 := by
    unfold w493923
    fun_prop
  have hD := w128871 (Computable.fst.comp .snd) (hd.comp .fst) (Computable.snd.comp .snd)
  obtain ⟨M, hM, w717726⟩ : ∃ M, Computable M ∧ ∀ x : α × ℕ × ℕ,
      w145952 e C x.2.1 (2 * w493923 x.2.1) (w874027 x.2.1 x.2.2 (d x.1)) = M x :=
    ⟨_, w314518 (Computable.fst.comp .snd) hN he hC hD, fun _ => rfl⟩
  obtain ⟨S, hS, w459056⟩ : ∃ S, Computable S ∧ ∀ x : α × ℕ × ℕ,
      w436066 (w874027 x.2.1 x.2.2 (d x.1)) = S x :=
    ⟨_, w713711.comp hD, fun _ => rfl⟩
  obtain ⟨L, hL, eL⟩ : ∃ L, Computable L ∧ ∀ x : α × ℕ × ℕ, w874027 x.2.1 x.2.2 (d x.1) = L x := ⟨_, hD, fun _ => rfl⟩
  obtain ⟨V, hV, w951878⟩ : ∃ V, Computable V ∧ ∀ x : α × ℕ × ℕ, 2 * w493923 x.2.1 = V x := ⟨_, hN, fun _ => rfl⟩
  simp only [w717726, w459056]
  simp only [eL, w951878]
  fun_prop

omit hg hN hd in
theorem w831606 : Computable₂ (w011735 e C) := by
  have hT := w819126 (α := (ℕ × ℕ) × ℕ × ℕ × ℕ) he hC (Computable.snd.comp .fst)
    (t := fun q => 8 * q.1.1 + q.2.1) (by fun_prop)
  have hL := w088769 (α := (ℕ × ℕ) × ℕ × ℕ × ℕ) he hC (Computable.snd.comp .fst)
    (t := fun q => 8 * q.1.1 + q.2.1) (by fun_prop)
  obtain ⟨T, hT, eT⟩ : ∃ T, Computable T ∧ ∀ q : (ℕ × ℕ) × ℕ × ℕ × ℕ, w899227 e C q.1.2 (8 * q.1.1 + q.2.1) = T q :=
    ⟨_, hT, fun _ => rfl⟩
  obtain ⟨L, hL, eL⟩ : ∃ L, Computable L ∧ ∀ q : (ℕ × ℕ) × ℕ × ℕ × ℕ, w189785 e C q.1.2 (8 * q.1.1 + q.2.1) = L q :=
    ⟨_, hL, fun _ => rfl⟩
  have step : Computable fun q : (ℕ × ℕ) × ℕ × ℕ × ℕ => w505802 e C q.1.2 (8 * q.1.1) q.2 := by
    simp only [w505802, eT, eL, w486558, w100696]
    fun_prop
  have it : Computable fun a : ℕ × ℕ => (w505802 e C a.2 (8 * a.1))^[8 * a.1 + 1] (1, 1, 1) :=
    iterate step (by fun_prop) (.const _)
  unfold Computable₂ w011735 w527032
  exact mul (mul (.const 128) (add .snd (.const 1))) (snd (snd it))

end w595962.v240081.w991617
