import P.M75772

namespace w595962

open w974679 w823596.w686899

open private w931091 from P.M65116

variable {e C : ℕ → ℕ → ℕ} {α : Type} [Primcodable α] {g N d k r : α → ℕ}

theorem w839549 (he : Computable₂ e) : Computable₂ fun k n => bound (e k) n := by
  have hs : Computable₂ fun k n => v791119 (e k) n := by
    obtain ⟨f, hf, w160708⟩ : ∃ f : ℕ × ℕ → ℕ, Computable f ∧ ∀ k n, e k n = f (k, n) := ⟨_, he, fun _ _ => rfl⟩
    simp only [Computable₂, v791119, w160708]
    fun_prop
  exact iterate (h := fun (x : ℕ × ℕ) n => v791119 (e x.1) n) (n := fun x => x.2 + 1) (g := fun x => x.2)
    (hs.comp (Computable.fst.comp .fst) .snd) (Computable.succ.comp .snd) .snd

theorem w543478 : Computable w166684 := w980339 (map w935250 (v563674 .snd))

theorem w713711 : Computable w436066 := by
  unfold w436066
  fun_prop

variable (hg : Computable g) (hN : Computable N)
include hg hN

theorem w388804 (hk : Computable k) : Computable fun x => v880516 (g x) (N x) (k x) := by
  unfold v880516
  fun_prop

theorem w729849 (hk : Computable k) : Computable fun x => v929803 (k x) (g x) (N x) := by
  unfold v929803
  fun_prop

theorem w953816 (hd : Computable d) : Computable fun x => w421604 (g x) (N x) (d x) := by
  unfold w421604
  fun_prop

theorem w160684 (hd : Computable d) : Computable fun x => w971962 (g x) (N x) (d x) := by
  have hk := w775731.comp hg hN
  unfold w971962 w315285
  exact add (mul hd (add (add (mul (add (w729849 hg hN hk) (.const 1)) hk) (.const 1))
    (w713711.comp hd))) (.const 1)

theorem w568399 (hr : Computable r) : Computable fun x => w552354 (g x) (N x) (r x) := by
  have hk := w775731.comp hg hN
  unfold w552354
  exact add (add (add (add (w729849 hg hN hk) (mul hr (pow hN (mul (.const 2) hg)))) hr) hk) (.const 1)

theorem w593283 (he : Computable₂ e) (hk : Computable k) (hr : Computable r) :
    Computable fun x => w820816 (e (k x)) (g x) (N x) (r x) := by
  have : Computable fun x => (N x ^ (2 * g x) + 1) * w100696 (g x) (N x) := by
    unfold w100696
    fun_prop
  unfold w820816
  exact add ((w839549 he).comp hk (w568399 hg hN hr)) this

theorem w386455 (hd : Computable d) (hk : Computable k) :
    Computable fun x => w590192 (g x) (N x) (d x) (k x) := by
  have : Computable fun x => 3 ^ (1 + k x * 2 + 4 ^ g x * d x + d x) := by fun_prop
  unfold w590192
  exact add hk (mul (add (.const 1) hk)
    (pow (w388804 hg hN (add (.const 1) (w543478.comp this))) (.const 2)))

theorem w314518 (he : Computable₂ e) (hC : Computable₂ C) (hd : Computable d) :
    Computable fun x => w145952 e C (g x) (N x) (d x) := by
  refine w386455 hg hN hd ?_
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

theorem w589040 (he : Computable₂ e) (hC : Computable₂ C) (hd : Computable d) :
    Computable fun x => w587778 e C (g x) (N x) (d x) := by
  have level := w953816 hg hN hd
  unfold w587778
  exact add (w314518 hg hN he hC level) level

end w595962
