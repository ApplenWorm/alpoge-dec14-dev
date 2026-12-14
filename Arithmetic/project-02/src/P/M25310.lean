import P.M64888
import P.M68163

noncomputable section

namespace w439130.w618655

open w893729 w893729.v010040 Module NumberField w848704 MvPolynomial
open scoped Classical

namespace w146576

theorem comp {F : Type} [Field F] [Algebra F w687479] {s r r' : ℕ} {b : Fin s → w687479}
    {u : Fin r' → Fin s → w687479} {η : ℝ} (h : w878740 F b u η) (σ : Fin r → Fin r') : w878740 F b (fun a => u (σ a)) η where
  w163620 γ i j e a := h.w163620 γ i j e (σ a)
  inf τ a := h.inf τ (σ a)
  fin v w573381 p hp hl := by
    obtain ⟨⟨ρ, c, h1, h2, h3⟩, h4, h5, w911673⟩ := h.fin v w573381 p hp hl
    exact ⟨⟨fun a => ρ (σ a), c, fun a => h1 _, h2, fun a => h3 _⟩, fun a => h4 _, fun a => h5 _, fun a => w911673 _⟩

theorem v791119 (hC : v010040.w067722) (d s : ℕ) (ε : ℝ) (x y : ℕ → ℕ) (w382937 : Monotone x)
    (hD : ∀ (n : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)), (∀ p ∈ A, w467944 p ≤ x n) →
      ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ k, ∀ p ∈ Z k, w467944 p ≤ y n) ∧
        w066914 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → w687479, v819083 F b →
          ∃ (r : ℕ) (u : Fin r → Fin s → w687479), w386538 b u A Z ∧ w878740 F b u (ε * (ht b + 1)))
    (hV : ∀ (k : ℕ) (q : MvPolynomial (Fin k) ℤ), q ≠ 0 → ∃ Y : Finset (MvPolynomial (Fin k) ℤ),
      (∀ n, w467944 q ≤ y n → ∀ q' ∈ Y, w467944 q' ≤ x (n + 1)) ∧
        ∀ b : Fin k → w687479, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ w466165 b q' ≠ 0) (k : ℕ) : ∀ n, n + k = s →
    ∀ Q : Finset (Fin n → MvPolynomial (Fin s) ℤ), (∀ p ∈ Q, ∀ j, w467944 (p j) ≤ x n) →
      ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ), (∀ p ∈ P, ∀ j, w467944 (p.2 j) ≤ x s) ∧
      w066914 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → w687479, v819083 F b → ∀ p ∈ Q, (∀ j, aeval b (p j) = 0) →
        LinearIndependent w687479 (fun j => w466165 b (p j)) →
        ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → w687479), w678714 p.2 b u ∧ w878740 F b u (ε * (ht b + 1)) := by
  have im : ∀ n ≤ s, ∀ Q : Finset (Fin n → MvPolynomial (Fin s) ℤ), (∀ p ∈ Q, ∀ j, w467944 (p j) ≤ x n) →
      ∀ p ∈ (Q.image fun p => ⟨n, p⟩ : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ)), ∀ j, w467944 (p.2 j) ≤ x s := by
    intro n hn Q hQ p hp
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
    exact fun j => (hQ p' hp' j).trans (w382937 hn)
  induction k with
  | zero =>
    intro n hn Q hQ
    refine ⟨Q.image fun p => ⟨n, p⟩, im n (by omega) Q hQ, fun F _ _ _ _ b _ p hp h0 hi =>
      ⟨⟨n, p⟩, Finset.mem_image_of_mem _ hp, 0, Fin.elim0,
      ⟨hn, linearIndependent_empty_type, hi, fun j => ⟨h0 j, fun a => a.elim0⟩⟩, fun _ _ _ _ a => a.elim0,
      fun _ a => a.elim0, fun v _ _ _ _ => ⟨⟨Fin.elim0, 0, fun a => a.elim0, fun _ => by simp, fun a => a.elim0⟩,
        fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩⟩⟩
  | succ k ih =>
    intro n hn Q hQ
    obtain ⟨Z, w512847, hZc, H⟩ := hD n (Q.biUnion fun p => Finset.univ.image p) fun q hq => by
      obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.1 hq
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact hQ p hp j
    choose! Y w776505 hY using hV (k + 1)
    obtain ⟨P, hPc, hP⟩ := ih (n + 1) (by omega) (Q.biUnion fun p => Finset.univ.biUnion fun T : Fin (k + 1) → Fin s =>
      (Z (k + 1)).biUnion fun q => (Y q).image fun q' => Fin.cons (rename T q') p) fun p' hp' => by
        obtain ⟨p, hp, hp'⟩ := Finset.mem_biUnion.1 hp'
        obtain ⟨T, -, hp'⟩ := Finset.mem_biUnion.1 hp'
        obtain ⟨q, hq, hp'⟩ := Finset.mem_biUnion.1 hp'
        obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp'
        exact Fin.cases ((w127918.w611136 T q').trans (w776505 q (fun h => w512847 _ (h ▸ hq)) n (hZc _ q hq) q' hq'))
          fun j => (hQ p hp j).trans (w382937 (Nat.le_succ n))
    refine ⟨P ∪ Q.image fun p => ⟨n, p⟩, fun p hp => (Finset.mem_union.1 hp).elim (hPc p) (im n (by omega) Q hQ p),
      fun F _ _ _ hd b hb p hp h0 hi => ?_⟩
    obtain ⟨r', u, ⟨h1, h2⟩, hm⟩ := H F hd b hb
    obtain ⟨r, T, hT, hr, hy⟩ := (hC w687479 s).1 n _ hi
    obtain rfl : r = k + 1 := by omega
    rcases h2 (k + 1) (by omega) T with ⟨q, hq, w190203⟩ | h3
    · obtain ⟨q', hq', h4, h5⟩ := hY q (fun h => w512847 _ (h ▸ hq)) _ w190203
      have w911673 := hy (w466165 b (rename T q')) (fun h => h5 (funext fun i => by
        have := congrFun h (T i)
        rwa [w466165, pderiv_rename hT, aeval_rename] at this)) fun i hi => by
          rw [w466165, pderiv_eq_zero_of_notMem_vars fun h => ?_, map_zero]
          obtain ⟨j, _, rfl⟩ := mem_vars_rename T q' h
          exact hi ⟨j, rfl⟩
      obtain ⟨p', hp', h7⟩ := hP F hd b hb (Fin.cons (rename T q') p) (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_biUnion.2
        ⟨T, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_image_of_mem _ hq'⟩⟩⟩)
        (Fin.cases (by rw [Fin.cons_zero, aeval_rename]; exact h4) fun j => h0 j)
        (by convert w911673 using 2 with j; exact Fin.cases rfl (fun _ => rfl) j)
      exact ⟨p', Finset.mem_union_left _ hp', h7⟩
    · obtain ⟨σ, hσ⟩ := (hC w687479 s).2 _ _ u T h3
      exact ⟨⟨n, p⟩, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp), k + 1, fun a => u (σ a),
        ⟨hr, hσ, hi, fun j => ⟨h0 j, fun a => h1 _ _ (Finset.mem_biUnion.2
          ⟨p, hp, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) (h0 j)⟩⟩, comp hm σ⟩

end w146576

theorem w144576 : w146576 := by
  rintro ⟨w930378, ⟨w912355, w040448, -, w627752⟩, hD⟩ ⟨w246706, ⟨w555645, w806917, w575652, w224538⟩, hV⟩ hC
  have w757562 : w733139 w912355 := .w366159 w040448
  have tV : w733139 w555645 := .w366159 w806917
  obtain ⟨H, w040587, -, hH⟩ := w733139.iterate (G := fun c => c + w555645 (w912355 c)) (by fun_prop)
  refine ⟨fun p => H (sz p), w040587.comp w733139.id'.size, fun d s ε hε => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = sz (d, s, v874003 ε) := ⟨_, rfl⟩
  have hm' : m = d + (s + sz (v874003 ε)) := hm
  let x : ℕ → ℕ := fun n => Nat.rec 0 (fun _ t => t + m + w555645 (w912355 (t + m))) n
  have xs : ∀ n, x (n + 1) = x n + m + w555645 (w912355 (x n + m)) := fun _ => rfl
  obtain ⟨P, hPc, hP⟩ := w146576.v791119 hC d s ε x (fun n => w912355 (x n + m))
    (monotone_nat_of_le_succ fun n => by rw [xs]; omega)
    (fun n A hA => by
      obtain ⟨Z, h1, h2, h3⟩ := hD d s A ε hε (x n) hA
      refine ⟨Z, h1, fun k p hp => (h2 k p hp).trans ((w627752 _).trans_eq (congrArg w912355 ?_)), h3⟩
      show d + (s + (x n + sz (v874003 ε))) = _
      omega)
    (fun k q hq => by
      obtain ⟨Y, h1, h2⟩ := hV k q hq
      exact ⟨Y, fun n hn q' hq' => (h1 q' hq').trans ((w224538 _).trans ((w575652 hn).trans (Nat.le_add_left _ _))), h2⟩)
    s 0 (zero_add s) {Fin.elim0} fun _ _ j => j.elim0
  refine ⟨P, fun p hp j => (hPc p hp j).trans ?_, fun F _ _ _ hd b hb =>
    hP F hd b hb _ (Finset.mem_singleton_self _) (fun j => j.elim0) linearIndependent_empty_type⟩
  beta_reduce
  rw [← hm]
  exact hH x s m (by omega) (Nat.zero_le _) fun i _ => ⟨x i + m, le_rfl, (xs i).le⟩

end w439130.w618655
