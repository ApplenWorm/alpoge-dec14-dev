module
public import P.M12419
import P.M33381

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial w439130.V w439130.V.w618655 w351061 w387988.w233111 w387988.w897473.w265361

private abbrev w725805 (g : ℕ) (φ S : Type) : Type :=
  (Fin (g + 1) × Fin (g + 1)) ⊕ (φ × Fin (g + 1) × Fin (g + 1)) ⊕ (φ × Fin (g + 1)) ⊕ S

private abbrev w744680 (M φ U : Type) : Type := Option (M ⊕ (M × φ) ⊕ U)

private def w709718 {M φ U : Type} : w744680 M φ U → ℕ
  | none => 0
  | some (.inl _) => 0
  | some (.inr (.inl _)) => 1
  | some (.inr (.inr _)) => 2

open MvPolynomial in
private def w139022 (g : ℕ) {M φ S U : Type} (w564880 w810407 : U → MvPolynomial (M × φ) ℤ) :
    w744680 M φ U → MvPolynomial (w725805 g φ S ⊕ M ⊕ w744680 M φ U) ℤ
  | none => X (.inr (.inr none))
  | some (.inl i) => ∑ w085426 : Fin (g + 1) × Fin (g + 1),
      X (.inl (.inl w085426)) * X (.inr (.inl i)) ^ (w085426.2 : ℕ) *
        X (.inr (.inr (some (.inl i)))) ^ (w085426.1 : ℕ)
  | some (.inr (.inl (i, f))) => (∑ b : Fin (g + 1), X (.inl (.inr (.inr (.inl (f, b))))) *
      X (.inr (.inl i)) ^ (b : ℕ)) * X (.inr (.inr (some (.inr (.inl (i, f)))))) -
      ∑ w085426 : Fin (g + 1) × Fin (g + 1), X (.inl (.inr (.inl (f, w085426.1, w085426.2)))) *
        X (.inr (.inl i)) ^ (w085426.2 : ℕ) * X (.inr (.inr (some (.inl i)))) ^ (w085426.1 : ℕ)
  | some (.inr (.inr u)) => rename (fun p => .inr (.inr (some (.inr (.inl p))))) (w810407 u) *
      X (.inr (.inr (some (.inr (.inr u))))) -
      rename (fun p => .inr (.inr (some (.inr (.inl p))))) (w564880 u)

open MvPolynomial in
private theorem w828257 {σ τ : Type} (f : σ → τ) (j : τ) (hf : ∀ a, f a ≠ j)
    (p : MvPolynomial σ ℤ) : MvPolynomial.pderiv j (MvPolynomial.rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
    simp [Derivation.leibniz, hp, MvPolynomial.pderiv_X, hf a]

open MvPolynomial in
private theorem w951479 (g : ℕ) {M φ S U : Type}
    (w564880 w810407 : U → MvPolynomial (M × φ) ℤ) (r j : w744680 M φ U) (w693883 : j ≠ r)
    (hrk : w709718 r ≤ w709718 j) :
    pderiv (.inr (.inr j)) (w139022 (S := S) g w564880 w810407 r) = 0 := by
  classical
  rcases r with _ | (i | ⟨i, f⟩ | u) <;> rcases j with _ | (j | ⟨j, f'⟩ | u') <;>
    simp_all [w139022, w709718, map_sum, Derivation.leibniz, Derivation.leibniz_pow,
      w828257]

open MvPolynomial in
private theorem w855770 (g : ℕ) {M φ S U : Type}
    (w564880 w810407 : U → MvPolynomial (M × φ) ℤ) :
    pderiv (.inr (.inr none)) (w139022 (S := S) g w564880 w810407 none) = 1 ∧
    (∀ i, pderiv (.inr (.inr (some (.inl i)))) (w139022 (S := S) g w564880 w810407 (some (.inl i))) =
      ∑ w085426 : Fin (g + 1) × Fin (g + 1), X (.inl (.inl w085426)) * X (.inr (.inl i)) ^ (w085426.2 : ℕ) *
        (((w085426.1 : ℕ) : MvPolynomial (w725805 g φ S ⊕ M ⊕ w744680 M φ U) ℤ) *
          X (.inr (.inr (some (.inl i)))) ^ ((w085426.1 : ℕ) - 1))) ∧
    (∀ i f, pderiv (.inr (.inr (some (.inr (.inl (i, f))))))
        (w139022 (S := S) g w564880 w810407 (some (.inr (.inl (i, f))))) =
      ∑ b : Fin (g + 1), X (.inl (.inr (.inr (.inl (f, b))))) * X (.inr (.inl i)) ^ (b : ℕ)) ∧
    ∀ u, pderiv (.inr (.inr (some (.inr (.inr u)))))
        (w139022 (S := S) g w564880 w810407 (some (.inr (.inr u)))) =
      rename (fun p => .inr (.inr (some (.inr (.inl p))))) (w810407 u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [w139022]
  · intro i
    simp [w139022, map_sum, Derivation.leibniz, Derivation.leibniz_pow]
  · intro i f
    simp [w139022, map_sum, Derivation.leibniz, Derivation.leibniz_pow]
  · intro u
    have h0 : ∀ w : MvPolynomial (M × φ) ℤ,
        pderiv (Sum.inr (Sum.inr (some (Sum.inr (Sum.inr u)))) :
            w725805 g φ S ⊕ M ⊕ w744680 M φ U)
          (rename (fun p : M × φ => (Sum.inr (Sum.inr (some (Sum.inr (Sum.inl p)))) :
            w725805 g φ S ⊕ M ⊕ w744680 M φ U)) w) = 0 :=
      fun w => w828257 _ _ (fun p => by simp) w
    simp [w139022, Derivation.leibniz, h0]

private theorem w863310 (w259668 : w450958) (g : ℕ) {M φ S U : Type}
    (w564880 w810407 : U → MvPolynomial (M × φ) ℤ) (ha : ∀ u, v992012 g (w564880 u)) (hb : ∀ u, v992012 g (w810407 u))
    (r : w744680 M φ U) : v992012 (3 * (g + 2) ^ 2) (w139022 (S := S) g w564880 w810407 r) := by
  classical
  set V := w725805 g φ S ⊕ M ⊕ w744680 M φ U
  have mono : ∀ {a b : ℕ} {P : MvPolynomial V ℤ}, a ≤ b → v992012 a P → v992012 b P :=
    fun {a b P} h hP => (w259668 V V a b P P).1 h hP
  have hX : ∀ v : V, v992012 1 (MvPolynomial.X v : MvPolynomial V ℤ) :=
    fun v => (w259668 V V 0 0 0 0).2.2.1 v
  have hneg : ∀ {a : ℕ} {P : MvPolynomial V ℤ}, v992012 a P → v992012 a (-P) :=
    fun {a P} hP => (w259668 V V a 0 P P).2.2.2.2.1 hP
  have w081924 : ∀ {a : ℕ} {P Q : MvPolynomial V ℤ}, v992012 a P → v992012 a Q →
      v992012 (a + 1) (P + Q) :=
    fun {a P Q} hP hQ => (w259668 V V a 0 P Q).2.2.2.2.2.1 hP hQ
  have hmul : ∀ {a b : ℕ} {P Q : MvPolynomial V ℤ}, v992012 a P → v992012 b Q →
      v992012 (a + b) (P * Q) :=
    fun {a b P Q} hP hQ => (w259668 V V a b P Q).2.2.2.2.2.2.1 hP hQ
  have w462571 : ∀ {a : ℕ} {P : MvPolynomial V ℤ} (k : ℕ), v992012 a P → v992012 (k * a) (P ^ k) :=
    fun {a P} k hP => (w259668 V V a 0 P P).2.2.2.2.2.2.2.1 hP k
  have w994600 : ∀ {a : ℕ} {P : MvPolynomial (M × φ) ℤ} (f : M × φ → V), v992012 a P →
      v992012 a (MvPolynomial.rename f P) :=
    fun {a P} f hP => (w259668 (M × φ) V a 0 P P).2.2.2.2.2.2.2.2.2.1 hP f
  have hsum : ∀ {ι : Type} {a : ℕ} (s : Finset ι) (f : ι → MvPolynomial V ℤ),
      (∀ i ∈ s, v992012 a (f i)) → v992012 (a + s.card) (∑ i ∈ s, f i) :=
    fun {ι a} s f hf => ((w259668 V ι a 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1
  have hsub : ∀ {a : ℕ} {P Q : MvPolynomial V ℤ}, v992012 a P → v992012 a Q →
      v992012 (a + 1) (P - Q) :=
    fun hP hQ => by rw [sub_eq_add_neg]; exact w081924 hP (hneg hQ)
  have w220495 : ∀ (c t y : V) (a b : ℕ), a ≤ g → b ≤ g →
      v992012 (2 * g + 1)
        (MvPolynomial.X c * MvPolynomial.X t ^ b * MvPolynomial.X y ^ a : MvPolynomial V ℤ) := by
    intro c t y a b ha hb
    exact mono (by nlinarith) (hmul (hmul (hX c) (w462571 b (hX t))) (w462571 a (hX y)))
  have hP : ∀ (c : Fin (g + 1) × Fin (g + 1) → V) (t y : V),
      v992012 (2 * g + 1 + (g + 1) ^ 2) (∑ w085426 : Fin (g + 1) × Fin (g + 1), MvPolynomial.X (c w085426) *
        MvPolynomial.X t ^ (w085426.2 : ℕ) * MvPolynomial.X y ^ (w085426.1 : ℕ) : MvPolynomial V ℤ) := by
    intro c t y
    have h := hsum (Finset.univ : Finset (Fin (g + 1) × Fin (g + 1))) _
      (fun w085426 _ => w220495 (c w085426) t y w085426.1 w085426.2 (Nat.lt_succ_iff.mp w085426.1.2)
        (Nat.lt_succ_iff.mp w085426.2.2))
    simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq] using h
  have hB : ∀ (c : Fin (g + 1) → V) (t : V),
      v992012 (2 * g + 2) (∑ b : Fin (g + 1), MvPolynomial.X (c b) * MvPolynomial.X t ^ (b : ℕ) :
        MvPolynomial V ℤ) := by
    intro c t
    have h := hsum (Finset.univ : Finset (Fin (g + 1))) _
      (fun b _ => mono (a := 1 + (b : ℕ) * 1) (b := g + 1) (by have := b.2; omega)
        (hmul (hX (c b)) (w462571 b (hX t))))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact mono (by omega) h
  rcases r with _ | i | ⟨i, f⟩ | u
  · exact mono (Nat.one_le_iff_ne_zero.mpr (by positivity)) (hX _)
  · exact mono (by nlinarith) (hP _ _ _)
  · refine mono (a := 2 * g + 3 + (g + 1) ^ 2 + 1) (by nlinarith) (hsub ?_ ?_)
    · exact mono (by nlinarith) (hmul (hB _ _) (hX _))
    · exact mono (by nlinarith) (hP _ _ _)
  · refine mono (a := g + 1 + 1) (by nlinarith) (hsub ?_ ?_)
    · exact hmul (w994600 _ (hb u)) (hX _)
    · exact mono (by omega) (w994600 _ (ha u))

private def w433206 {L M φ U : Type} [Zero L] (w541791 w037897 : M → L) (w060683 : M × φ → L) (w766109 : U → L) :
    M ⊕ w744680 M φ U → L
  | .inl i => w541791 i
  | .inr none => 0
  | .inr (some (.inl i)) => w037897 i
  | .inr (some (.inr (.inl p))) => w060683 p
  | .inr (some (.inr (.inr u))) => w766109 u

private def w401281 {F : Type} (g : ℕ) {φ S : Type} (c₀ : Fin (g + 1) × Fin (g + 1) → F)
    (w929975 : φ × Fin (g + 1) × Fin (g + 1) → F) (w010438 : φ × Fin (g + 1) → F) (cS : S → F) :
    w725805 g φ S → F
  | .inl w085426 => c₀ w085426
  | .inr (.inl p) => w929975 p
  | .inr (.inr (.inl p)) => w010438 p
  | .inr (.inr (.inr s)) => cS s

open MvPolynomial in
theorem w463495 : w670665 := by
  intro hV w482950 w259668 hE G hG hR F K _ _ _ _ P₀ t y D g H A M φ _ _ _ _ _ P q Φ 𝒰 S w245098 w378312 w795580 w774704
    hcard hrep h𝒰 hS
  classical
  obtain ⟨hVr, -⟩ := hV F K
  obtain ⟨w373821, w333706⟩ := hR F K P₀ t y D g H w245098 w378312 w795580 w774704
  have hH : 0 ≤ H := (w079567 P₀).trans w774704
  obtain ⟨w060250, w232560, w102513, w462345⟩ := w480940 w482950 hG g
  obtain ⟨hN1, hN2, w360284, w880662, w443466, w579747, w743545⟩ := w539499 g (G g) (G^[3] g) (Fintype.card M)
    (Fintype.card φ) 𝒰.card S.card (G^[40] g) hcard w060250 w232560 w102513 w462345
  have w961853 : ∀ O : v566686 F K, v080867 O 0 = 0 := fun O => by
    obtain ⟨ψ, hψ, -⟩ := hVr O
    simpa using (hψ 0).symm
  have w534835 := hrep
  choose Af w439279 w068587 w526915 w327331 w799023 w380295 w320797 using hrep
  have hq : ∀ u : {u // u ∈ 𝒰}, ∃ a b : MvPolynomial (M × φ) ℤ, v992012 g a ∧ v992012 g b ∧
      aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) b ≠ 0 ∧
      aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) b * (u : P.L) =
        aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) a :=
    fun u => (h𝒰 u u.2).2
  choose w564880 w810407 w239411 w224255 w156631 hab using hq
  have hane : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (w564880 u) ≠ 0 := by
    intro u h
    rw [← hab u] at h
    exact (h𝒰 u u.2).1 ((mul_eq_zero.mp h).resolve_left (w156631 u))
  set w207828 : K := (derivative P₀).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y with w768970
  have w711206 : w207828 ≠ 0 := w725653 w245098
  obtain ⟨w695990, w362407⟩ := w102493 P₀ g w795580
  have w488916 : v208099 F t y g (H + g + 1) w207828 := by
    refine ⟨derivative P₀, 1, one_ne_zero, w695990, by simp, fun i j => ?_, fun j => ?_,
      by simp [w768970]⟩
    · rw [w362407]
      by_cases hi : i + 1 ≤ g
      · rw [mul_comm]
        refine (w371941 _ _).trans ?_
        have := w189626 P₀ (i + 1) j
        have : ((i + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast hi
        linarith
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := P₀) (by have := w795580.1; omega),
          Polynomial.coeff_zero, zero_mul, (w120967).1]
        positivity
    · rw [Polynomial.coeff_one]
      split_ifs <;> simp only [(w120967).1, (w120967).2] <;> positivity
  obtain ⟨-, w615442⟩ := hR F K P₀ t y D g (H + g + 1) w245098 w378312 w795580 (by linarith)
  have w646960 : ∀ f, aeval t (w439279 f) ≠ 0 := fun f h => w245098.transcendental ⟨w439279 f, w068587 f, h⟩
  have w684918 : ∀ f, v208099 F t y g H (aeval t (w439279 f)) := by
    intro f
    refine ⟨Polynomial.C (w439279 f), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_,
      fun j => ?_, by simp⟩
    · rw [Polynomial.coeff_C]; split_ifs
      · exact w327331 f
      · simp
    · rw [Polynomial.coeff_C]; split_ifs
      · exact w380295 f j
      · simp [(w120967).1, hH]
    · rw [Polynomial.coeff_one]
      split_ifs <;> simp [(w120967).1, (w120967).2, hH]
  let w124719 : K → Set (v566686 F K) := fun a =>
    {O | (G g : ℝ) * (1 + H + ht (v080867 O t) + ht (v080867 O y)) < ht (v080867 O a)}
  let B : Set (v566686 F K) := {O | ¬(t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)} ∪
    {O | v080867 O w207828 = 0} ∪ ⋃ f, ({O | v080867 O (aeval t (w439279 f)) = 0} ∪ w124719 (Φ f))
  have w647923 : ∀ f, (w124719 (Φ f)).encard ≤ G g := by
    intro f
    by_cases hf : Φ f = 0
    · have : w124719 (Φ f) = ∅ := by
        ext O
        simp only [w124719, hf, w961853, (w120967).1, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_lt]
        have := w324144 (v080867 O t); have := w324144 (v080867 O y)
        positivity
      rw [this, Set.encard_empty]; simp
    · exact (Set.encard_le_encard fun O hO => Or.inr hO).trans
        ((w333706 _ _ (w534835 f) (w534835 f)).2.1 hf)
  have w314780 : B.encard ≤ (G^[40] g : ℕ) := by
    have h1 : ({O : v566686 F K | v080867 O w207828 = 0}).encard ≤ G g :=
      (Set.encard_le_encard fun O hO => Or.inl hO).trans ((w615442 _ _ w488916 w488916).2.1 w711206)
    have h2 : ∀ f, ({O : v566686 F K | v080867 O (aeval t (w439279 f)) = 0} ∪ w124719 (Φ f)).encard ≤
        (G g + G g : ℕ) :=
      fun f => (Set.encard_union_le _ _).trans (by
        push_cast
        exact add_le_add ((Set.encard_le_encard fun O hO => Or.inl hO).trans
          ((w333706 _ _ (w684918 f) (w684918 f)).2.1 (w646960 f))) (w647923 f))
    refine (Set.encard_union_le _ _).trans ((add_le_add
      ((Set.encard_union_le _ _).trans (add_le_add w373821 h1)) (w557650 _ _ h2)).trans ?_)
    exact_mod_cast w360284
  have w618581 : ∀ O : v566686 F K, t ∈ O.1 → y ∈ O.1 → ∀ Q : F[X][X], w027929 Q g →
      Q.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ O.1 := by
    intro O ht hy Q hQ
    rw [← w827048 Q g hQ t y]
    exact sum_mem fun w085426 _ => mul_mem (mul_mem (O.2.1 _) (pow_mem ht _)) (pow_mem hy _)
  have w824766 : ∀ O : v566686 F K, t ∈ O.1 → ∀ Q : F[X], Q.natDegree ≤ g → aeval t Q ∈ O.1 := by
    intro O ht Q hQ
    rw [← w654062 Q g hQ t]
    exact sum_mem fun b _ => mul_mem (O.2.1 _) (pow_mem ht _)
  have w926297 : ∀ O, O ∉ B → t ∈ O.1 ∧ y ∈ O.1 ∧ (∀ f ∈ O.1, D f ∈ O.1) ∧ v080867 O w207828 ≠ 0 ∧
      (∀ f, v080867 O (aeval t (w439279 f)) ≠ 0) ∧
      (∀ f, ht (v080867 O (Φ f)) ≤ G g * (1 + H + ht (v080867 O t) + ht (v080867 O y))) := by
    intro O hO
    simp only [B, w124719, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_not, not_lt] at hO
    exact ⟨hO.1.1.1, hO.1.1.2.1, hO.1.1.2.2, hO.1.2, fun f => (hO.2 f).1, fun f => (hO.2 f).2⟩
  have w361728 : ∀ O, O ∉ B → ∀ f, Φ f ∈ O.1 := by
    intro O hO f
    obtain ⟨ht, hy, -, -, w500740, -⟩ := w926297 O hO
    obtain ⟨ψ, -, -, hinv⟩ := hVr O
    have : Φ f = (aeval t (w439279 f))⁻¹ * (Af f).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      rw [← w320797 f, inv_mul_cancel_left₀ (w646960 f)]
    rw [this]
    exact mul_mem (hinv _ (w500740 f)) (w618581 O ht hy _ (w526915 f))
  let c : w725805 g φ {c // c ∈ S} → F := w401281 g (fun w085426 => (P₀.coeff w085426.1).coeff w085426.2)
    (fun p => ((Af p.1).coeff p.2.1).coeff p.2.2) (fun p => (w439279 p.1).coeff p.2) fun s => s.1
  let co : P.L → w744680 M φ {u // u ∈ 𝒰} := fun u =>
    if h : u ∈ 𝒰 then some (.inr (.inr ⟨u, h⟩)) else none
  let 𝒲 : Finset (MvPolynomial (M × φ) F) :=
    Finset.univ.image (fun u : {u // u ∈ 𝒰} => map (Int.castRingHom F) (w564880 u)) ∪
      Finset.univ.image (fun u : {u // u ∈ 𝒰} => map (Int.castRingHom F) (w810407 u))
  have w339980 : ∀ (w : M × φ → P.L) (Q : MvPolynomial (M × φ) ℤ),
      aeval w (map (Int.castRingHom F) Q) = aeval w Q := by
    intro w Q
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  have w119449 : ∀ (w : M × φ → F) (Q : MvPolynomial (M × φ) ℤ),
      eval w (map (Int.castRingHom F) Q) = aeval w Q := by
    intro w Q
    rw [MvPolynomial.eval_map, MvPolynomial.aeval_def, algebraMap_int_eq]
  refine ⟨w725805 g φ {c // c ∈ S}, w744680 M φ {u // u ∈ 𝒰}, inferInstance, inferInstance,
    inferInstance, w139022 (S := {c // c ∈ S}) g w564880 w810407, c, co, 𝒲, B, ?_, fun r => ?_, ?_, ?_,
    ?_, ?_, w314780, ?_, ?_⟩
  · calc Fintype.card (w725805 g φ {c // c ∈ S} ⊕ M ⊕ w744680 M φ {u // u ∈ 𝒰})
        = (g + 1) * (g + 1) + Fintype.card φ * ((g + 1) * (g + 1)) + Fintype.card φ * (g + 1) +
          S.card + Fintype.card M +
            (Fintype.card M + Fintype.card M * Fintype.card φ + 𝒰.card + 1) := by
          simp [w725805, w744680, Fintype.card_sum, Fintype.card_option, Fintype.card_prod]
          ring
      _ ≤ _ := hN1
  · exact (w259668 _ Unit (3 * (g + 2) ^ 2) (G^[40] g) _ 0).1 hN2
      (w863310 w259668 g w564880 w810407 w239411 w224255 r)
  · intro b hb
    exact ⟨.inr (.inr (.inr ⟨b, hb⟩)), rfl⟩
  · have hcj : ∀ j, ht (c j) ≤ H := by
      rintro (w085426 | p | p | s)
      · exact (w189626 P₀ _ _).trans w774704
      · exact w799023 _ _ _
      · exact w380295 _ _
      · exact (hS s.1 s.2).2
    have w512847 : Fintype.card (w725805 g φ {c // c ∈ S}) ≤ G^[40] g := by
      calc Fintype.card (w725805 g φ {c // c ∈ S})
          = (g + 1) * (g + 1) + Fintype.card φ * ((g + 1) * (g + 1)) + Fintype.card φ * (g + 1) +
            S.card := by
            simp [w725805, Fintype.card_sum, Fintype.card_prod]
            ring
        _ ≤ _ := w743545
    calc ∑ j, ht (c j) ≤ ∑ _j : w725805 g φ {c // c ∈ S}, (1 + H) :=
          Finset.sum_le_sum fun j _ => by linarith [hcj j]
      _ = (Fintype.card (w725805 g φ {c // c ∈ S}) : ℝ) * (1 + H) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (G^[40] g : ℝ) * (1 + H) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast w512847) (by linarith)
  · refine (Finset.card_union_le _ _).trans (le_trans
      (add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
      w880662)
  · intro h hh
    simp only [𝒲, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hh
    rcases hh with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact ⟨((w955726 _ _).trans (w239411 u).1).trans w443466,
        by rw [w339980]; exact hane u⟩
    · exact ⟨((w955726 _ _).trans (w224255 u).1).trans w443466,
        by rw [w339980]; exact w156631 u⟩
  · intro O hO
    obtain ⟨ht, hy, hD, -⟩ := w926297 O hO
    exact ⟨ht, hy, w361728 O hO, hD⟩
  · intro x z hx hz w222601
    have hxg := fun i => w926297 (x i) (hx i)
    have hmem : ∀ i, ∀ f ∈ (x i).1,
        P.x (.inr i) f ∈ z.A ∧ z.val (P.x (.inr i) f) = v080867 (x i) f :=
      fun i f hf => by simpa using hz.mem (.inr i) f hf
    have w454955 : ∀ p : M × φ, P.x (.inr p.1) (Φ p.2) ∈ z.A :=
      fun p => (hmem p.1 (Φ p.2) (w361728 _ (hx p.1) p.2)).1
    have w118315 : (fun p : M × φ => z.val (P.x (.inr p.1) (Φ p.2))) =
        fun p : M × φ => v080867 (x p.1) (Φ p.2) :=
      funext fun p => (hmem p.1 (Φ p.2) (w361728 _ (hx p.1) p.2)).2
    have w020695 : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (w564880 u) ∈ z.A ∧
        z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (w564880 u)) =
          aeval (fun p : M × φ => v080867 (x p.1) (Φ p.2)) (w564880 u) := by
      intro u; rw [← w118315]; exact w921950 z _ w454955 (w564880 u)
    have w955620 : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (w810407 u) ∈ z.A ∧
        z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (w810407 u)) =
          aeval (fun p : M × φ => v080867 (x p.1) (Φ p.2)) (w810407 u) := by
      intro u; rw [← w118315]; exact w921950 z _ w454955 (w810407 u)
    have w752705 : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => v080867 (x p.1) (Φ p.2)) (w564880 u) ≠ 0 := by
      intro u
      have := w222601 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
      rwa [w119449] at this
    have w703229 : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => v080867 (x p.1) (Φ p.2)) (w810407 u) ≠ 0 := by
      intro u
      have := w222601 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
      rwa [w119449] at this
    have w598513 : ∀ u : {u // u ∈ 𝒰}, (u : P.L) ∈ z.A ∧
        z.val (u : P.L) * z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (w810407 u)) =
          z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (w564880 u)) := by
      intro u
      have w055743 : z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (w810407 u)) ≠ 0 := by
        rw [(w955620 u).2]; exact w703229 u
      have hinv := hz.inv _ (w955620 u).1 w055743
      have hu : (u : P.L) = (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (w810407 u))⁻¹ *
          aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (w564880 u) := by
        rw [← hab u, inv_mul_cancel_left₀ (w156631 u)]
      have w598513 : (u : P.L) ∈ z.A := by rw [hu]; exact z.A.mul_mem hinv (w020695 u).1
      refine ⟨w598513, ?_⟩
      rw [← w276910 z w598513 (w955620 u).1, mul_comm, hab u]
    let W : M ⊕ w744680 M φ {u // u ∈ 𝒰} → P.L := w433206 (fun i => P.x (.inr i) t)
      (fun i => P.x (.inr i) y) (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) fun u => (u : P.L)
    have w712313 : ∀ l, W l ∈ z.A := by
      rintro (i | _ | i | p | u)
      · exact (hmem i t (hxg i).1).1
      · exact z.A.zero_mem
      · exact (hmem i y (hxg i).2.1).1
      · exact w454955 p
      · exact (w598513 u).1
    have w559697 : ∀ s t', P.pd (.inr s) (W (.inl t')) = if s = t' then 1 else 0 := by
      intro s t'
      simp only [W, w433206, P.w981607, w378312, map_one, Sum.inr.injEq]
    have heq : ∀ r, aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W)
        (w139022 (S := {c // c ∈ S}) g w564880 w810407 r) = 0 := by
      rintro (_ | i | ⟨i, f⟩ | u)
      · simp [w139022, W, w433206]
      · refine (?_ : _ = P.x (.inr i) (P₀.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y)).trans
          (by rw [w245098.root, map_zero])
        rw [← w827048 P₀ g w795580 t y]
        simp [w139022, W, w433206, c, w401281, map_sum, map_mul, map_pow, AlgHom.commutes]
      · have hK : (∑ b : Fin (g + 1), algebraMap F K ((w439279 f).coeff b) * t ^ (b : ℕ)) * Φ f -
            ∑ w085426 : Fin (g + 1) × Fin (g + 1), algebraMap F K (((Af f).coeff w085426.1).coeff w085426.2) *
              t ^ (w085426.2 : ℕ) * y ^ (w085426.1 : ℕ) = 0 := by
          rw [w654062 (w439279 f) g (w327331 f) t, w827048 (Af f) g (w526915 f) t y, w320797 f,
            sub_self]
        have := congrArg (P.x (.inr i)) hK
        simp only [map_sub, map_mul, map_sum, map_pow, AlgHom.commutes, map_zero] at this
        rw [← this]
        simp [w139022, W, w433206, c, w401281]
      · have := hab u
        simp [w139022, W, w433206, MvPolynomial.aeval_rename, Function.comp_def, this]
    have w056385 : ∀ k, Sum.elim (fun j => algebraMap F P.L (c j)) W k ∈ z.A := by
      rintro (j | l)
      · exact (hz.const _).1
      · exact w712313 l
    have hwv : (fun k => z.val (Sum.elim (fun j => algebraMap F P.L (c j)) W k)) =
        Sum.elim c fun l => z.val (W l) := by
      funext k; rcases k with j | l
      · exact (hz.const _).2
      · rfl
    have w208364 : ∀ Q : MvPolynomial
        (w725805 g φ {c // c ∈ S} ⊕ M ⊕ w744680 M φ {u // u ∈ 𝒰}) ℤ,
        aeval (Sum.elim c fun l => z.val (W l)) Q =
          z.val (aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W) Q) := by
      intro Q; rw [← hwv]; exact (w921950 z _ w056385 Q).2.symm
    have w557112 : (Matrix.of fun i j => aeval (Sum.elim c fun l => z.val (W l))
        (pderiv (.inr (.inr j)) (w139022 (S := {c // c ∈ S}) g w564880 w810407 i))).det ≠ 0 := by
      obtain ⟨d0, w738747, w976041, du⟩ := w855770 (S := {c // c ∈ S}) g w564880 w810407
      refine w566764 _ w709718 (fun r j w693883 hrk => ?_) (fun r => ?_)
      · simp only [Matrix.of_apply, w951479 g w564880 w810407 r j w693883 hrk, map_zero]
      · rcases r with _ | i | ⟨i, f⟩ | u
        · simp [Matrix.of_apply, d0]
        · rw [Matrix.of_apply, w738747, w208364]
          have hK := congrArg (P.x (.inr i)) (w710016 P₀ g w795580 t y)
          rw [← w768970] at hK
          have e : MvPolynomial.aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W)
              (∑ w085426 : Fin (g + 1) × Fin (g + 1), MvPolynomial.X (.inl (.inl w085426)) *
                MvPolynomial.X (.inr (.inl i)) ^ (w085426.2 : ℕ) *
                (((w085426.1 : ℕ) : MvPolynomial
                  (w725805 g φ {c // c ∈ S} ⊕ M ⊕ w744680 M φ {u // u ∈ 𝒰}) ℤ) *
                  MvPolynomial.X (.inr (.inr (some (.inl i)))) ^ ((w085426.1 : ℕ) - 1))) =
                P.x (.inr i) w207828 := by
            rw [← hK]
            simp [W, w433206, c, w401281, map_sum, map_mul, map_pow, AlgHom.commutes]
          rw [e, (hmem i w207828 (w618581 _ (hxg i).1 (hxg i).2.1 _ w695990)).2]
          exact (hxg i).2.2.2.1
        · rw [Matrix.of_apply, w976041, w208364]
          have e : MvPolynomial.aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W)
              (∑ b : Fin (g + 1), MvPolynomial.X (.inl (.inr (.inr (.inl (f, b))))) *
                MvPolynomial.X (.inr (.inl i)) ^ (b : ℕ) :
                MvPolynomial (w725805 g φ {c // c ∈ S} ⊕ M ⊕ w744680 M φ {u // u ∈ 𝒰}) ℤ) =
                P.x (.inr i) (Polynomial.aeval t (w439279 f)) := by
            rw [← w654062 (w439279 f) g (w327331 f) t]
            simp [W, w433206, c, w401281, map_sum, map_mul, map_pow, AlgHom.commutes]
          rw [e, (hmem i _ (w824766 _ (hxg i).1 _ (w327331 f))).2]
          exact (hxg i).2.2.2.2.1 f
        · rw [Matrix.of_apply, du, w208364, MvPolynomial.aeval_rename]
          have e : (Sum.elim (fun j => algebraMap F P.L (c j)) W ∘
              fun p : M × φ => (Sum.inr (Sum.inr (some (Sum.inr (Sum.inl p)))) :
                w725805 g φ {c // c ∈ S} ⊕ M ⊕ w744680 M φ {u // u ∈ 𝒰})) =
              fun p : M × φ => P.x (.inr p.1) (Φ p.2) := rfl
          rw [e, (w955620 u).2]
          exact w703229 u
    have w363338 := w204885 z (w139022 (S := {c // c ∈ S}) g w564880 w810407) c W
      (fun s => P.pd (.inr s)) (fun j => hz.const _) w712313 (fun s l => hz.w050415 _ _ (w712313 l)) w559697
      heq w557112
    refine ⟨fun u hu => ⟨(w598513 ⟨u, hu⟩).1, fun h0 => ?_⟩, fun l => z.val (W l),
      fun s l => z.val (P.pd (.inr s) (W l)), w363338, fun i => (hmem i t (hxg i).1).2,
      fun u hu => ?_, ?_⟩
    · have := (w598513 ⟨u, hu⟩).2
      rw [h0, zero_mul, (w020695 ⟨u, hu⟩).2] at this
      exact w752705 ⟨u, hu⟩ this.symm
    · simp only [co, hu, ↓reduceDIte]
      exact ⟨rfl, fun s => rfl⟩
    · have ht' : ∀ i, z.val (P.x (.inr i) t) = v080867 (x i) t := fun i => (hmem i t (hxg i).1).2
      have hy' : ∀ i, z.val (P.x (.inr i) y) = v080867 (x i) y := fun i => (hmem i y (hxg i).2.1).2
      have w763155 : ∀ p : M × φ, z.val (P.x (.inr p.1) (Φ p.2)) = v080867 (x p.1) (Φ p.2) :=
        fun p => congrFun w118315 p
      have hsum : ∑ l, ht (z.val (W l)) = ∑ i, ht (v080867 (x i) t) + (0 + (∑ i, ht (v080867 (x i) y) +
          (∑ p : M × φ, ht (v080867 (x p.1) (Φ p.2)) +
            ∑ u : {u // u ∈ 𝒰}, ht (z.val (u : P.L))))) := by
        simp only [Fintype.sum_sum_type, Fintype.sum_option, W, w433206, ht', hy', w763155,
          (w090306 z).1, (w120967).1]
      rw [hsum]
      have hM : Fintype.card M ≤ g := by omega
      have hφ : Fintype.card φ ≤ g := by omega
      have hU : Fintype.card {u // u ∈ 𝒰} ≤ g := by simp; omega
      refine (w388272 g (G g) H hM hφ hU hH (fun i => ht (v080867 (x i) t))
        (fun i => ht (v080867 (x i) y)) (fun p => ht (v080867 (x p.1) (Φ p.2)))
        (fun u => ht (z.val (u : P.L))) (fun _ => w324144 _) (fun _ => w324144 _)
        (fun p => ?_) (fun u => ?_)).trans ?_
      · have := (hxg p.1).2.2.2.2.2 p.2
        have e : (1 + H + ht (v080867 (x p.1) t) + ht (v080867 (x p.1) y)) =
            1 + H + (ht (v080867 (x p.1) t) + ht (v080867 (x p.1) y)) := by ring
        rw [e] at this; exact this
      · have w055743 := w703229 u
        have hq : z.val (u : P.L) = aeval (fun p : M × φ => v080867 (x p.1) (Φ p.2)) (w564880 u) *
            (aeval (fun p : M × φ => v080867 (x p.1) (Φ p.2)) (w810407 u))⁻¹ := by
          rw [← (w020695 u).2, ← (w598513 u).2, (w955620 u).2, mul_inv_cancel_right₀ w055743]
        rw [hq]
        refine (w748277 _ _).trans ?_
        rw [w609513]
        have h1 := hE F (M × φ) g (w564880 u) (fun p : M × φ => v080867 (x p.1) (Φ p.2)) (w239411 u)
        have h2 := hE F (M × φ) g (w810407 u) (fun p : M × φ => v080867 (x p.1) (Φ p.2)) (w224255 u)
        linarith
      · refine mul_le_mul_of_nonneg_right (by exact_mod_cast w579747) ?_
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
          add_nonneg (w324144 (v080867 (x i) t)) (w324144 (v080867 (x i) y))
        linarith

end w387988.w897473
