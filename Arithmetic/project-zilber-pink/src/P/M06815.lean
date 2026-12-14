import P.M47665
import P.M99972
import P.M61863

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w632733.w452652
open Matrix MvPolynomial w581521.W.w438850 w581521.w632733.K
open W (w134706 v413262 v441415 v658437 w241030)
theorem w230907 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {g a b : ℕ} (_ : g ≤ w608293) (_ : a ≤ w608293) (_ : b ≤ w608293) : w399838.w447439.w497977 (w399838.A 12 w608293) fun x => (1 + x) * (4 * ((2 * x ^ 2 + 2 * x) ^ a + x + x ^ g) + x) ^ b +
    (x * (x ^ g + x) ^ b + 2 * x ^ 2) := by
  have w182631 : ∀ j, w399838.w447439.w497977 (w399838.A j w608293) fun _ => 4 := fun j => w399838.w447439.w153357 w774495 (a := 4) (w399838.w693945.w220534 w774495 (by decide))
  repeat' first | (with_reducible first | apply w399838.w447439.v180813 w774495 | apply w399838.w447439.pm w774495 | apply w399838.w447439.w857491 w774495 | exact w399838.w447439.w835813 w774495 | exact w182631 _ | exact w399838.w447439.v527400 w774495 | exact w399838.w447439.v638756 w774495 | exact w399838.w447439.w042049 w774495 | apply w399838.w447439.w153357 w774495 | apply w399838.w693945.w249014 w774495 | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | (apply w399838.w693945.v381367; assumption) | assumption) | exact w399838.w693945.w220534 w774495 (by decide)
theorem w464651 (w059037 : w363655) {n c₁ c₃ c : ℕ} (li : w399838.w447439.w236842 (fun h : W.w193504 => h n) c₁) {c₂ : ℕ → ℕ} (w072722 : ∀ e, w399838.w447439.w236842 (fun h : W.w243048 => h e) (c₂ e))
    (cl : ∀ e ≤ n, c₂ e ≤ c₃) (hc : ∀ x : ℝ, 2 ≤ x → (1 + x) * (4 * ((2 * x ^ 2 + 2 * x) ^ c₁ + x + x ^ (1 + n ^ 2 + 2 * n)) + x) ^ c₃ +
      (x * (x ^ (1 + n ^ 2 + 2 * n) + x) ^ c₃ + 2 * x ^ 2) ≤ x ^ c) : w399838.w447439.w236842 (fun h : W.w411425 => h n) c := by
  replace li := fun D => li D
  refine fun D r M w z Δ w807418 w894099 E k k' m m' r' a b u S B w858269 w450000 w805103 w828703 w302158 fa fb w542239 sp it ⟨I, ib⟩ w277002 hS => ?_
  obtain ⟨β, hβ⟩ := (w059037 D).1
  obtain ⟨cd, ch⟩ := ex w059037 hβ
  have M0 := E.pos.2.1
  have w253539 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have en : W.v426578 D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans w807418
  replace cl := cl _ en
  have w512847 : ∀ j ≤ (Δ + 2) ^ 2, Δ * M ^ D.n ^ 2 * j ^ W.v426578 D ≤ (Δ + 2) ^ (1 + n ^ 2 + 2 * n) := fun j l => by
    rw [pow_add, pow_add, pow_one, pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_left w807418 2)))) ((Nat.pow_le_pow_left l _).trans (Nat.pow_le_pow_right (by positivity) en))
  generalize 1 + n ^ 2 + 2 * n = g at hc w512847
  have d0 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have h0 : (Δ + 2) * ((Δ + 2) ^ g + (Δ + 2)) ^ c₃ + 2 * (Δ + 2) ^ 2 ≤ (Δ + 2) ^ c := by
    exact_mod_cast (le_add_of_nonneg_left (by positivity)).trans (hc (Δ + 2) (by linarith))
  have h1 := (le_add_of_nonneg_right (by positivity)).trans (hc (Δ + B + 2) (by linarith))
  have w124289 : (Δ + 2 : ℝ) ≤ Δ + B + 2 := by linarith
  have w039685 : B ≤ Δ + B + 2 := by linarith
  generalize Δ + B + 2 = T at h1 w124289 w039685 ⊢
  have w744651 : 0 ≤ T := w858269.trans w039685
  have w407476 : (((Δ + 2) ^ g : ℕ) : ℝ) ≤ T ^ g := by push_cast; gcongr
  have w219224 : k * k' + 1 ≤ (Δ + 2) ^ 2 := by have := Nat.mul_le_mul (show k ≤ Δ by omega) (show k' ≤ Δ by omega); nlinarith
  have w338389 : ∀ l, D.w387038 M (k * k') (u · l) := fun l => (sp _).2 ⟨Pi.single l 1, by simp⟩
  have w294984 : (r' : ℝ) ≤ T ^ g := (Nat.cast_le.2 ((E.dim M _ r' (fun l y => u y l) M0 w338389 w542239).trans (w512847 _ w219224))).trans w407476
  have p1 : 0 ≤ (2 * T ^ 2 + 2 * T) ^ c₁ := by positivity
  have p2 : 0 ≤ T ^ g := by positivity
  have line : ∀ k₁ k₂ m (a : _ → Fin m → ℂ), k₂ * k₁ = k * k' → k₂ + m ≤ Δ → (∀ i, D.w387038 M k₁ (a · i)) → (∀ y ∈ D.X, a y ≠ 0) →
      (∀ y ∈ S, v413262 B (a y)) → ∃ (l : ℂ) (α : Fin m → Fin r' → ℂ), l ≠ 0 ∧ (∀ j i, w134706 ((2 * T ^ 2 + 2 * T) ^ c₁) (α j i)) ∧
        ∀ y ∈ D.X, ∀ j, l * a y j ^ k₂ = α j ⬝ᵥ u y := fun k₁ k₂ m a e l fa a0 hp => by
    have n : ∀ y ∈ D.X, (fun j => a y j ^ k₂) ≠ 0 := fun y v z => a0 y v (funext fun j => (pow_eq_zero_iff'.1 (congrFun z j)).1)
    have l : (k₂ + m : ℝ) ≤ Δ := by exact_mod_cast l
    have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have m1 : (0 : ℝ) ≤ k₂ := k₂.cast_nonneg
    obtain ⟨c, α, c0, h, q⟩ := li D r M w z Δ w807418 w894099 E _ r' m u (fun y j => a y j ^ k₂) (fun y j => a y j ^ k₂) (k * k') S (T * T) (by positivity)
      ⟨w302158.1, fun j v => w302158.2 j (by omega)⟩ w338389 w542239 (fun j => ⟨e ▸ w638585 (fa j) k₂, (sp _).1 (e ▸ w638585 (fa j) k₂)⟩)
      (fun y v => ⟨n y v, 1, (one_smul _ _).symm⟩) ⟨_, w253539, n _ w253539⟩ fun y v => ⟨(hS y v).2.2.imp_right (.imp fun _ h => h.imp_right fun h i =>
        W.w249835.mono (h i) (by nlinarith)), fun z => ⟨z, (hp y v).2.elim fun s h => ⟨s ^ k₂, pow_ne_zero _ h.1, fun i =>
          W.w249835.mono (mul_pow s _ _ ▸ W.w249835.pow (h.2 i) k₂) (mul_le_mul (by linarith) w039685 w858269 w744651)⟩⟩⟩
    have : ((k * k' : ℕ) : ℝ) ≤ T ^ 2 := (Nat.cast_le.2 (Nat.le_of_succ_le w219224)).trans (by push_cast; gcongr)
    exact ⟨c, α, c0, fun j i => W.w249835.mono (h j i) (pow_le_pow_left₀ (by positivity) (by linarith [pow_two T]) _), q⟩
  obtain ⟨l, γ, w702372, hγ, eγ⟩ := line k' k m' b rfl (by omega) fb w277002 fun y v => (hS y v).2.1
  obtain ⟨l', α, w796452, hα, eα⟩ := line k k' m a (mul_comm _ _) (by omega) fa (fun y v z => w277002 y v (funext fun j => (pow_eq_zero_iff'.1
    (w058521 (w926593 (fun i => (it i).1) w702372 fun y v => eγ y v j) w805103 v z)).1)) fun y v => (hS y v).1
  obtain ⟨ρ, w973590⟩ := IsAlgClosed.exists_pow_nat_eq (l' / l) w805103
  have eα : ∀ y ∈ D.X, ∀ j, l * (ρ • a y) j ^ k' = α j ⬝ᵥ u y := fun y v j => by
    rw [← eα y v, Pi.smul_apply, smul_eq_mul, mul_pow, w973590]; field_simp
  have ia := fun i => w120296 (it i).1 (ρ := ρ) fun z => div_ne_zero w796452 w702372 (by rw [← w973590, z, zero_pow w805103.ne'])
  have fa : ∀ i, D.w387038 M k fun y => (ρ • a y) i := fun i => w793679 ρ (fa i)
  generalize (2 * T ^ 2 + 2 * T) ^ c₁ = V at p1 h1 hα hγ
  have w755921 : ∀ k k' m (f : _ → ℂ) (b : _ → Fin m → ℂ) α (γ : Fin m → Fin r' → ℂ), 0 < k → 0 < k' → k + k' + m ≤ Δ → D.w387038 M (k' * k) f →
      (∀ j, D.w387038 M k' (b · j)) → (∀ i, W.Int D.X Set.univ k (u · i) b) → (∃ I : Fin (W.v426578 D + 1) → _, v658437 D.X fun y => b y ∘ I) →
      (∀ i, w134706 V (α i)) → (∀ j i, w134706 V (γ j i)) → (∀ y ∈ D.X, l * f y = α ⬝ᵥ u y) → (∀ y ∈ D.X, ∀ j, l * b y j ^ k = γ j ⬝ᵥ u y) →
      ∃ d, d ≠ 0 ∧ w134706 ((4 * (V + T + T ^ g) + T) ^ c₃) d ∧ v441415 D.X ((4 * (V + T + T ^ g) + T) ^ c₃) k (fun y => d * f y) b :=
    fun k k' m f b α γ w450000 w805103 w828703 w511031 fb it ib hα hγ eα eγ => by
    obtain ⟨d, w761428, h, h'⟩ := w072722 _ _ _ D.X f b k ((Δ + 2) ^ g) (r' + (V + B)) (by positivity) (ch.w942729 E M0 w805103 (by
      rintro (_ | o); exacts [w511031, (mul_one k').symm ▸ fb o]) w302158 (le_trans (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) cl))) (le_self_add.trans h0)) (fun y v => by
      obtain ⟨s, s0, hs⟩ := (hS y v).2.2.2
      obtain ⟨t, w368920⟩ := IsAlgClosed.exists_pow_nat_eq (s * l) w450000
      have q : ∀ x α, (∀ i, w134706 V (α i)) → l * x = α ⬝ᵥ u y → w134706 (r' + (V + B)) (t ^ k * x) := fun x α h e => by
        rw [w368920, mul_assoc, e, ← smul_eq_mul, ← dotProduct_smul]; exact w779333.v580090 h hs
      refine ⟨t, fun z => mul_ne_zero s0 w702372 (by rw [← w368920, z, zero_pow w450000.ne']), ?_⟩
      rintro (_ | o)
      exacts [q _ _ hα (eα y (w302158.1 v)), w779333.v485831 w450000 (by positivity) (by simpa [mul_pow] using q _ _ (hγ o) (eγ y (w302158.1 v) o))])
      (w512847 _ (by nlinarith))) ib (w926593 it w702372 eα)
    have w828703 : (k + k' + m : ℝ) ≤ Δ := by exact_mod_cast w828703
    have le := (pow_le_pow_left₀ (by positivity) (show (((Δ + 2) ^ g : ℕ) : ℝ) + k + Fintype.card (Fin m) + (r' + (V + B)) + 2 ≤
      4 * (V + T + T ^ g) + T by rw [Fintype.card_fin]; linarith [k'.cast_nonneg (α := ℝ)]) (c₂ (W.v426578 D))).trans (pow_le_pow_right₀ (by linarith) cl)
    exact ⟨d, w761428, W.w249835.mono h le, w986837 h' le⟩
  choose d n1 h2 h3 using fun i => w755921 k k' m' _ b _ γ w450000 w805103 (by omega) (w638585 (fa i) k') fb (fun i => (it i).2) ⟨I, ib⟩ (hα i) hγ
    (fun y v => eα y v i) eγ
  have w001209 : ∀ o, D.w387038 M (k * Sum.elim (1 : Fin m → ℕ) (fun _ => k') o) fun y => Sum.elim (ρ • a y) (fun j => (b y ∘ I) j ^ k) o := by
    rintro (o | o); exacts [(mul_one k).symm ▸ fa o, w638585 (fb _) k]
  choose d' w570428 h4 h5 using fun j => w755921 k' k m _ (fun y => ρ • a y) _ α w805103 w450000 (by omega) (w638585 (fb j) k) fa ia (v777704 w450000 w805103 ⟨_, w253539⟩
    (fun j j' P P' p p' e => ch.w979629 (w001615 w001209 p).1.1 (w001615 w001209 p').1.1 fun y v => (map_mul _ _ _).symm.trans (e y v)) ib
      fun j => w926593 ia w702372 fun y v => eγ y v (I j)) (hγ j) hα (fun y v => eγ y v j) eα
  have w647341 : 0 ≤ (4 * (V + T + T ^ g) + T) ^ c₃ := by positivity
  have w828703 : (m + m' : ℝ) ≤ Δ := by exact_mod_cast (by omega : m + m' ≤ Δ)
  have sc := fun κ [Fintype κ] k a f => @v563462 _ κ D.X k a f _ _ _ (Sum.elim d d') _ T w647341 (by simp; linarith) (by rintro (o | o); exacts [h2 o, h4 o])
  rw [add_mul, one_mul] at h1
  exact ⟨_, ρ, Finset.prod_ne_zero_iff.2 (by rintro (o | o) -; exacts [n1 o, w570428 o]), W.w249835.mono (sc _ 0 b 0).1 (by linarith),
    fun i => w986837 ((sc _ _ _ _).2 (.inl i) (h3 i)) h1, fun j => w986837 ((sc _ _ _ _).2 (.inr j) (h5 j)) h1⟩
theorem w327310 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w059037 : w363655) {n : ℕ} (h : n ≤ w608293) : ∃ c ≤ w399838.A 18 w608293, w399838.w447439.w236842 (fun h : W.w411425 => h n) c := by
  obtain ⟨c₁, a, li⟩ := w430158 w774495 w059037 h
  have g : 1 + n ^ 2 + 2 * n ≤ w399838.A 5 w608293 := by clear a li; repeat' first | (with_reducible first | apply w399838.w447439.v180813 w774495 | apply w399838.w447439.pm w774495 | apply w399838.w447439.w857491 w774495 | exact w399838.w447439.w835813 w774495 | exact w399838.w447439.v527400 w774495 | exact w399838.w447439.v638756 w774495 | exact w399838.w447439.w042049 w774495 | apply w399838.w447439.w153357 w774495 | apply w399838.w693945.w249014 w774495 | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | (apply w399838.w693945.v381367; assumption) | assumption) | exact w399838.w693945.w220534 w774495 (by decide)
  exact (w399838.w447439.v687841 (j := 13) (k := 5) (w399838.w447439.w391192 (w399838.w693945.w641148 w774495) (w230907 (w399838.w693945.w641148 w774495) g a le_rfl))).imp fun c p => ⟨p.1, w464651 w059037 li W.w438850.w819938
    (fun e l => by have := l.trans h; clear p g a li; repeat' first | (with_reducible first | apply w399838.w447439.v180813 w774495 | apply w399838.w447439.pm w774495 | apply w399838.w447439.w857491 w774495 | exact w399838.w447439.w835813 w774495 | exact w399838.w447439.v527400 w774495 | exact w399838.w447439.v638756 w774495 | exact w399838.w447439.w042049 w774495 | apply w399838.w447439.w153357 w774495 | apply w399838.w693945.w249014 w774495 | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | (apply w399838.w693945.v381367; assumption) | assumption) | exact w399838.w693945.w220534 w774495 (by decide)) p.2⟩
end w581521.w632733.w452652
