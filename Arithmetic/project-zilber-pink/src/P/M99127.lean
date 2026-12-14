import P.M77392
import P.M44305
import P.M28955

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 800000
namespace w837530.w337339
open w399838 w399838.K w399838.w060607
open w810138 (w478944)
open w228282.C (w203803)
variable {κ κ₂ ι : Type} {n n' m m' m₂ Z : ℕ}

theorem w541192 (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem v132842 {π₁ : κ₂ → κ} {π₂ : κ₂ → ι} {a a' : κ → ℂ} {b b' : ι → ℂ} {u : ι} (w592866 : ∀ k, ∃ i, π₁ i = k ∧ π₂ i = u) (hu : b u ≠ 0)
    (h : w478944 (fun i => a (π₁ i) * b (π₂ i)) fun i => a' (π₁ i) * b' (π₂ i)) (n : a ≠ 0) : w478944 a a' := by
  obtain ⟨s, -, e⟩ := w203803 h
  have e : a = (s * b' u / b u) • a' := funext fun k => by
    obtain ⟨i, rfl, rfl⟩ := w592866 k
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, congrFun e i, Pi.smul_apply, smul_eq_mul]
    ring
  exact w203803 ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩
theorem w277581 {α : Type} [v405338 ℂ α] {S S' : α → Prop} (h : w671894 Z S) (l : Z ≤ n) (e : ∀ w, S' w ↔ S w) : w671894 n S' :=
  P.w377051 (fun _ _ _ _ q k => (e _).2 (h _ _ _ _ q ((e _).1 k))) l
variable (z : w524132 Z)
include z
theorem v580090 (l : n ≤ Z) {a b : Fin n → ℂ} (u : ∀ i, w123946 Z (a i)) (v : ∀ i, w123946 Z (b i)) : w123946 (A 1 Z) (∑ i, a i * b i) :=
  have : w219439 (w407511 z) n 0 := ⟨l⟩
  have : w779472 ℂ (w407511 z) a 0 := ⟨fun i => u i.1⟩
  have : w779472 ℂ (w407511 z) b 0 := ⟨fun i => v i.1⟩
  have := K.v015092 (K := ℂ) (w407511 z) 99 (b := ∑ i, a i * b i)
  w758391 (this ()) (w102175 z 99)
theorem w333840 (l : n ≤ Z) {b : ι → Fin n → ℂ} {t : ι → ℂ} {s : Fin n → ℂ} (u : ∀ p i, w123946 Z (b p i)) (v : ∀ p, w123946 Z (t p))
    (h : ∀ x, (∀ p, ∑ i, x i * b p i = t p) ↔ x = s) (i) : w123946 (A 4 Z) (s i) := by
  have : w219439 (w407511 z) n 0 := ⟨l⟩
  have : ∀ p, w779472 ℂ (w407511 z) (b p) 0 := fun p => ⟨fun i => u p i.1⟩
  have : ∀ p, w779472 ℂ (w407511 z) (t p) 0 := fun p => ⟨fun _ => v p⟩
  have d : w671894 (A 1 Z) fun x : Unit × (Fin n → ℂ) => ∀ p, ∑ i, x.2 i * b p i = t p := w078961 z
  have c : v811181 ℂ (Fin n → ℂ) ≤ A 1 Z := w294069 z _
  have r : w816339 ℂ (A 2 (A 1 Z)) () s := ((v783589.w180934 Unit _ _ ((w975141 z).w774495 1) (Nat.zero_le _) c _ d () () s ((h s).2 rfl)).2
    ((Set.countable_singleton s).mono fun x e => (h x).1 e)).1
  rw [w541192] at r
  have q : w436018 ℂ (A 1 (A 3 Z)) s := v783589.w761550.1 Unit _ _ ((w975141 z).w774495 3) (Nat.zero_le _) (c.trans (w837530.w599283 (by omega) Z)) _ _ (·.elim) r
  rw [w541192] at q
  exact q (i, ())
theorem w587556 [Fintype κ] [Fintype κ₂] (π₁ π₂ : κ₂ → κ) (α : Fin n → κ → ℕ) (α' : Fin n' → κ → ℕ) {S : (κ₂ × Fin m₂ → ℂ) → Prop}
    {G : (Fin m₂ → ℂ) × (Fin m → ℂ) → Prop} {G' : (Fin m₂ → ℂ) × (Fin m' → ℂ) → Prop}
    (l : Fintype.card κ ≤ Z ∧ Fintype.card κ₂ ≤ Z ∧ n ≤ Z ∧ n' ≤ Z ∧ m ≤ Z ∧ m' ≤ Z ∧ m₂ ≤ Z) (a : ∀ i k, α i k ≤ Z) (a' : ∀ i k, α' i k ≤ Z)
    (s : w671894 Z S) (g : w671894 Z G) (g' : w671894 Z G') : w671894 (A 1 Z) fun w : (Fin n × Fin m → ℂ) × (Fin n' × Fin m' → ℂ) =>
      ∃ (c c' : κ → ℂ) (η : Fin m₂ → ℂ) (t : Fin m → ℂ) (t' : Fin m' → ℂ), S (fun i => c (π₁ i.1) * c' (π₂ i.1) * η i.2) ∧ G (η, t) ∧ G' (η, t') ∧
        (∀ i, w.1 i = (∏ k, c k ^ α i.1 k) * t i.2) ∧ ∀ i, w.2 i = (∏ k, c' k ^ α' i.1 k) * t' i.2 := by
  obtain ⟨l1, w079641, w166225, w285968, w924829, w568345, w180261⟩ := l
  have : w219439 (w407511 z) (Fintype.card κ) 0 := ⟨l1⟩
  have : w219439 (w407511 z) (Fintype.card κ₂) 0 := ⟨w079641⟩
  have : w219439 (w407511 z) n 0 := ⟨w166225⟩
  have : w219439 (w407511 z) n' 0 := ⟨w285968⟩
  have : w219439 (w407511 z) m 0 := ⟨w924829⟩
  have : w219439 (w407511 z) m' 0 := ⟨w568345⟩
  have : w219439 (w407511 z) m₂ 0 := ⟨w180261⟩
  have : ∀ i k, w219439 (w407511 z) (α i k) 0 := fun i k => ⟨a i k⟩
  have : ∀ i k, w219439 (w407511 z) (α' i k) 0 := fun i k => ⟨a' i k⟩
  have := (w673381.v376620 (s := w407511 z) s).comp
  have := (w673381.v376620 (s := w407511 z) g).comp
  have := (w673381.v376620 (s := w407511 z) g').comp
  exact w078961 z
theorem w349351 {g r M : ℕ} (a : g ≤ Z) (b : r ≤ Z) (c : M ≤ Z) : Fintype.card (w228282.w247873 g r M) ≤ A 1 Z :=
  have : w219439 (w407511 z) g 0 := ⟨a⟩
  have : w219439 (w407511 z) r 0 := ⟨b⟩
  have : w219439 (w407511 z) M 0 := ⟨c⟩
  (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul (Fintype.card_option.trans_le (Nat.succ_le_succ
    ((Fintype.card_subtype_le _).trans_eq (by simp)))) (by simp)).trans (w294069 z ((r * r + 1) * M ^ (g + g))))

end w837530.w337339
