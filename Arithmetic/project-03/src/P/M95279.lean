module
public import P.M69832
public import P.M31310

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 Fintype
open scoped Nat

variable {g M : ℕ}

theorem w340785.w352749 {G : ℕ → ℕ} (hG : w247482 G) {P : w466598 g M} {s : ℕ}
    (hP : w340785 P s) : ∃ f : Fin (G s) → MvPolynomial P.v185394 ℤ,
      (∀ j, f j ∈ P.v714870 ∧ v992012 (G s) (f j)) ∧
        ∀ F ∈ P.v714870, ∃ a : ℕ, (G s)! ^ a • F ∈ Ideal.span (Set.range f) := by
  obtain ⟨τ, _, y, h, hcard, hι, hw⟩ := hP.sized
  have w887369 : (w198150.mk (w660187 g) τ y h).w889322 s fun l => w415910 g (P.w763552 l) := by
    refine ⟨hcard, ?_, fun l => hw (Sum.inl l)⟩
    rw [Fintype.card_sum] at hι
    exact le_trans (Nat.le_add_right _ _) hι
  obtain ⟨f, hf, w477261⟩ := hG.2.2.1 (w198150.mk (w660187 g) τ y h) s P.v185394 (fun l => w415910 g (P.w763552 l)) w887369
  have hcomp : ∀ F : MvPolynomial P.v185394 ℤ,
      aeval (fun l => w415910 g (P.w763552 l)) F = w415910 g (aeval P.w763552 F) := by
    intro F
    exact (comp_aeval_apply P.w763552 (w415910 g).toIntAlgHom F).symm
  have hrel : v064536 (fun l => w415910 g (P.w763552 l)) = P.v714870 := by
    ext F
    rw [RingHom.mem_ker, w466598.v714870, RingHom.mem_ker]
    rw [hcomp]
    exact map_eq_zero_iff _ (w415910 g).injective
  rw [hrel] at hf w477261
  exact ⟨f, hf, w477261⟩

theorem w184316 {η : Type} (σ : w935068 g 2 → w935068 g M) :
    (w440527 (η := η) σ).totalDegree ≤ 4 ^ g := by
  unfold w440527
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_of_eq ?_
  calc ∑ i : w935068 g 2, (X (Sum.inl (σ i)) : MvPolynomial (w935068 g M ⊕ η) ℤ).totalDegree
      = ∑ _i : w935068 g 2, 1 := by simp [totalDegree_X]
    _ = 4 ^ g := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, w935068,
        Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
      norm_num

private theorem w647971 (n : ℕ) : 4 ^ n * (2 * n + 1) ≤ (n + 2) ^ (n + 2) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num
  · rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) n) (by nlinarith)

theorem w142693 {G : ℕ → ℕ} (hG : w767388 G) {s : ℕ} (hs : g ≤ s) : 4 ^ g ≤ G s := by
  have h := w647971 s
  calc 4 ^ g ≤ 4 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    _ ≤ 4 ^ s * (2 * s + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ (s + 2) ^ (s + 2) := h
    _ ≤ G s := hG.2 s

theorem w334220 {G : ℕ → ℕ} (hG : w767388 G) {s : ℕ} (hs : g + M ≤ s) :
    card (w935068 g 2 → w935068 g M) ≤ G (G s) := by
  set B := G s
  have hB : (s + 2) ^ (s + 2) ≤ B := hG.2 s
  have hsB : s ≤ B := le_trans (le_trans (Nat.le_add_right s 2) (Nat.le_self_pow (by omega) _)) hB
  have he : 2 * g * 4 ^ g ≤ B + 2 := by
    have h1 : 2 * g * 4 ^ g ≤ 4 ^ s * (2 * s + 1) := by
      calc 2 * g * 4 ^ g ≤ (2 * s + 1) * 4 ^ s :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = 4 ^ s * (2 * s + 1) := mul_comm _ _
    have := w647971 s
    omega
  have hcard : card (w935068 g 2 → w935068 g M) = M ^ (2 * g * 4 ^ g) := by
    simp only [w935068, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← mul_pow]
    rw [← pow_two, ← pow_mul, ← pow_mul]
    ring_nf
  rw [hcard]
  calc M ^ (2 * g * 4 ^ g) ≤ (B + 2) ^ (2 * g * 4 ^ g) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) he
    _ ≤ G B := hG.2 B

end w439130.w611278.w808686
